//! A runnable model of the post on zero-knowledge WHIR without verifier change, for the first level of WHIR with the
//! real opening as the view of the verifier.
//!
//! The message f is 64 lanes of 2^(n-6) rows, and f(z) = sum_(u, b) eq(u, z_lane) t[u][b] eq(b, z_cell). A point is
//! (cell coordinates, 6 lane coordinates), bit 0 first. `view` is what the verifier sees. `cancel` runs the three steps
//! on the data delta and returns delta + t with view(delta + t) = view(0). `cancel_general` and `cancel_kernel` are the
//! two layouts. `cargo test --release -p pcs_claim --lib cancel:: -- --test-threads=1` runs their two tests.

#![allow(non_snake_case)]

use core::{
    array,
    iter::{repeat, zip},
    ops::Range,
    slice,
};

use lean_pcs_verifier::zk::{MIN_VARIABLES, data_index};
use primitives::field::{F64 as K, F192 as E};
use rand::{Rng, SeedableRng, rngs::StdRng};

use crate::evaluate;
use crate::lean_pcs::{MAX_VARIABLES, Options, commit_leading_lent, first_level_queries};
use crate::test_whir::{encoded_rows, eq_bits, eq_table, run_opening};

/// The message by its lanes. t[u][b] is the word in the row b of the lane u.
type Lanes = [Vec<K>; 64];
/// One coordinate for each variable.
type Point = Vec<E>;
/// A matrix as the list of its rows.
type Matrix<T> = Vec<Vec<T>>;
/// A vector over the rows of a lane, as the rows where its word is 1. Each other word is 0.
type Rows = Vec<usize>;

/// The degree of E over K.
const D: usize = 3;
/// The seed of the coins of the verifier.
const SEED: u64 = 0;
/// Step 1. D of these lanes are the basis lanes. Their weights eq(u, alpha) span E over K if alpha_2 and alpha_3 are
/// not in K, alpha_1 != 0 and alpha_4, alpha_5, alpha_6 != 1. D fixed lanes fail with a chance of about 2^-64, and
/// D + 1 fold lanes with 2^-127.
const FOLD_LANES: [usize; D + 1] = [1, 3, 5, 7];
/// Step 2. The fold lanes and the claim lanes 9, 11, 17 and 33. The 5 lanes that are not basis lanes give one unknown
/// for each of z^(1), .., z^(5).
const CLAIM_LANES: [usize; D + 5] = [1, 3, 5, 7, 9, 11, 17, 33];

/// The matrix over K of a matrix over E. Each row becomes D rows, the limbs [.]_d of its entries.
fn over_k(A: &[Vec<E>]) -> Matrix<K> {
    let row = |a_i: &Vec<E>, d: usize| a_i.iter().map(|a_ij| K(a_ij.to_limbs()[d])).collect();
    A.iter().flat_map(|a_i| (0..D).map(move |d| row(a_i, d))).collect()
}

/// The reduced row echelon form of M, and its pivot columns.
fn rref(mut M: Matrix<K>) -> (Matrix<K>, Vec<usize>) {
    let mut pivots = Vec::new();
    for j in 0..M[0].len() {
        let rank = pivots.len();
        let Some(i) = (rank..M.len()).find(|&i| !M[i][j].is_zero()) else {
            continue;
        };
        M.swap(rank, i);
        let scale = M[rank][j].inv();
        let pivot: Vec<K> = M[rank].iter().map(|&entry| entry * scale).collect();
        for row in M.iter_mut().filter(|row| !row[j].is_zero()) {
            let factor = row[j];
            row.iter_mut().zip(&pivot).for_each(|(entry, &p)| *entry += factor * p);
        }
        M[rank] = pivot;
        pivots.push(j);
    }
    (M, pivots)
}

/// X with A X = B. Each row of X at a free column of A is zero.
fn solve(A: &[Vec<K>], B: &[Vec<K>]) -> Matrix<K> {
    let width = A[0].len();
    let augmented = zip(A, B).map(|(a_i, b_i)| [a_i.as_slice(), b_i].concat());
    let (R, pivots) = rref(augmented.collect());
    assert!(pivots.iter().all(|&j| j < width), "A X = B has no solution");
    // The row of X at a pivot column is the B part of the row of that pivot.
    let mut X = vec![vec![K::ZERO; B[0].len()]; width];
    for (j, r_i) in zip(pivots, &R) {
        X[j] = r_i[width..].to_vec();
    }
    X
}

/// The columns of M at the indices, in their order.
fn columns(M: &[Vec<K>], indices: &[usize]) -> Matrix<K> {
    M.iter().map(|m_i| indices.iter().map(|&j| m_i[j]).collect()).collect()
}

/// The rows of t. The row b has the word of each lane in the row b.
fn rows(t: &Lanes) -> Matrix<K> {
    (0..t[0].len()).map(|b| t.iter().map(|t_u| t_u[b]).collect()).collect()
}

/// a^T b.
fn dot<T: Copy + Into<E>>(a: &[E], b: &[T]) -> E {
    assert_eq!(a.len(), b.len());
    zip(a, b).map(|(&a_i, &b_i)| a_i * b_i.into()).sum()
}

/// The compensation of the lane u, a_(u,i) in K with eq(u, alpha) = sum_i a_(u,i) eq(i, alpha) over the basis lanes i.
/// A word k in the lane u with a_(u,i) k in the same row of each basis lane i keeps f'.
struct Relation {
    lane: usize,
    /// (i, a_(u,i)) for each basis lane i.
    compensation: [(usize, K); D],
}

impl Relation {
    /// a_(u,i) in K with eq(u, alpha) = sum_i a_(u,i) eq(i, alpha).
    fn new(u: usize, basis_lanes: &[usize], eq_alpha_k: &[Vec<K>]) -> Self {
        let a = solve(&columns(eq_alpha_k, basis_lanes), &columns(eq_alpha_k, &[u]));
        let compensation = array::from_fn(|i| (basis_lanes[i], a[i][0]));
        Self { lane: u, compensation }
    }

    /// t[u][b] += k and t[i][b] += a_(u,i) k, for each row b of `rows`.
    fn write(&self, t: &mut Lanes, rows: &Rows, k: K) {
        for &b in rows {
            t[self.lane][b] += k;
            self.compensation.iter().for_each(|&(i, a_i)| t[i][b] += a_i * k);
        }
    }

    /// eq(rows, point_cell) lambda_u, what the word 1 in `rows` of the lane u adds to the value at `point`, with its
    /// compensation. lambda_u = eq(u, point_lane) + sum_i a_(u,i) eq(i, point_lane) is the weight of the lane.
    fn weight(&self, rows: &Rows, point: &Point) -> E {
        let (point_cell, point_lane) = point.split_at(point.len() - 6);
        let rows_weight: E = rows.iter().map(|&b| eq_bits(point_cell, b)).sum();
        let basis = self
            .compensation
            .iter()
            .map(|&(i, a_i)| eq_bits(point_lane, i).mul_base(a_i));
        rows_weight * (eq_bits(point_lane, self.lane) + basis.sum::<E>())
    }
}

/// R in K^(Q x 64) with R[k][u] = C_u[s_k], the opened rows.
fn opened_rows(t: &Lanes, queries: &[usize]) -> Matrix<K> {
    let n = 6 + t[0].len().trailing_zeros() as usize;
    // A row of the encoder lists the last lane first.
    encoded_rows(&t.concat(), n, queries)
        .into_iter()
        .map(|row| row.into_iter().rev().collect())
        .collect()
}

/// G in K^(Q x rows.len()) with G[k][i] = Enc(1_(rows_i))[s_k].
fn generator_matrix(n: usize, queries: &[usize], rows: &[Rows]) -> Matrix<K> {
    // The lane u of the message j has the rows 64 j + u.
    let codewords: Vec<Matrix<K>> = rows
        .chunks(64)
        .map(|chunk| {
            let mut lanes: Lanes = array::from_fn(|_| vec![K::ZERO; 1 << (n - 6)]);
            for (lane, rows_i) in lanes.iter_mut().zip(chunk) {
                rows_i.iter().for_each(|&b| lane[b] = K::ONE);
            }
            opened_rows(&lanes, queries)
        })
        .collect();
    (0..queries.len())
        .map(|k| (0..rows.len()).map(|i| codewords[i / 64][k][i % 64]).collect())
        .collect()
}

/// The challenges of the verifier in the first level of one opening.
struct Challenges {
    /// The claim point of the padded message, with l = 0.
    z: Point,
    /// alpha_1, .., alpha_6 fold the 6 lane variables.
    alpha: Vec<E>,
    /// The positions s_1, .., s_Q of the opened rows. Q is a parameter of the shape, and two positions can be equal.
    queries: Vec<usize>,
}

impl Challenges {
    /// The challenges of the real opening of the zero message at z.
    fn new(z: Point) -> Self {
        let opening = run_opening(&vec![K::ZERO; 1 << z.len()], z.len(), &z, SEED);
        let queries = opening.opens[0].0.clone();
        let alpha = opening.folds[..6].to_vec();
        Self { z, alpha, queries }
    }

    /// z^(j), z with its first j lane coordinates replaced by alpha_1, .., alpha_j.
    fn z_after(&self, j: usize) -> Point {
        let lane = self.z.len() - 6;
        [&self.z[..lane], &self.alpha[..j], &self.z[lane + j..]].concat()
    }
}

/// B in E^(points x 1). B[j] = t(points_j).
fn evaluations(t: &Lanes, points: &[Point]) -> Matrix<E> {
    let table = t.concat();
    points.iter().map(|point| vec![evaluate(&table, point)]).collect()
}

/// The lanes that are not zero after `cancel`. They are the data lanes and the lanes of the steps 1 and 2. A prover
/// knows the data lanes from the length of the data, which is public. Here they are the lanes of t with a word that is
/// not zero.
fn nonzero_lanes(t: &Lanes) -> Vec<usize> {
    let data_lanes: Vec<usize> = (0..64).filter(|&u| t[u].iter().any(|t_ub| !t_ub.is_zero())).collect();
    // Data fills more than half of the message, so the 17 even lanes 0, 2, .., 32 have data. Their masks hide the rows
    // that are not opened.
    assert!((0..=32).step_by(2).all(|u| data_lanes.contains(&u)));
    let mut lanes = [&data_lanes[..], &FOLD_LANES, &CLAIM_LANES].concat();
    lanes.sort_unstable();
    lanes.dedup();
    lanes
}

/// delta + t with view(delta + t) = view(0), for the data delta and masks in the rows of the layout.
/// - Step 2 writes `claim_rows` in each claim lane. Their weights at z must span E over K.
/// - Step 3 writes `query_rows` in each lane that is not zero. Their weights at z are zero. Q of them are for the
///   opened rows, and 1 more keeps the rows that are not opened unknown.
fn cancel(mut t: Lanes, c: &Challenges, claim_rows: &[Rows], query_rows: &[Rows]) -> Lanes {
    let n = c.z.len();
    let nonzero_lanes = nonzero_lanes(&t);

    // f' = t(., alpha) is the fold. The basis lanes are the first D fold lanes whose weights eq(i, alpha) are a basis
    // of E over K. Each other lane that is not zero has its compensation.
    let eq_alpha = eq_table(&c.alpha);
    let eq_alpha_k = over_k(slice::from_ref(&eq_alpha));
    let (_, pivots) = rref(columns(&eq_alpha_k, &FOLD_LANES));
    let basis_lanes: [usize; D] = array::from_fn(|i| FOLD_LANES[pivots[i]]);
    let nonbasis_lanes: Vec<usize> = nonzero_lanes.into_iter().filter(|u| !basis_lanes.contains(u)).collect();
    let relations: Vec<Relation> = nonbasis_lanes
        .iter()
        .map(|&u| Relation::new(u, &basis_lanes, &eq_alpha_k))
        .collect();

    // Step 1. The Fold. f'(b) = 0 for each row b, with one column of B and X for each row b.
    // - A[d][i] = [eq(i, alpha)]_d for each basis lane i.
    // - B[d][b] = [f'(b)]_d.
    // - X[i][b] = x_i, the word in the row b of the basis lane i.
    let fold: Vec<E> = rows(&t).iter().map(|t_b| dot(&eq_alpha, t_b)).collect();
    let A = columns(&eq_alpha_k, &basis_lanes);
    let B = over_k(&[fold]);
    let X = solve(&A, &B);
    for (u, x_u) in zip(basis_lanes, &X) {
        zip(&mut t[u], x_u).for_each(|(t_ub, &x_ub)| *t_ub += x_ub);
    }

    // Step 2. The Claim. (delta + t)(z^(j)) = 0 for j = 1, .., 5, with one mask for each claim row b of each claim lane
    // u that is not a basis lane.
    // - A[j][(u, b)] = eq(b, z_cell) lambda_u^(j).
    // - B[j] = (delta + t)(z^(j)).
    // - X[(u, b)] is the word in the row b of the lane u.
    let points = [1, 2, 3, 4, 5].map(|j| c.z_after(j));
    let claim_relations = relations.iter().filter(|rel_u| CLAIM_LANES.contains(&rel_u.lane));
    let claim_masks = claim_relations.flat_map(|rel_u| repeat(rel_u).zip(claim_rows));
    let A = (points.clone()).map(|z_j| claim_masks.clone().map(|(rel_u, b)| rel_u.weight(b, &z_j)).collect());
    let B = evaluations(&t, &points);
    let X = solve(&over_k(&A), &over_k(&B));
    zip(claim_masks, &X).for_each(|((rel_u, b), x)| rel_u.write(&mut t, b, x[0]));

    // Step 3. The Opened Rows. C_u[s_k] = 0 for k = 1, .., Q and each lane u that is not zero and not a basis lane, with
    // one column of B and X for each lane u. The basis lanes follow from f' = 0.
    // - A[k][b] = Enc(1_b)[s_k] for each query row b.
    // - B[k][u] = C_u[s_k].
    // - X[b][u] = x_b, the word in the row b of the lane u.
    let A = generator_matrix(n, &c.queries, query_rows);
    let B = columns(&opened_rows(&t, &c.queries), &nonbasis_lanes);
    let X = solve(&A, &B);
    for (i, rel_i) in relations.iter().enumerate() {
        for (x, k) in zip(query_rows, &X) {
            rel_i.write(&mut t, x, k[i]);
        }
    }

    t
}

/// The number of rows of the query mask of a lane that is not zero, for Q opened rows. The system of step 3 then has 1
/// more unknown than equations, so a row that is not opened has a word in each lane that the view does not fix.
fn query_mask(Q: usize) -> usize {
    Q + 1
}

/// pad(delta) for the data delta in K^(2^(n-2)), in the high half of the even lanes.
fn pad_general(delta: &[K], n: usize) -> Lanes {
    let mut table = vec![K::ZERO; 1 << n];
    for (j, &delta_j) in delta.iter().enumerate() {
        table[data_index(n, j)] = delta_j;
    }
    array::from_fn(|u| table[u << (n - 6)..(u + 1) << (n - 6)].to_vec())
}

/// The rows of the lane u with a mask in the general layout. They are the query mask of a lane that is not zero, the
/// high half of a fold lane, and the first D + 1 rows of the high half of a claim lane.
fn mask_rows_general(n: usize, nonzero_lanes: &[usize], query_mask: usize, u: usize) -> [Range<usize>; 3] {
    let half = 1 << (n - 7);
    let rows_if = |mask: bool, rows: Range<usize>| if mask { rows } else { 0..0 };
    [
        rows_if(nonzero_lanes.contains(&u), 0..query_mask),
        rows_if(FOLD_LANES.contains(&u), half..2 * half),
        rows_if(CLAIM_LANES.contains(&u), half..half + D + 1),
    ]
}

/// delta + t with view(delta + t) = view(0) for pad_general(delta). z has h = 1 and l = 0.
fn cancel_general(delta: &[K], c: &Challenges) -> Lanes {
    let n = c.z.len();
    let half = 1 << (n - 7);

    // The query mask of a lane that is not zero is the first Q + 1 rows of its low half.
    let query_mask = query_mask(c.queries.len());
    assert!(query_mask <= half);

    // The claim lanes have masks in the first D + 1 rows of the high half. The weights eq(b, z_cell) of these rows
    // span E over K if the first two coordinates of z are not in K and no other coordinate of z but h is 1.
    let claim_rows: Vec<Rows> = (half..half + D + 1).map(|b| vec![b]).collect();

    // A row of the low half has the weight zero at z, because z has h = 1.
    let query_rows: Vec<Rows> = (0..query_mask).map(|b| vec![b]).collect();

    let delta = pad_general(delta, n);
    let t = cancel(delta.clone(), c, &claim_rows, &query_rows);

    // delta + t = delta at each cell that is not a mask.
    let nonzero_lanes = nonzero_lanes(&delta);
    for u in 0..64 {
        let masks = mask_rows_general(n, &nonzero_lanes, query_mask, u);
        let is_mask = |b: usize| masks.iter().any(|rows| rows.contains(&b));
        assert!((0..2 * half).all(|b| t[u][b] == delta[u][b] || is_mask(b)));
    }

    t
}

/// pad(delta) in the kernel layout, for the data delta in E^(2^(n-3)). The position x of the even lane 2 g has the
/// limbs e_0, e_2, e_1 of delta_j = e_0 + e_1 y + e_2 y^2 in its slots 0, 1, 2, for j = x + 2^(n-8) g.
fn pad_kernel(delta: &[E], n: usize) -> Lanes {
    let positions = 1 << (n - 8);
    array::from_fn(|u| {
        let mut lane = vec![K::ZERO; 4 * positions];
        for x in (0..positions).filter(|_| u % 2 == 0) {
            let [e_0, e_1, e_2] = delta[x + positions * (u / 2)].to_limbs().map(K);
            (lane[x], lane[x + positions], lane[x + 2 * positions]) = (e_0, e_2, e_1);
        }
        lane
    })
}

/// delta + t with view(delta + t) = view(0) for pad_kernel(delta). A lane has 2^(n-8) positions of 4 slots, and the
/// slot s of the position x is the row x + 2^(n-8) s. z has l = 0 and two fixed slot coordinates, so the slots have
/// the weights 1, y^2, y, y^3 times a common factor.
fn cancel_kernel(delta: &[E], c: &Challenges) -> Lanes {
    // A query row is a word in the slots 0, 2 and 3 of one position. Its weight at z is 1 + y + y^3 = 0.
    const QUERY_SLOTS: [usize; 3] = [0, 2, 3];

    let n = c.z.len();
    let positions = 1 << (n - 8);

    // The query mask of a lane that is not zero is its first Q + 1 positions.
    let query_mask = query_mask(c.queries.len());
    assert!(query_mask <= positions);

    // The claim lanes have masks in the 4 slots of the position 0. The weights of the slots span E over K for each
    // claim point with no position coordinate equal to 1.
    let claim_rows: Vec<Rows> = (0..4).map(|s| vec![s * positions]).collect();

    let query_rows: Vec<Rows> = (0..query_mask)
        .map(|x| QUERY_SLOTS.map(|s| x + s * positions).to_vec())
        .collect();

    let delta = pad_kernel(delta, n);
    let t = cancel(delta.clone(), c, &claim_rows, &query_rows);

    // t is a mask at each position.
    let nonzero_lanes = nonzero_lanes(&delta);
    for (u, x) in (0..64).flat_map(|u| (0..positions).map(move |x| (u, x))) {
        let mask: [K; 4] = array::from_fn(|s| t[u][x + s * positions] + delta[u][x + s * positions]);
        let query_slots = mask[1].is_zero() && mask[0] == mask[2] && mask[0] == mask[3];
        let query = nonzero_lanes.contains(&u) && x < query_mask && query_slots;
        // The fold lanes have masks in each row.
        let fold = FOLD_LANES.contains(&u);
        let claim = CLAIM_LANES.contains(&u) && x == 0;
        assert!(mask == [K::ZERO; 4] || query || fold || claim);
    }

    t
}

/// view(f), what the verifier sees in the real opening of f. It is f(z), the challenges alpha, each value of the
/// proof and the opened rows with their Merkle paths.
fn view(f: &[K], c: &Challenges) -> impl PartialEq + use<> {
    let mut opening = run_opening(f, c.z.len(), &c.z, SEED);
    // The sibling digests of level 0 hash rows that are not opened, which the model leaves out.
    opening.opens[0].2.clear();
    (evaluate(f, &c.z), opening.folds, opening.scalars, opening.opens)
}

/// Asserts view(delta + t) = view(0) and view(delta) != view(0). For fixed challenges, the evaluations, the round
/// polynomials, the opened rows and f' are linear in the message, and the rest of the view is a function of f'. So
/// view(f + delta + t) = view(f) for each f.
fn check(c: &Challenges, t: &Lanes, delta: &Lanes) {
    let zero = view(&vec![K::ZERO; 1 << c.z.len()], c);
    assert!(view(&t.concat(), c) == zero);
    assert!(view(&delta.concat(), c) != zero);
}

#[test]
fn test_cancel_general() {
    let mut rng = StdRng::from_os_rng();
    for n in MIN_VARIABLES..=MAX_VARIABLES {
        for data_lanes in [32, 17] {
            let z_m: Point = (0..n - 2).map(|_| rng.random()).collect();

            // z has h = 1 at the top cell bit and l = 0 at the first lane bit.
            let z = [&z_m[..n - 7], &[E::ONE, E::ZERO], &z_m[n - 7..]].concat();

            // delta is random in the first data_lanes even lanes and zero in the others.
            let mut delta: Vec<K> = (0..data_lanes << (n - 7)).map(|_| rng.random()).collect();
            delta.resize(1 << (n - 2), K::ZERO);
            // delta(z_m) = 0. The words X of the first D + 1 entries of delta take the value away.
            // - A in E^(1 x (D + 1)). A[0][i] = eq(i, z_m).
            // - B in E^(1 x 1). B[0][0] = delta(z_m).
            let A: Matrix<E> = vec![(0..D + 1).map(|i| eq_bits(&z_m, i)).collect()];
            let B: Matrix<E> = vec![vec![evaluate(&delta, &z_m)]];
            let X = solve(&over_k(&A), &over_k(&B));
            (0..D + 1).for_each(|i| delta[i] += X[i][0]);

            let c = Challenges::new(z);
            check(&c, &cancel_general(&delta, &c), &pad_general(&delta, n));
            println!("n = {n}, data lanes = {data_lanes}: pass");
        }
    }
}

#[test]
fn test_cancel_kernel() {
    let mut rng = StdRng::from_os_rng();
    for n in MIN_VARIABLES..=MAX_VARIABLES {
        for data_lanes in [17, 32] {
            let z_m: Point = (0..n - 3).map(|_| rng.random()).collect();

            // z has the slot coordinates y^2 / (1 + y^2) and y / (1 + y), and l = 0 at the first lane bit.
            let ratio = |r: E| r * (E::ONE + r).inv();
            let z = [
                &z_m[..n - 8],
                &[ratio(E::Y * E::Y), ratio(E::Y), E::ZERO],
                &z_m[n - 8..],
            ]
            .concat();

            // delta is random in the first data_lanes even lanes and zero in the others.
            let mut delta: Vec<E> = (0..data_lanes << (n - 8)).map(|_| rng.random()).collect();
            delta.resize(1 << (n - 3), E::ZERO);
            // delta(z_m) = 0. The first element takes the value away.
            let value = dot(&eq_table(&z_m), &delta);
            delta[0] += value * eq_bits(&z_m, 0).inv();

            let c = Challenges::new(z);
            check(&c, &cancel_kernel(&delta, &c), &pad_kernel(&delta, n));
            println!("n = {n}, data lanes = {data_lanes}: pass");
        }
    }
}

/// The median time in ms of 20 commits to the message `table` of n variables.
fn commit_ms(n: usize, table: &[K]) -> f64 {
    const RUNS: usize = 20;
    let mut times: Vec<f64> = (0..RUNS)
        .map(|_| {
            let start = std::time::Instant::now();
            drop(commit_leading_lent(table, n, &Options::keeping(false)));
            start.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    times.sort_by(f64::total_cmp);
    times[RUNS / 2]
}

/// Prints the commit time of a message m and of its padded message of n variables, in the conservative approach with a mask in
/// each word that is not data, and with the masks of the general layout. A message with each word random is m for
/// its own size and the conservative approach for the size that is 4 times smaller, so the test commits to it one time. Run it with
/// `RUSTFLAGS="-C target-cpu=native" cargo test --release -p pcs_claim --lib cancel::commit_overhead -- --ignored --nocapture --test-threads=1`.
#[test]
#[ignore = "a benchmark"]
fn commit_overhead() {
    let mut rng = StdRng::from_os_rng();
    // The lanes that are not zero for data in each even lane.
    let nonzero_lanes = nonzero_lanes(&pad_general(&vec![K::ONE; 1 << (MIN_VARIABLES - 2)], MIN_VARIABLES));
    println!(
        "{:>10} {:>10} {:>17} {:>10} {:>16} {:>10} {:>10}",
        "words of m", "m [ms]", "conservative [ms]", "masks [ms]", "conservative / m", "masks / m", "saving"
    );
    let mut random = Vec::new();
    // A message of 31 variables takes about 48 GiB of memory, and a message of 32 variables about 96 GiB.
    for n in MIN_VARIABLES - 2..=MAX_VARIABLES {
        let table: Vec<K> = (0..1usize << n).map(|_| rng.random()).collect();
        random.push(commit_ms(n, &table));
        drop(table);
        if n < MIN_VARIABLES {
            continue;
        }
        let [m, conservative] = [random[random.len() - 3], random[random.len() - 1]];

        let mut table = vec![K::ZERO; 1 << n];
        (0..1 << (n - 2)).for_each(|j| table[data_index(n, j)] = rng.random());
        let query_mask = query_mask(first_level_queries(n));
        for (u, lane) in table.chunks_mut(1 << (n - 6)).enumerate() {
            for rows in mask_rows_general(n, &nonzero_lanes, query_mask, u) {
                lane[rows].iter_mut().for_each(|word| *word = rng.random());
            }
        }
        let masks = commit_ms(n, &table);

        println!(
            "{:>10} {m:>10.1} {conservative:>17.1} {masks:>10.1} {:>16.2} {:>10.2} {:>10.2}",
            format!("2^{}", n - 2),
            conservative / m,
            masks / m,
            (conservative - masks) / m
        );
    }
}
