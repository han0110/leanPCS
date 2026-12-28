# Zero-Knowledge WHIR Without Verifier Change

## Motivation and Goal

The [leanPCS EIP draft](https://github.com/leanEthereum/leanPCS/blob/main/eip-draft_leanPCS.md) proposes an interface to check PCS openings cheaply on the EVM for SNARKs. It would be enshrined in the protocol, so it is nice to keep it as simple as possible. If its proofs are aggregated by leanVM later, it is even better if it is just plain WHIR, because the security analysis and the verifier guest program of leanVM can be reused.

For applications that need zero knowledge, one way is to enshrine a zero-knowledge variant of WHIR such as [ZOOK](https://eprint.iacr.org/2026/391), which changes the verifier. This note looks at the other way, where the verifier stays plain WHIR and each proof system adds zero knowledge on top.

So the goal is an opening that is zero-knowledge and that the plain WHIR verifier accepts.

In the approach of this note, the prover pads its message by 2 variables, with random words at chosen positions, and then commits and opens as before, at the cost of a 3x to 4x slowdown of the commit.

## Preliminaries

### Binary Field

leanPCS works over the binary field $\mathbb{K}$, with challenges in its cubic extension $\mathbb{E}$:

$$\mathbb{K} = \mathbb{F}_{2^{64}} = \mathbb{F}_2[x]/(x^{64} + x^4 + x^3 + x + 1), \qquad \mathbb{E} = \mathbb{K}[y]/(y^3 + y + 1), \qquad |\mathbb{E}| = 2^{192} .$$

We call an element of $\mathbb{K}$ a word. An element of $\mathbb{E}$ is $e_0 + e_1 y + e_2 y^2$ with limbs $e_d \in \mathbb{K}$. We write $D = [\mathbb{E} : \mathbb{K}]$ for the degree of the extension, so $D = 3$ here. Both fields have characteristic 2, so $a + b = a - b$.

### Multilinear Extension

We write vectors in bold, as in $\mathbf{r} = (r_1, \dots, r_n)$. A message of $2^n$ words is a function $f : \{0,1\}^n \to \mathbb{K}$, so $f(\mathbf{b})$ is the word at the index $\mathbf{b}$. Its multilinear extension to a point $\mathbf{r} \in \mathbb{E}^n$ is

$$f(\mathbf{r}) = \sum_{\mathbf{b} \in \{0,1\}^n} f(\mathbf{b}) \cdot \mathrm{eq}(\mathbf{b}, \mathbf{r}),$$

where the equality polynomial

$$\mathrm{eq}(\mathbf{b}, \mathbf{r}) = \prod_{i=1}^{n} \bigl(b_i r_i + (1 - b_i)(1 - r_i)\bigr)$$

takes the value 1 at $\mathbf{b}$ and 0 at the other points of $\{0,1\}^n$. The extension agrees with the message on the hypercube, so we use the same name $f$ for both.

We often split the variables into groups and write 1 argument for each group, as in $f(\mathbf{b}, \mathbf{u})$ with $\mathbf{b} \in \{0,1\}^{n-k}$ and $\mathbf{u} \in \{0,1\}^k$.

$$f(\mathbf{b}, \mathbf{u}) = f(\underbrace{b_1, \dots, b_{n-k}}_{\mathbf{b}},\ \underbrace{u_1, \dots, u_k}_{\mathbf{u}}) .$$

A dot marks a group that stays free, so $f(\cdot, \mathbf{u})$ is the message of $2^{n-k}$ words with the last $k$ variables set to $\mathbf{u}$. We can also evaluate 1 group only. For $\pmb{\alpha} \in \mathbb{E}^k$,

$$f(\cdot, \pmb{\alpha}) = \sum_{\mathbf{u} \in \{0,1\}^k} \mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot f(\cdot, \mathbf{u})$$

has the last $k$ variables evaluated at $\pmb{\alpha}$. It is a message of $2^{n-k}$ entries in $\mathbb{E}$.

### leanPCS

leanPCS commits to a message $f : \{0,1\}^n \to \mathbb{K}$ with [WHIR](https://eprint.iacr.org/2024/1586). It is the same protocol as the WHIR in leanVM, with only 3 changes in the parameters.

- It runs the first level in the unique decoding regime, so it has no out-of-domain sample and the commitment is only the root.
- It uses SHAKE256-320 as the hash, so it has 160 bits of collision resistance.
- It uses a smaller domain and a fold of 5 variables in place of 4 at each later level, so these levels are cheaper for the prover.

Below, $\mathrm{Enc}$ is the Reed-Solomon encoder, $\mathcal{L}$ is the domain of the code, and $\mathsf{H}$ is a hash.

- $\mathsf{Commit}(f) \to \mathsf{root}$
  - the prover sends $\mathsf{root} = \mathsf{MerkleRoot}\bigl(\mathsf{H}((C_{\mathbf{u}}[s])_{\mathbf{u}})_{s \in \mathcal{L}}\bigr)$, where $C_{\mathbf{u}} = \mathrm{Enc}(f(\cdot, \mathbf{u}))$ is the codeword of the lane $f(\cdot, \mathbf{u})$ for $\mathbf{u} \in \{0,1\}^6$

- $\mathsf{Open}(f, \mathbf{z}, v)$ of the claim $f(\mathbf{z}) = v$ for the first level, with $w(\mathbf{b}) = \mathrm{eq}(\mathbf{b}, \mathbf{z})$
  - for $j = 1, \dots, 6$
    - the prover sends $h_j(X) = \sum_{\mathbf{b} \in \{0,1\}^{n-6}} \sum_{\mathbf{u} \in \{0,1\}^{6-j}} (f \cdot w)(\mathbf{b}, \alpha_1, \dots, \alpha_{j-1}, X, \mathbf{u})$
    - the verifier samples $\alpha_j \leftarrow \mathbb{E}$
  - the verifier samples $s_1, \dots, s_Q \leftarrow \mathcal{L}$, and the prover sends each row $(C_{\mathbf{u}}[s_k])_{\mathbf{u}}$ with its Merkle path

The next level runs on $f' = f(\cdot, \pmb{\alpha})$ with $\pmb{\alpha} = (\alpha_1, \dots, \alpha_6)$, and no later level reads $f$ again.

## Adding Zero Knowledge

### The Idea

The verifier only reads $f'$ after the first level, so the idea is to pad the message $m : \{0,1\}^n \to \mathbb{K}$ into a larger message $f$ such that $f' = f(\cdot, \pmb{\alpha})$ tells the verifier nothing about $m$. Each entry of $f'$ mixes the 64 lanes,

$$f'(\mathbf{b}) = \sum_{\mathbf{u} \in \{0,1\}^6} \mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot f(\mathbf{b}, \mathbf{u}) .$$

The conservative approach is to add 2 variables $h$ and $\ell$ in the middle of the variables of $m$,

$$f(\underbrace{b_1, \dots, b_{n-5},\ h}_{\text{cell variables}},\ \underbrace{\ell,\ g_1, \dots, g_5}_{\text{lane variables}}),$$

put $m$ in 1 quarter of $f$, and fill the other 3 quarters with random words,

$$f(\mathbf{b}, h, \ell, \mathbf{g}) = \begin{cases} m(\mathbf{b}, \mathbf{g}) & \text{if } (h, \ell) = (1, 0), \\ \text{a random word} & \text{otherwise.} \end{cases}$$

The variable $h$ is the last cell variable, the high bit of the cell index, so $m$ is in the high half of a lane. The variable $\ell$ is the first lane variable, the low bit of the lane index, so $m$ is in the 32 even lanes. After the fold, each entry of $f'$ has a sum of random words from the 32 odd lanes in it, and it is uniformly random. Each lane also has a random low half, so the opened rows are random too.

But this makes the message 4 times as large as $m$ and fills all 64 lanes, while leanPCS does not pay the encode cost of a lane that is all zero. So the rest of this section looks at why random words in a few lanes, and at a few positions, are sufficient for the verifier to see the same thing.

### What the Verifier Sees

The prover now commits to $f$ in place of $m$. A claim $m(\mathbf{z}_m) = v$ at a point $\mathbf{z}_m \in \mathbb{E}^n$ becomes the claim $f(\mathbf{z}) = v$ at the point

$$\mathbf{z} = (z_{m,1}, \dots, z_{m,n-5},\ 1,\ 0,\ z_{m,n-4}, \dots, z_{m,n}) .$$

The coordinates $(h, \ell) = (1, 0)$ give the weight 1 to the quarter with $m$ and the weight 0 to the 3 other quarters. So the random words do not change the value $v$.

Now we list what the first level shows about $f$. Let $\mathbf{z}^{(j)}$ be the point $\mathbf{z}$ after $j$ rounds, which is $\mathbf{z}$ with its first $j$ lane coordinates replaced by $\alpha_1, \dots, \alpha_j$.

1. The fold $f' = f(\cdot, \pmb{\alpha})$. The later levels read only $f'$.
2. The values $f(\mathbf{z}^{(j)})$ for $j = 1, \dots, 5$.
3. The opened rows $(C_{\mathbf{u}}[s_k])_{\mathbf{u}}$ for $k = 1, \dots, Q$.

Item 2 is the round polynomials in another form. The verifier also sees the Merkle root and the paths of the opened rows, which are hashes of rows. We explain the round polynomials in step 2, and the hashes in step 3.

The useful fact is that each item of the list is linear in $f$ when the challenges are fixed. An evaluation is a weighted sum of the words of $f$, the fold is a weighted sum of the lanes, and the encoder is linear. We write $\mathrm{view}(f)$ for the 3 items together, so

$$\mathrm{view}(f + t) = \mathrm{view}(f) + \mathrm{view}(t) .$$

Now write $f = \mathrm{pad}(m) + r$. Here $\mathrm{pad}(m)$ has $m$ in its quarter and zero in the other positions, and $r$ has the random words, which we call the masks. Take a second message $m^*$ with the same value $m^*(\mathbf{z}_m) = v$, and let $\delta = \mathrm{pad}(m) - \mathrm{pad}(m^*)$. Suppose that we can find words $t$ at the positions of the masks such that

$$\mathrm{view}(\delta + t) = 0 .$$

Then $\mathrm{pad}(m) + r$ and $\mathrm{pad}(m^*) + (r + t)$ have the same view. If $r$ is uniformly random, then $r + t$ is uniformly random too. So the verifier sees the same distribution for $m$ and for $m^*$, and it learns nothing more than $v$.

We analyze the next 3 steps in the honest-verifier model, where the verifier samples the challenges uniformly and they do not depend on the masks, so we can treat them as fixed. Each step makes 1 item of the list zero and keeps the items of the earlier steps zero, and together the steps show at how many positions we need masks such that $t$ exists with high probability. A step fails only for a few challenges, and a prover can test for them and start again, which makes a failure a completeness error, while without the test it is a zero-knowledge error of the same size.

### Step 1. The Fold

Item 1 is the fold $f'$. We need $(\delta + t)(\cdot, \pmb{\alpha}) = 0$, which is 1 equation for each row $\mathbf{b}$ of the 64 lanes,

$$\sum_{\mathbf{u} \in \{0,1\}^6} \mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot t(\mathbf{b}, \mathbf{u}) = \delta'(\mathbf{b}), \qquad \delta' = \delta(\cdot, \pmb{\alpha}) .$$

The right side is the fold of the data, and it can be any element of $\mathbb{E}$. But the words of $t$ are in $\mathbb{K}$, and a word $x$ in the lane $\mathbf{u}$ adds only $\mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot x$ to the fold. Since $\mathbb{E}$ is a $\mathbb{K}$-vector space of dimension $D$, we need a set $\mathcal{B}$ of $D$ lanes whose weights are a basis of $\mathbb{E}$ over $\mathbb{K}$, and we call them the basis lanes. Then each row has exactly 1 solution of words $x_{\mathbf{v}} \in \mathbb{K}$, one for each basis lane $\mathbf{v}$, of

$$\sum_{\mathbf{v} \in \mathcal{B}} \mathrm{eq}(\mathbf{v}, \pmb{\alpha}) \cdot x_{\mathbf{v}} = \delta'(\mathbf{b}),$$

and we set $t(\mathbf{b}, \mathbf{v}) = x_{\mathbf{v}}$. With $[e]_d$ for the limb $d$ of an element $e$ of $\mathbb{E}$, this is a linear system $A X = B$ over $\mathbb{K}$ with

- $A \in \mathbb{K}^{D \times D}$ with $A[d][\mathbf{v}] = [\mathrm{eq}(\mathbf{v}, \pmb{\alpha})]_d$
- $B \in \mathbb{K}^{D}$ with $B[d] = [\delta'(\mathbf{b})]_d$
- $X \in \mathbb{K}^{D}$ with $X[\mathbf{v}] = x_{\mathbf{v}}$

![The masks that step 1 uses](https://hackmd.io/_uploads/S1p3oiJMmx.png)

The figure shows the masks of this step in blue. In each row of the high half, the masks of the basis lanes cancel the fold of the data, which is in green. The data is zero in the low half, so $\delta'$ is zero there and the step needs no mask.

We only need $D$ basis lanes, but the weights of $D$ fixed lanes are not a basis with a chance of about $2^{-64}$. So we put masks in the $D + 1$ fold lanes 1, 3, 5 and 7 and pick $D$ of them, which fails with a chance of about $2^{-127}$.

The later steps write words into other lanes, and they must keep $f'$ zero. The weights of the basis lanes are a basis, so the weight of each other lane $\mathbf{u}$ is a sum of them with its own factors $a_{\mathbf{u},\mathbf{v}} \in \mathbb{K}$,

$$\mathrm{eq}(\mathbf{u}, \pmb{\alpha}) = \sum_{\mathbf{v} \in \mathcal{B}} a_{\mathbf{u},\mathbf{v}} \cdot \mathrm{eq}(\mathbf{v}, \pmb{\alpha}) .$$

When a step writes a word $x$ to the lane $\mathbf{u}$, it also writes the word $a_{\mathbf{u},\mathbf{v}} \cdot x$ to the same row of each basis lane $\mathbf{v}$. Then the fold of this row changes by

$$\underbrace{\mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot x}_{\text{the word}} + \underbrace{\sum_{\mathbf{v} \in \mathcal{B}} \mathrm{eq}(\mathbf{v}, \pmb{\alpha}) \cdot a_{\mathbf{u},\mathbf{v}} \cdot x}_{\text{its compensation}} = (\mathrm{eq}(\mathbf{u}, \pmb{\alpha}) + \mathrm{eq}(\mathbf{u}, \pmb{\alpha})) \cdot x = 0,$$

because $a + a = 0$ in characteristic 2. We call the words in the basis lanes the compensation, and the later figures show them in light blue.

### Step 2. The Claim

Item 2 comes from the round polynomials. Write $\mathbf{z} = (\mathbf{z}_{\mathrm{cell}}, z_1, \dots, z_6)$ with the lane coordinates $z_1, \dots, z_6$. The round polynomial $h_j$ is

$$\underbrace{\mathrm{eq}\bigl((\alpha_1, \dots, \alpha_{j-1}, X), (z_1, \dots, z_j)\bigr)}_{\text{public}} \cdot \underbrace{f(\mathbf{z}_{\mathrm{cell}}, \alpha_1, \dots, \alpha_{j-1}, X, z_{j+1}, \dots, z_6)}_{f(\mathbf{z}^{(j-1)}) \text{ at } X = z_j, \quad f(\mathbf{z}^{(j)}) \text{ at } X = \alpha_j} ,$$

and the second factor has degree 1 in $X$, so these 2 values fix it when $\alpha_j \neq z_j$. The value with $j = 0$ is the public claim $v$, and the value with $j = 6$ is a value of $f'$. So we need

$$(\delta + t)(\mathbf{z}^{(j)}) = 0 \qquad \text{for } j = 1, \dots, 5,$$

which is 5 equations in $\mathbb{E}$.

Write $\mathbf{z}^{(j)} = (\mathbf{z}_{\mathrm{cell}}, \mathbf{z}_{\mathrm{lane}}^{(j)})$ with $\mathbf{z}_{\mathrm{lane}}^{(j)} = (\alpha_1, \dots, \alpha_j, z_{j+1}, \dots, z_6)$. A word $x$ in the row $\mathbf{b}$ of the lane $\mathbf{u}$, with its compensation, adds to the value at $\mathbf{z}^{(j)}$

$$x \cdot \mathrm{eq}(\mathbf{b}, \mathbf{z}_{\mathrm{cell}}) \cdot \lambda_{\mathbf{u}}^{(j)}, \qquad \lambda_{\mathbf{u}}^{(j)} = \mathrm{eq}(\mathbf{u}, \mathbf{z}_{\mathrm{lane}}^{(j)}) + \sum_{\mathbf{v} \in \mathcal{B}} a_{\mathbf{u},\mathbf{v}} \cdot \mathrm{eq}(\mathbf{v}, \mathbf{z}_{\mathrm{lane}}^{(j)}) .$$

This is the weight of the row times the weight of the lane. The words of 1 lane in $D + 1$ rows add $\lambda_{\mathbf{u}}^{(j)} \cdot \sum_{\mathbf{b}} x_{\mathbf{b}} \cdot \mathrm{eq}(\mathbf{b}, \mathbf{z}_{\mathrm{cell}})$, and the sum can be any element of $\mathbb{E}$ if the weights of the rows span $\mathbb{E}$ over $\mathbb{K}$. So each lane gives 1 unknown in $\mathbb{E}$, and we need 5 lanes for the 5 equations. Over the words, this is a linear system $A X = B$ with

- $A \in \mathbb{E}^{5 \times 5(D+1)}$ with $A[j][(\mathbf{u}, \mathbf{b})] = \mathrm{eq}(\mathbf{b}, \mathbf{z}_{\mathrm{cell}}) \cdot \lambda_{\mathbf{u}}^{(j)}$
- $B \in \mathbb{E}^{5}$ with $B[j] = (\delta + t)(\mathbf{z}^{(j)})$ after step 1
- $X \in \mathbb{K}^{5(D+1)}$ with $X[(\mathbf{u}, \mathbf{b})]$ the word in the row $\mathbf{b}$ of the lane $\mathbf{u}$

![The masks that step 2 uses](https://hackmd.io/_uploads/r1F6isJG7g.png)

The figure shows the 5 lanes, which are the fold lane that is not a basis lane and the 4 claim lanes 9, 11, 17 and 33. The rows are in the high half, because $\mathbf{z}$ has $h = 1$ and a row of the low half has the weight zero. The blue masks hold $X$, and the light blue masks hold their compensation in the basis lanes, here 1, 3 and 5, which keeps $f'$ zero.

As in step 1, we only need $D$ rows, but we put masks in the first $D + 1$ rows of the high half to make the error small. Their weights span $\mathbb{E}$ because we assume that no coordinate of $\mathbf{z}_m$ is in $\mathbb{K}$, and a coordinate of a random point is in $\mathbb{K}$ with a chance of about $2^{-128}$.

A word and its compensation differ only in a few lane coordinates, and they cancel when the rounds have replaced all of these coordinates by $\pmb{\alpha}$. So round $j$ needs a lane that differs from the basis lanes in a coordinate after $j$, which is why the claim lanes differ in the coordinates 4, 5 and 6, the lanes 9 and 11 in the coordinate 4, the lane 17 in 5 and the lane 33 in 6. With these 5 lanes, the matrix of the weights $\lambda_{\mathbf{u}}^{(j)}$ has no inverse with a chance below $2^{-189}$.

### Step 3. The Opened Rows

Item 3 is the opened rows. With $C_{\mathbf{u}} = \mathrm{Enc}\bigl((\delta + t)(\cdot, \mathbf{u})\bigr)$, the codeword of the lane $\mathbf{u}$, we need for each lane

$$C_{\mathbf{u}}[s_k] = 0 \qquad \text{for } k = 1, \dots, Q,$$

which is $Q$ equations in $\mathbb{K}$.

The encoder is linear, so with $\mathbf{1}_{\mathbf{b}}$ for the lane that has the word 1 in the row $\mathbf{b}$ and zero in the other rows, a word $x_{\mathbf{b}}$ in the row $\mathbf{b}$ of the lane $\mathbf{u}$ adds $x_{\mathbf{b}} \cdot \mathrm{Enc}(\mathbf{1}_{\mathbf{b}})[s_k]$ to $C_{\mathbf{u}}[s_k]$. So $Q$ equations need words in $Q$ rows, and we put masks in the first $Q + 1$ rows of the low half, where the 1 more row is for the rows that are not opened. The data lanes have room there, and a word there has the weight zero at each $\mathbf{z}^{(j)}$, so the values of step 2 stay zero. For each lane that is not zero and not a basis lane, this is a linear system $A X = B$ over $\mathbb{K}$ with

- $A \in \mathbb{K}^{Q \times (Q+1)}$ with $A[k][\mathbf{b}] = \mathrm{Enc}(\mathbf{1}_{\mathbf{b}})[s_k]$
- $B \in \mathbb{K}^{Q}$ with $B[k] = C_{\mathbf{u}}[s_k]$ after step 2
- $X \in \mathbb{K}^{Q+1}$ with $X[\mathbf{b}] = x_{\mathbf{b}}$

![The masks that step 3 uses](https://hackmd.io/_uploads/HklZpKxzQe.png)

The figure shows the masks of this step in the first $Q + 1$ rows of the data lanes, of the fold lane that is not a basis lane, and of the claim lanes. The light blue masks hold the compensation, which keeps $f'$ zero.

The basis lanes need no system. The encoder is linear, so the fold $f' = 0$ holds for the codewords too,

$$\sum_{\mathbf{u}} \mathrm{eq}(\mathbf{u}, \pmb{\alpha}) \cdot C_{\mathbf{u}}[s_k] = 0 .$$

The other lanes are zero at $s_k$ after this step, so only the basis lanes are left,

$$\sum_{\mathbf{v} \in \mathcal{B}} \mathrm{eq}(\mathbf{v}, \pmb{\alpha}) \cdot C_{\mathbf{v}}[s_k] = 0 .$$

Each $C_{\mathbf{v}}[s_k]$ is in $\mathbb{K}$ and the weights are a basis of $\mathbb{E}$ over $\mathbb{K}$, so each $C_{\mathbf{v}}[s_k]$ is zero.

We only need $Q$ rows for the $Q$ equations, and the system always has a solution because the code is a Reed-Solomon code, so this step has no bad challenge.

The rows that are not opened are in the Merkle tree as hashes, and the tree has no salt, so the verifier can guess a row and test the guess against its hash. So such a row must be hard to guess. The system above has 1 more unknown than equations, so its matrix $A$ has a kernel vector $w$ with $A w = 0$, and a lane with a multiple of $w$ in these rows keeps its opened rows and changes its word in each row that is not opened. The 37 lanes that are not zero and not basis lanes give 37 free words in such a row, so a guess is right with a chance of at most $2^{-2368}$.

## Integration with a PIOP

With plain WHIR as the verifier, a proof system is free to choose its masks, and the masks of this note are only 1 choice. All masks must be in the committed message, because the later messages of the opening are fixed by it and the challenges.

The analysis above is in the honest-verifier model and has 2 assumptions on the opening.

- The prover opens the committed message once, at 1 point $\mathbf{z}_m$.
- No coordinate of $\mathbf{z}_m$ is in $\mathbb{K}$.

A prover that tests its challenges has 2 tests.

- In step 1, $D$ of the $D + 1$ fold lanes have weights that are a basis of $\mathbb{E}$ over $\mathbb{K}$.
- In step 2, the matrix of the weights $\lambda_{\mathbf{u}}^{(j)}$ has an inverse.

If a PIOP queries a message more than once, or if its query point has some structure, for example a coordinate that is fixed or in $\mathbb{K}$, the masks need a new analysis. For a point with structure, the simple fallback is the conservative approach with all lanes full, which needs only 2 cell coordinates of $\mathbf{z}_m$ outside $\mathbb{K}$ and has its cost in the next section.

If the messages of the PIOP are over $\mathbb{E}$, each element takes $D = 3$ words, so the layout above needs 2 variables for the limbs and 2 more for the masks. This case has a further optimization, because an element has 3 limbs but takes 4 words, so the fourth word is free and can hold the masks, and the message needs 3 more variables in place of 4. For this, the claim point gets 2 more fixed coordinates, which give the 4 words of an element the weights $1, y^2, y, y^3$ times a common factor. The 3 steps and the 2 assumptions stay the same, and a mask of step 3 is the same word at the 3 positions with the weights $1$, $y$ and $y^3$, which add up to $1 + y + y^3 = 0$. The [membership example](https://github.com/leanEthereum/leanPCS/tree/main/crates/membership) uses a layout of this kind.

This is only 1 example of masks on top of plain WHIR, and cheaper layouts might exist.

## Cost

The padded message has 2 more variables than $m$, so it is 4 times as large. The conservative approach fills all 64 lanes, while the masks of this note leave only 40 lanes that are not zero, the 32 data lanes and the 8 odd lanes of the steps, and leanPCS does not encode a lane that is all zero.

The table shows the commit time for $m$ of $2^{18}$ to $2^{29}$ words, as a ratio to the commit time of $m$.

|                       | Commit time  |
| --------------------- | ------------ |
| Conservative approach | 3.9x to 5.2x |
| Masks of this note    | 3.1x to 4.2x |
| Saving                | 0.1x to 1.1x |

## Benchmark

The [membership example](https://github.com/leanEthereum/leanPCS/tree/main/crates/membership) of leanPCS proves the knowledge of a secret $x$ and a path of depth 32 in a SHAKE256-320 Merkle tree, for a public root and a public tag $y$ with

$$(\mathsf{leaf}, y) = \mathsf{SHAKE256}(x), \qquad \mathsf{root} = \mathsf{MerkleRoot}(\mathsf{leaf}, \mathsf{path}),$$

in zero knowledge with masks on top of plain WHIR. Its PIOP is univariate and in the style of PLONK, and it queries 3 messages at 1 point each, the preprocessed wiring, the witness and the quotient, so the proof has 3 openings. The prover time in the table is the time to make the proof and to aggregate its 3 openings into 1 leanVM proof.

|                                  | Membership |
| -------------------------------- | ---------- |
| Calldata of the proof frame      | 314 bytes  |
| Gas of the calldata              | 4,880      |
| Gas of the PIOP contract         | 15,687     |
| Gas of the PCS claims            | 5,000      |
| Gas in total                     | 25,567     |
| Laptop (Apple M4 Max, 8 threads) | 2.4 s      |
| Fast phone (Galaxy S25)          | 6.2 s      |
| Mid-range phone (Pixel 8a)       | 12.9 s     |
| Old phone (Pixel 3a)             | 56.0 s     |

## More Details

- [WHIR is already zero-knowledge](https://github.com/leanEthereum/leanPCS/blob/main/docs/leanpcs/zk_for_free.tex) is the source of the padding and of the argument of this note. It has the full proof for the conservative approach, with the Merkle tree and the Fiat-Shamir transform, which this note leaves out.
- The [leanPCS repository](https://github.com/leanEthereum/leanPCS) has a [Lean4 proof](https://github.com/leanEthereum/leanPCS/tree/main/formal/Proofs/membership) of zero knowledge in the random permutation model for its membership example. The example has a few more masks than this note, 10 odd lanes in place of 8 and more rows, for a relaxed condition on $\mathbf{z}_m$. Its bound on the statistical zero-knowledge error of a proof is below $2^{-123} + Q / 2^{165}$ for an adversary that makes $Q$ permutation queries.
- The [benchmarks of the EIP draft](https://github.com/leanEthereum/leanPCS/blob/main/eip-draft_leanPCS.md#benchmarks) and the [numbers of the repository](https://github.com/leanEthereum/leanPCS/blob/main/AGENTS.md) have the numbers of the membership example with more details, for example the parts of the gas, the prover time of each step and the peak memory.
- [`cancel.rs`](https://github.com/han0110/leanPCS/blob/cancel/crates/pcs_claim/src/cancel.rs) is a small Rust model of this note that you can run and play with. It has the 3 steps as code, and a test that checks $\mathrm{view}(\delta + t) = 0$ for random challenges.
