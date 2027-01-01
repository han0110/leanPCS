module

public import Security.LeanPcs
public import Common.MonadMorphism
public import LeanPcs.Natural

/-!
# The honest prover of leanPCS with a tree hash of its own

The statement's prover and verifier hash the leaves and the nodes of their Merkle trees with
SHAKE256-320 over the permutation they are given. Here that hash is a call `H` of its own, beside
the permutation `π`, which still computes the claim's seed (SHAKE256-320 of the claim's bytes,
then one permutation), runs the duplex and grinds.

* `levelsH`, `buildTreeH`, `runFromH`: the prover's trees and its run.
* `climbLevelsH`, `openH`, `runH`, `verifyFoldsH`: the verifier's run.
* `commitH`, `proveH`, `Zk.commitH`, `Zk.proveH`: the commitment and the opening, plain and in the
  zero-knowledge layout.

With `H = shake256_320With π` they are the statement's (`Zk.commit_eq_commitH`,
`Zk.prove_eq_proveH`), and each commutes with a monad morphism (`Zk.commitH_natural`,
`Zk.proveH_natural`).
-/

@[expose] public section

open Spec.LeanPcs.Prover

namespace LeanPcs

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural)

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom

/-! ## The definitions -/

/-- The state of a run: the sponge, the bytes not yet read, and the roots read so far, each with
the height of its tree and the width of its leaves. -/
structure _root_.Spec.LeanPcs.PcsState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest320 × Nat × Nat)

/-- A state of the statement's run as a state of `runH`, what the run read dropped. -/
def LeanPcsState.toPcs (s : LeanPcsState) : PcsState := ⟨s.sponge, s.proof, s.roots⟩

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- The hash of a leaf through `H`. -/
def hashLeafH (leaf : List K) : M Digest320 := H (leaf.flatMap K.toBytes)

/-- The hash of a node through `H`. -/
def hashPairH (left right : Digest320) : M Digest320 := H (Spec.LeanPcs.digestBytes left ++ Spec.LeanPcs.digestBytes
    right)

/-- `climbLevels` with the node digests `H`. -/
def climbLevelsH : Nat → List (Nat × Digest320) → Bytes →
    M (Option (List (Nat × Digest320) × Bytes))
  | 0, nodes, bytes => pure (some (nodes, bytes))
  | height + 1, nodes, bytes => match Spec.LeanPcs.pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let parents ← pairs.mapM fun (i, left, right) ↦ do pure (i, ← hashPairH H left right)
      climbLevelsH height parents bytes

/-- `openWith` with the leaf and node digests `H`. -/
def openH (root : Digest320) (height width : Nat) (positions : List Nat) (bytes : Bytes) :
    M (Option (List (List K) × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack width bytes).map fun (words, bytes) ↦ (acc ++ [(q, words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← hashLeafH H leaf)
    match ← climbLevelsH H height nodes bytes with
    | none => pure none
    | some (top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes))
      else pure none

/-- `run` with the Merkle digests `H` and the duplex over `π`. -/
def runH {A : Type} : VerifierProgram A → PcsState → M (Option (A × PcsState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      runH (k x) { s with sponge := sponge, proof := rest }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    runH (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      if powOk bits pow then runH k { s with sponge := sponge, proof := rest }
      else pure none
    | _, _ => pure none
  | .commit height width k, s => match takeRoot s.proof, s.sponge.ground with
    | some (root, low, high, rest), none => do
      let sponge ← absorb π s.sponge low dsObserve
      let sponge ← absorb π sponge high dsObserve
      let roots := s.roots ++ [(root, height, width)]
      runH k { s with sponge := sponge, proof := rest, roots := roots }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width) => do
      match ← openH H root height width ps s.proof with
      | some (leaves, rest) => runH (k leaves) { s with proof := rest }
      | none => pure none
    | none => pure none

/-- `verifyFoldsWith` with the Merkle digests `H`. -/
def verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : M (Option (List E)) :=
  match Spec.LeanPcs.ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let seed ← Spec.LeanPcs.claimSeedWith π shape commitment claim
    let program := Spec.LeanPcs.verifyWhir levels shape.n claim.point.toList claim.value
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes)]
    match ← runH H π program ⟨⟨seed, [], none⟩, proof, roots⟩ with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

namespace Prover

/-- `levelsM` with the node digests `H`. -/
def levelsH : Nat → Array Digest320 → M (List (Array Digest320))
  | 0, level => pure [level]
  | k + 1, level => do
    let parents ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairH H (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    let rest ← levelsH k parents
    pure (level :: rest)

/-- `buildTreeM` with the leaf and node digests `H`. -/
def buildTreeH (height : Nat) (word : Word) : M Tree := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafH H (word x)
  let levels ← levelsH H height leaves
  pure ⟨height, word, levels.toArray⟩

/-- `runFrom` with the Merkle digests `H` and the duplex and the grinds over `π`. -/
def runFromH (fuel : Nat) {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List Tree → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    let rest ← runFromH fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze π sp
    runFromH fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceBelow π bits sp fuel with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      let rest ← runFromH fuel k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ k, S, sp, cs => do
    let tree ← buildTreeH H ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFromH fuel k (Script.afterCommit S) sp1 (cs ++ [tree])
    pure (rest.map (low.toBytes ++ high.toBytes ++ ·))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some tree => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFromH fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.map (· ++ tree.openingBytes ps))

/-- `Prover.commit` with the tree's digests `H`. -/
def commitH (shape : Shape) (words : Vector K (2 ^ shape.n)) : M (Option (Committed shape)) := do
  let some (first :: _) := Spec.LeanPcs.ladder shape.n shape.logInvRate | pure none
  let tree ← buildTreeH H (levelHeight shape.n first.whir)
    (stackWordFast shape.n shape.logInvRate 64 words.toArray)
  return some ⟨words, ⟨tree.root⟩, tree⟩

/-- `Prover.prove` with the Merkle digests `H`. -/
def proveH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) (fuel : Nat) :
    M (Option Proof) := do
  let some levels := Spec.LeanPcs.ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let seed ← Spec.LeanPcs.claimSeedWith π shape committed.commitment claim
  let verifier := Spec.LeanPcs.verifyWhir levels shape.n point.toList claim.value
  let prover := proveWhir levels shape.n committed.words.toArray point.toList
  runFromH H π fuel verifier (some prover) ⟨seed, [], none⟩ [committed.tree]

/-- `Prover.Zk.commit` with the tree's digests `H`. -/
def Zk.commitH {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) : M (Option (Committed ⟨n + 2, logInvRate⟩)) := do
  if n + 2 < Spec.LeanPcs.Zk.minVariables then return none
  Prover.commitH H ⟨n + 2, logInvRate⟩ (Spec.LeanPcs.Zk.table data masks)

/-- `Prover.Zk.prove` with the Merkle digests `H`, of the prover's trees and of the verifier's
run. -/
def Zk.proveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !Spec.LeanPcs.Zk.hides p then return none
  let point := Spec.LeanPcs.Zk.point p
  let some proof ← Prover.proveH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take LeanVM.Parameters.Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Prover

end Defs

/-! ## The statement's forms are these at SHAKE256-320 -/

section Bridge

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The statement's leaf hash is `hashLeafH` at SHAKE256-320 over `π`. -/
theorem hashLeafWith_eq_hashLeafH : hashLeafWith π = hashLeafH (shake256_320With π) := rfl

/-- The statement's node hash is `hashPairH` at SHAKE256-320 over `π`. -/
theorem hashPairWith_eq_hashPairH : hashPairWith π = hashPairH (shake256_320With π) := rfl

/-- The statement's `climbLevels` is `climbLevelsH` at SHAKE256-320 over `π`, the levels'
pairs dropped. -/
theorem climbLevels_eq_climbLevelsH [LawfulMonad M] (height : Nat) :
    ∀ (nodes : List (Nat × Digest320)) (bytes : Bytes),
      (Option.map fun r ↦ r.2) <$> Spec.LeanPcs.climbLevels π height nodes bytes =
        climbLevelsH (shake256_320With π) height nodes bytes := by
  induction height with
  | zero => intro nodes bytes; simp [Spec.LeanPcs.climbLevels, climbLevelsH]
  | succ height ih =>
    intro nodes bytes
    simp only [Spec.LeanPcs.climbLevels, climbLevelsH, hashPairWith_eq_hashPairH]
    rcases Spec.LeanPcs.pairUp nodes bytes with _ | ⟨pairs, b⟩
    · simp
    · simp only [map_bind, ← ih]
      refine bind_congr fun up ↦ ?_
      rw [map_eq_pure_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨levels, top, rest⟩ <;> simp

/-- The statement's `openWith` is `openH` at SHAKE256-320 over `π`, the leaves of the openings
kept. -/
theorem openWith_eq_openH [LawfulMonad M] (root : Digest320) (height width : Nat)
    (positions : List Nat) (bytes : Bytes) :
    (Option.map fun r ↦ (r.1.map (·.leaf), r.2)) <$>
        Spec.LeanPcs.openWith π root height width positions bytes =
      openH (shake256_320With π) root height width positions bytes := by
  simp only [Spec.LeanPcs.openWith, openH, hashLeafWith_eq_hashLeafH]
  split
  next heq => simp [heq]
  next heq =>
    simp only [heq, map_bind, ← climbLevels_eq_climbLevelsH, bind_map_left, bind_pure_comp]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp
    · simp only [Option.map_some]
      split <;> simp [Function.comp_def]

/-- The statement's `run` is `runH` at SHAKE256-320 over `π`, what the run read dropped. -/
theorem run_eq_runH [LawfulMonad M] {A : Type} (P : VerifierProgram A) :
    ∀ (sponge : Sponge) (proof : Bytes) (roots : List (Digest320 × Nat × Nat)) (read : Read),
      (Option.map fun r ↦ (r.1, r.2.toPcs)) <$> Spec.LeanPcs.run π P ⟨sponge, proof, roots, read⟩ =
        runH (shake256_320With π) π P ⟨sponge, proof, roots⟩ := by
  induction P with
  | ret a => intro sponge proof roots read; simp [Spec.LeanPcs.run, runH, LeanPcsState.toPcs]
  | fail => intro sponge proof roots read; simp [Spec.LeanPcs.run, runH]
  | read k ih =>
    intro sponge proof roots read
    simp only [Spec.LeanPcs.run, runH]
    rcases takeScalar proof with _ | ⟨x, rest⟩ <;> rcases sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp ↦ ih x _ _ _ _
    · simp
  | sample k ih =>
    intro sponge proof roots read
    simp only [Spec.LeanPcs.run, runH, map_bind]
    exact bind_congr fun r ↦ ih r.1 _ _ _ _
  | grind bits k ih =>
    intro sponge proof roots read
    simp only [Spec.LeanPcs.run, runH]
    rcases takeScalar proof with _ | ⟨n, rest⟩ <;> rcases sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _ _ _
      · simp
    · simp
  | commit height width k ih =>
    intro sponge proof roots read
    simp only [Spec.LeanPcs.run, runH]
    rcases takeRoot proof with _ | ⟨root, low, high, rest⟩ <;> rcases sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ih _ _ _ _
    · simp
  | query i ps k ih =>
    intro sponge proof roots read
    simp only [Spec.LeanPcs.run, runH]
    rcases roots[i]? with _ | ⟨root, height, width⟩
    · simp
    · simp only [map_bind, ← openWith_eq_openH, bind_map_left]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · simp
      · exact ih _ _ _ _ _

/-- The statement's `verifyFoldsWith` is `verifyFoldsH` at SHAKE256-320 over `π`. -/
theorem verifyFoldsWith_eq_verifyFoldsH [LawfulMonad M] (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    verifyFoldsWith π shape commitment claim proof =
      verifyFoldsH (shake256_320With π) π shape commitment claim proof := by
  unfold verifyFoldsWith verifyFoldsH
  rcases Spec.LeanPcs.ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · rfl
  · rfl
  · dsimp only
    refine bind_congr fun seed ↦ ?_
    rw [← run_eq_runH π _ _ _ _ {}, bind_map_left]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | ⟨folds, s⟩ <;> rfl

namespace Prover

/-- The statement's `levelsM` is `levelsH` at SHAKE256-320 over `π`. -/
theorem levelsM_eq_levelsH (k : Nat) : ∀ level : Array Digest320,
    levelsM π k level = levelsH (shake256_320With π) k level := by
  induction k with
  | zero => intro level; rfl
  | succ k ih =>
    intro level
    simp only [levelsM, levelsH, hashPairWith_eq_hashPairH, ih]

/-- The statement's `buildTreeM` is `buildTreeH` at SHAKE256-320 over `π`. -/
theorem buildTreeM_eq_buildTreeH (height : Nat) (word : Word) :
    buildTreeM π height word = buildTreeH (shake256_320With π) height word := by
  simp only [buildTreeM, buildTreeH, levelsM_eq_levelsH, hashLeafWith_eq_hashLeafH]

/-- The statement's `runFrom` is `runFromH` at SHAKE256-320 over `π`. -/
theorem runFrom_eq_runFromH {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List Tree),
      Spec.LeanPcs.Prover.runFrom π P S sp cs =
        runFromH (shake256_320With π) π grindTries P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [Spec.LeanPcs.Prover.runFrom, runFromH, ih]
  | sample k ih => intro S sp cs; simp only [Spec.LeanPcs.Prover.runFrom, runFromH, ih]
  | grind bits k ih => intro S sp cs; simp only [Spec.LeanPcs.Prover.runFrom, runFromH, ih]; rfl
  | commit height width k ih =>
    intro S sp cs
    simp only [Spec.LeanPcs.Prover.runFrom, runFromH, buildTreeM_eq_buildTreeH, ih]
  | query i ps k ih => intro S sp cs; simp only [Spec.LeanPcs.Prover.runFrom, runFromH, ih]; rfl

/-- The statement's `Prover.commit` is `commitH` at SHAKE256-320 over `π`. -/
theorem commit_eq_commitH (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    Spec.LeanPcs.Prover.commit π shape words = commitH (shake256_320With π) shape words := by
  simp only [Spec.LeanPcs.Prover.commit, commitH, buildTreeM_eq_buildTreeH]
  rfl

/-- The statement's `Prover.prove` is `proveH` at SHAKE256-320 over `π`. -/
theorem prove_eq_proveH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) :
    Spec.LeanPcs.Prover.prove π committed point =
      proveH (shake256_320With π) π committed point grindTries := by
  simp only [Spec.LeanPcs.Prover.prove, proveH, runFrom_eq_runFromH]
  rfl

/-- **The statement's commitment in the layout** is `Zk.commitH` at SHAKE256-320 over `π`. -/
theorem Zk.commit_eq_commitH {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) :
    Zk.commit π logInvRate data masks =
      Zk.commitH (shake256_320With π) logInvRate data masks := by
  simp only [Zk.commit, Zk.commitH, Prover.commit_eq_commitH]

/-- **The statement's opening in the layout** is `Zk.proveH` at SHAKE256-320 over `π`. -/
theorem Zk.prove_eq_proveH [LawfulMonad M] {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) :
    Zk.prove π committed p = Zk.proveH (shake256_320With π) π committed p grindTries := by
  simp only [Zk.prove, Zk.proveH, Prover.prove_eq_proveH, verifyFoldsWith_eq_verifyFoldsH]
  rfl

end Prover

end Bridge

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with the climb of the levels. -/
theorem climbLevelsH_natural : ∀ (height : Nat) (nodes : List (Nat × Digest320)) (bytes : Bytes),
    φ (climbLevelsH H height nodes bytes) = climbLevelsH (fun x ↦ φ (H x)) height nodes bytes
  | 0, nodes, bytes => hpure _
  | height + 1, nodes, bytes => by
    simp only [climbLevelsH]
    split
    · exact hpure _
    · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
        hashPairH, climbLevelsH_natural height]

/-- A monad morphism commutes with an opening. -/
theorem openH_natural (root : Digest320) (height width : Nat) (positions : List Nat)
    (bytes : Bytes) :
    φ (openH H root height width positions bytes) =
      openH (fun x ↦ φ (H x)) root height width positions bytes := by
  unfold openH
  dsimp only
  split
  · exact hpure _
  · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
      hashLeafH, climbLevelsH_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

/-- A monad morphism commutes with the verifier's run. -/
theorem runH_natural {A : Type} (P : VerifierProgram A) : ∀ s : PcsState,
    φ (runH H π P s) = runH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [runH, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps k ih =>
    intro s
    simp only [runH]
    split
    · simp only [hbind, openH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

/-- A monad morphism commutes with the verifier's folds. -/
theorem verifyFoldsH_natural (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    φ (verifyFoldsH H π shape commitment claim proof) =
      verifyFoldsH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) shape commitment claim proof := by
  unfold verifyFoldsH
  split
  · simp only [hbind, claimSeedWith_natural φ hpure hbind, runH_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

namespace Prover

/-- A monad morphism commutes with the levels of a tree. -/
theorem levelsH_natural : ∀ (k : Nat) (level : Array Digest320),
    φ (levelsH H k level) = levelsH (fun x ↦ φ (H x)) k level
  | 0, level => hpure _
  | k + 1, level => by
    simp only [levelsH, hbind, hpure, arrayMapM_natural φ hpure hbind,
      hashPairH, levelsH_natural k]

/-- A monad morphism commutes with the building of a tree. -/
theorem buildTreeH_natural (height : Nat) (word : Word) :
    φ (buildTreeH H height word) = buildTreeH (fun x ↦ φ (H x)) height word := by
  simp only [buildTreeH, hbind, hpure, arrayMapM_natural φ hpure hbind,
    hashLeafH, levelsH_natural φ hpure hbind]

/-- A monad morphism commutes with the prover's run. -/
theorem runFromH_natural (fuel : Nat) {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List Tree),
      φ (runFromH H π fuel P S sp cs) =
        runFromH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFromH, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromH, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromH, hbind, findNonceBelow_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w k ih =>
    intro S sp cs
    simp only [runFromH, hbind, buildTreeH_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromH]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- A monad morphism commutes with the commitment. -/
theorem commitH_natural (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    φ (commitH H shape words) = commitH (fun x ↦ φ (H x)) shape words := by
  unfold commitH
  split
  · simp only [hbind, hpure, buildTreeH_natural φ hpure hbind]
  · exact hpure _

/-- A monad morphism commutes with the opening. -/
theorem proveH_natural {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) :
    φ (proveH H π committed point fuel) =
      proveH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed point fuel := by
  unfold proveH
  split
  · simp only [hbind, claimSeedWith_natural φ hpure hbind, runFromH_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with the commitment in the layout.** -/
theorem Zk.commitH_natural {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) :
    φ (Zk.commitH H logInvRate data masks) =
      Zk.commitH (fun x ↦ φ (H x)) logInvRate data masks := by
  simp only [Zk.commitH]
  split
  · exact hpure _
  · exact Prover.commitH_natural φ hpure hbind H _ _

/-- **A monad morphism commutes with the opening in the layout.** -/
theorem Zk.proveH_natural {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    φ (Zk.proveH H π committed p fuel) =
      Zk.proveH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed p fuel := by
  unfold Zk.proveH
  split
  · exact hpure _
  · simp only [hbind, Prover.proveH_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | proof
    · exact hpure _
    · simp only [hbind, verifyFoldsH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | folds <;> exact hpure _

end Prover

end Natural

end LeanPcs

end
