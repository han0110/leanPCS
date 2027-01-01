/-
  LeanPcs.Protocol.EndToEnd.Front.StackAt

  The stack's multilinear extension at a point, what a claim reads.
-/

module

import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.ToArkLib.Whir.Ood
import LeanPcs.Protocol.Whir.Sound.Prob
public import LeanVM.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.Compile.SpecRules.Leaves
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Data.Set.Card

/-!
# The stack's extension at a point

`stackAt q z`: the multilinear extension of the stack `q` at `z`, with the verifier's `eq_eval`
against the cube points (`boolPoint`): what a claim `(eq(z, ·), y)` reads.
-/

namespace LeanPcs.Protocol.EndToEnd.Front
open LeanVM.Protocol LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

variable {μ : ℕ}

/-- The stack's multilinear extension at `z`, with the verifier's `eq_eval`. -/
def stackAt (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

end
end LeanPcs.Protocol.EndToEnd.Front
