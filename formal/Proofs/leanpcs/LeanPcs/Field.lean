/-
  LeanPcs.Field

  Lemmas about the fields `K` and `E` of `LeanVM.Parameters.Field` in characteristic two: sums,
  products and the xor of two lanes.
-/

module

public import LeanVM.Parameters.Field
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace LeanPcs.Field

open LeanVM.Parameters

/-- `2 = 0` in `E`. -/
theorem two_eq_zero_E : (2 : E) = 0 := CharTwo.two_eq_zero

/-- `x + x = 0` in `E`. -/
theorem add_self_E (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- `x + x = 0` in `K`. -/
theorem add_self_K (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- `ofK` of a finite sum is the sum of the `ofK`s. -/
theorem ofK_sum {ι : Type*} (s : Finset ι) (f : ι → K) : ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K E) f s

/-- `ofK` of a finite product is the product of the `ofK`s. -/
theorem ofK_prod {ι : Type*} (s : Finset ι) (f : ι → K) : ofK (∏ i ∈ s, f i) = ∏ i ∈ s, ofK (f i) :=
  map_prod (algebraMap K E) f s

/-- The element of the xor of two lanes is the sum of their elements. -/
theorem ofLane_xor (a b : UInt64) : K.ofLane (a ^^^ b) = K.ofLane a + K.ofLane b := rfl

end LeanPcs.Field

end
