import SomeLang

/-! Exercise proof search independently of the MIR evaluator. -/

namespace AutomationTests
open SomeLang SomeLang.Proof

-- An ordinary existential must not select the Returns witness rule.
example : ∃ x : Nat, x = 4 := by some_auto

example : (List.range 15).sum = 105 := by some_auto
example (xs : List Nat) : xs.reverse.reverse = xs := by some_auto
example (α : Type) (a : α) (P : Prop) (h : α → P) : P := by some_auto

private def scale (x : Int) : Int := 2 * x + 3
attribute [local crush_unfold] scale

-- Only Crush receives the unfolding hint. The caller's trust options
-- must not allow the solver to bypass reconstruction.
set_option crush.trust "trust" in
set_option crush.reconstruct.trustNativeDecide true in
set_option crush.reconstruct.trustBvDecide true in
theorem scaled (x y : Int) (h : x ≤ y) : scale x ≤ scale y := by
  some_auto

#check_mir_proof scaled : ∀ x y : Int, x ≤ y → scale x ≤ scale y

-- Failed search must leave the goal and hypotheses available.
example (x : Int) : scale x = 2 * x + 3 := by
  fail_if_success have : scale x < scale x := by some_auto
  rfl

end AutomationTests
