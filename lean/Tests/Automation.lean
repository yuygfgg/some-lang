import SomeLang

/-! Exercise proof search independently of the MIR evaluator. -/

namespace AutomationTests
open SomeLang SomeLang.Proof

-- An ordinary existential must not select the Returns witness rule.
example : ∃ x : Nat, x = 4 := by some_auto

example : (List.range 15).sum = 105 := by some_auto
example (xs : List Nat) : xs.reverse.reverse = xs := by some_auto
example (α : Type) (a : α) (P : Prop) (h : α → P) : P := by some_auto

section
set_option someLang.proof.smtBudgetMs 0

-- Bounds can come from both positive and negated branch conditions.
example (x y : Int) (hx : -8 ≤ x ∧ x < 9) (hy : ¬y ≤ -10) (hy' : y ≤ 12) :
    -96 ≤ x * y ∧ x * y ≤ 96 := by some_auto

-- The counter inherits the type bound of the limit before the increment.
example (i n : Int) (h : IntTy.i8.inRange n) (lo : -10 ≤ i) (lt : decide (i < n) = true) :
    -1270 ≤ i * (i + 1) ∧ i * (i + 1) ≤ 16002 := by some_auto

example (x y : Int) (hx : IntTy.i8.inRange x) (hy : IntTy.i8.inRange y) :
    0 ≤ x * x + y * y ∧ x * x + y * y ≤ 32768 := by some_auto

example (x y a b : Int) (hx : 0 < x) (hy : 0 < y) (ha : x < a) (hb : y < b) :
    x * y ≤ (a - 1) * (b - 1) := by some_auto

example (x y : Int) (pos : 0 < y) : x.tmod y < y := by some_auto

example (x y : Int) (lo : 0 ≤ x) : 0 ≤ x.tmod y := by some_auto

example (x y : Int) : x.tdiv y * y + x.tmod y = x := by some_auto

example (x n i : Int) (hx : 0 ≤ x) (lo : 0 ≤ i) (hi : i ≤ n) :
    0 ≤ i * x.tdiv n ∧ i * x.tdiv n ≤ x := by some_auto

end

private def scale (x : Int) : Int := 2 * x + 3
attribute [local crush_unfold] scale

-- Neither switch may invoke a solver, even for a valid SMT goal.
example (x y : Int) (h : x ≤ y) : scale x ≤ scale y := by
  fail_if_success set_option someLang.proof.smtBudgetMs 0 in some_auto
  fail_if_success set_option crush.backend "none" in some_auto
  unfold scale
  omega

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
