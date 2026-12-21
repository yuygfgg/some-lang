import SomeLang.Bytes

/-!
A boundary power is the first different binary digit of the normalized run
midpoints. The numerator difference doubles at each common digit.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

/-- First differing digit of `a / (2n)` and `b / (2n)`, numbered from one. -/
inductive Power (n : Int) : Int → Int → Int → Prop where
  | split (low : a < n) (high : n ≤ b) : Power n a b 1
  | zero (low : b < n) (tail : Power n (2 * a) (2 * b) p) : Power n a b (p + 1)
  | one (high : n ≤ a) (tail : Power n (2 * (a - n)) (2 * (b - n)) p) :
      Power n a b (p + 1)

/-- Use unbounded numerators for the two normalized run midpoints. The
source computes the same two updates with complements to avoid overflow. -/
def firstDifference (n a b : Int) : Int :=
  if 0 ≤ a ∧ a < b ∧ b < 2 * n then
    if n ≤ a then firstDifference n (2 * (a - n)) (2 * (b - n)) + 1
    else if b < n then firstDifference n (2 * a) (2 * b) + 1
    else 1
  else 0
termination_by (2 * n - (b - a)).toNat
decreasing_by all_goals omega

theorem firstDifference_correct {n a b : Int} (inside : 0 ≤ a ∧ a < b ∧ b < 2 * n) :
    Power n a b (firstDifference n a b) := by
  rw [firstDifference, ite_eq_left inside]
  split
  · exact .one (by omega) (firstDifference_correct (by omega))
  split
  · exact .zero (by omega) (firstDifference_correct (by omega))
  · exact .split (by omega) (by omega)
termination_by (2 * n - (b - a)).toNat
decreasing_by all_goals omega

private theorem Power.distance {n a b p : Int} (digits : Power n a b p)
    (inside : 0 ≤ a ∧ a < b ∧ b < 2 * n) :
    1 ≤ p ∧ 2 ^ (p.toNat - 1) * (b - a).toNat < (2 * n).toNat := by
  induction digits with
  | split => simp; omega
  | @zero b a p low tail ih =>
    obtain ⟨pos, bound⟩ := ih (by omega)
    refine ⟨by omega, ?_⟩
    rw [show (p + 1).toNat - 1 = p.toNat - 1 + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
    rw [show 2 * (b - a).toNat = (2 * b - 2 * a).toNat by omega]
    exact bound
  | @one a b p high tail ih =>
    obtain ⟨pos, bound⟩ := ih (by omega)
    refine ⟨by omega, ?_⟩
    rw [show (p + 1).toNat - 1 = p.toNat - 1 + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
    rw [show 2 * (b - a).toNat = (2 * (b - n) - 2 * (a - n)).toNat by omega]
    exact bound

/-- The midpoints start at least two numerator units apart. The strictly
increasing powers on the call stack therefore fit in 64 levels. -/
theorem Power.bound {lo mid hi n p : Int} (digits : Power n (lo + mid) (mid + hi) p)
    (size : IntTy.usize.inRange n) (inside : 0 ≤ lo ∧ lo < mid ∧ mid < hi ∧ hi ≤ n) : p ≤ 64 := by
  obtain ⟨_, distance⟩ := digits.distance (by omega)
  by_cases done : p ≤ 64
  · exact done
  have exp : 2 ^ 64 ≤ 2 ^ (p.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have gap : 2 ≤ (mid + hi - (lo + mid)).toNat := by omega
  have := Nat.mul_le_mul exp gap
  rw [IntTy.inRange_usize] at size
  omega

end SomeLang.Examples.Contracts.Algorithm.StableSort
