import Init

/-! Every halving of the input length adds two quicksort iterations. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Model

def depthLimit (n : Nat) : Nat :=
  if 1 < n then depthLimit (n / 2) + 2 else 0
termination_by n
decreasing_by omega

theorem depthLimit_exact (n : Nat) : depthLimit n = 2 * n.log2 := by
  rw [depthLimit, Nat.log2_def]
  split
  · rw [depthLimit_exact, ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right (by omega)]
termination_by n
decreasing_by omega

end SomeLang.Examples.Contracts.Algorithm.Sort.Model
