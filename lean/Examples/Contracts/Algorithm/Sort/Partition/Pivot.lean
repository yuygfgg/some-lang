import Examples.Contracts.Algorithm.Sort.Partition.Sample

/-! Sample three disjoint sections. For 64 elements or more, sample
recursively within each section before selecting the final median. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Model

def choosePivot (xs : List UInt8) (lo n : Nat) : Nat :=
  let step := n / 8
  let b := lo + 4 * step
  let c := lo + 7 * step
  if n < 64 then median3 xs lo b c
  else median3 xs (choosePivot xs lo step) (choosePivot xs b step) (choosePivot xs c step)
termination_by n
decreasing_by all_goals omega

theorem choosePivot_correct (xs : List UInt8) (lo n : Nat) (large : 8 ≤ n) :
    lo ≤ choosePivot xs lo n ∧ choosePivot xs lo n < lo + n := by
  rw [choosePivot]
  dsimp only
  split
  · have := (median3_selects_median xs lo (lo + 4 * (n / 8)) (lo + 7 * (n / 8))).1
    omega
  · have left := choosePivot_correct xs lo (n / 8) (by omega)
    have mid := choosePivot_correct xs (lo + 4 * (n / 8)) (n / 8) (by omega)
    have right := choosePivot_correct xs (lo + 7 * (n / 8)) (n / 8) (by omega)
    have := (median3_selects_median xs (choosePivot xs lo (n / 8))
      (choosePivot xs (lo + 4 * (n / 8)) (n / 8))
      (choosePivot xs (lo + 7 * (n / 8)) (n / 8))).1
    omega
termination_by n
decreasing_by all_goals omega

end SomeLang.Examples.Contracts.Algorithm.Sort.Model
