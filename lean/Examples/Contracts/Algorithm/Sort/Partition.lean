import Examples.Contracts.Algorithm.Sort.Partition.State

/-! A forward scan with a parked pivot. A rejected byte swaps with itself. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

def scan (ys : List UInt8) (last : Nat) (equal : Bool) (left i : Nat) : List UInt8 × Nat :=
  if i < last then
    if accepts equal (byteAt ys i) (byteAt ys last) then
      scan (swapAt ys left i) last equal (left + 1) (i + 1)
    else
      scan (swapAt ys i i) last equal left (i + 1)
  else (swapAt ys left last, left)
termination_by last - i

theorem scan_correct {xs ys : List UInt8} {lo left i : Nat} {equal : Bool} {p : Int}
    (inv : Scanned xs lo p equal ys left i) (inside : lo ≤ left ∧ left ≤ i ∧ i < xs.length) :
    Result xs lo equal (scan ys (xs.length - 1) equal left i) := by
  rw [scan]
  split
  · rename_i more
    split
    · rename_i take
      exact scan_correct (inv.accept inside.1 inside.2.1 more (accepted take)) (by omega)
    · rename_i skip
      exact scan_correct (inv.reject more (rejected skip)) (by omega)
  · rw [show i = xs.length - 1 by omega] at inv
    exact ⟨inside.1, by omega, by rw [swapAt_length, inv.perm.length_eq],
      inv.finish inside.1 (by omega)⟩
termination_by xs.length - 1 - i
decreasing_by all_goals omega

def lomuto (xs : List UInt8) (lo pivot : Nat) (equal : Bool) : List UInt8 × Nat :=
  let last := xs.length - 1
  scan (swapAt xs pivot last) last equal lo lo

theorem lomuto_correct {xs : List UInt8} {lo pivot : Nat} {equal : Bool}
    (inside : lo ≤ pivot ∧ pivot < xs.length)
    (prior : Prior xs lo (byteAt xs pivot) equal) :
    Result xs lo equal (lomuto xs lo pivot equal) :=
  scan_correct (initial inside.1 inside.2 prior) (by omega)

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
