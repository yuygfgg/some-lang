import Examples.Contracts.Algorithm.Sort.Hoare.State

/-! The backward scan starts when the left element belongs on the right.
It stops at the first misplaced element or when the two cursors meet. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Hoare
open Partition

def scan (ys : List UInt8) (last : Nat) (equal : Bool)
    (left right : Nat) (backward : Bool) : List UInt8 × Nat :=
  if left < right then
    if !backward && accepts equal (byteAt ys left) (byteAt ys last) then
      scan ys last equal (left + 1) right false
    else if left = right - 1 then
      (swapAt ys left last, left)
    else if accepts equal (byteAt ys (right - 1)) (byteAt ys last) then
      scan (swapAt ys left (right - 1)) last equal (left + 1) (right - 1) false
    else
      scan ys last equal left (right - 1) true
  else (swapAt ys left last, left)
termination_by right - left
decreasing_by all_goals omega

theorem scan_correct {xs ys : List UInt8} {lo left right : Nat} {equal backward : Bool} {p : Int}
    (inv : Window xs lo p equal ys left right)
    (bounds : lo ≤ left ∧ left ≤ right ∧ right < xs.length)
    (blocked : backward → byteAt ys (xs.length - 1) ≤ byteAt ys left) :
    Result xs lo equal (scan ys (xs.length - 1) equal left right backward) := by
  rw [scan]
  split
  · split
    · rename_i take
      simp only [Bool.and_eq_true] at take
      exact scan_correct (inv.accept (accepted take.2))
        (by omega) (by simp)
    · rename_i stop
      have reject : byteAt ys (xs.length - 1) ≤ byteAt ys left := by
        cases backward
        · exact rejected (equal := equal) (by simpa using stop)
        · exact blocked rfl
      have next : Window xs lo p equal ys left (right - 1 + 1) := by
        rwa [Nat.sub_add_cancel (by omega)]
      split
      · rename_i meet
        have done := next.reject (by rwa [← meet])
        rw [← meet] at done
        exact ⟨bounds.1, by omega, by rw [swapAt_length, inv.perm.length_eq],
          done.finish bounds.1 (by omega)⟩
      split
      · rename_i found
        exact scan_correct (next.exchange (by omega) reject (accepted found)) (by omega) (by simp)
      · rename_i more
        exact scan_correct (next.reject (rejected more)) (by omega) (fun _ => reject)
  · rw [show right = left by omega] at inv
    exact ⟨bounds.1, by omega, by rw [swapAt_length, inv.perm.length_eq],
      inv.finish bounds.1 (by omega)⟩
termination_by right - left
decreasing_by all_goals omega

def partition (xs : List UInt8) (lo pivot : Nat) (equal : Bool) : List UInt8 × Nat :=
  let last := xs.length - 1
  scan (swapAt xs pivot last) last equal lo last false

theorem partition_correct {xs : List UInt8} {lo pivot : Nat} {equal : Bool}
    (inside : lo ≤ pivot ∧ pivot < xs.length) (prior : Prior xs lo (byteAt xs pivot) equal) :
    Result xs lo equal (partition xs lo pivot equal) :=
  scan_correct (startWindow inside.1 inside.2 prior) (by omega) (by simp)

end SomeLang.Examples.Contracts.Algorithm.Sort.Hoare
