import Examples.Contracts.Algorithm.Sort.Partition.State

/-! The unclassified interval shrinks from both ends. The left side
contains accepted records. The right side ends just before the pivot. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Hoare

open Partition

structure Window (xs : List UInt8) (lo : Nat) (p : Int) (equal : Bool)
    (ys : List UInt8) (left right : Nat) : Prop where
  perm : ys.Perm xs
  prior : Prior ys lo p equal
  pivot : byteAt ys (xs.length - 1) = p
  low : ∀ j, lo ≤ j → j < left → byteAt ys j ≤ p
  high : ∀ j, right ≤ j → j < xs.length - 1 → p ≤ byteAt ys j

variable {xs ys : List UInt8} {lo left right : Nat} {p : Int} {equal : Bool}

theorem startWindow {pivot : Nat} (a : lo ≤ pivot) (b : pivot < xs.length)
    (prior : Prior xs lo (byteAt xs pivot) equal) :
    Window xs lo (byteAt xs pivot) equal (swapAt xs pivot (xs.length - 1)) lo (xs.length - 1) := by
  have h := initial a b prior
  exact ⟨h.perm, h.prior, h.pivot, h.low, fun _ _ _ => by omega⟩

theorem Window.accept (h : Window xs lo p equal ys left right)
    (ok : byteAt ys left ≤ byteAt ys (xs.length - 1)) :
    Window xs lo p equal ys (left + 1) right := by
  refine ⟨h.perm, h.prior, h.pivot, ?_, h.high⟩
  intro j past lt
  by_cases same : j = left
  · rwa [same, ← h.pivot]
  exact h.low j past (by omega)

theorem Window.reject (h : Window xs lo p equal ys left (right + 1))
    (ok : byteAt ys (xs.length - 1) ≤ byteAt ys right) :
    Window xs lo p equal ys left right := by
  refine ⟨h.perm, h.prior, h.pivot, h.low, ?_⟩
  intro j past lt
  by_cases same : j = right
  · rwa [same, ← h.pivot]
  exact h.high j (by omega) lt

/-- Exchange a rejected record at the left cursor with an accepted record
at the right cursor. Both move to their final side of the partition. -/
theorem Window.exchange (h : Window xs lo p equal ys left (right + 1))
    (bounds : lo ≤ left ∧ left < right ∧ right < xs.length - 1)
    (reject : byteAt ys (xs.length - 1) ≤ byteAt ys left)
    (accept : byteAt ys right ≤ byteAt ys (xs.length - 1)) :
    Window xs lo p equal (swapAt ys left right) (left + 1) right := by
  have size := h.perm.length_eq
  have l : left < ys.length := by omega
  have r : right < ys.length := by omega
  refine ⟨(swapAt_perm l r).trans h.perm, h.prior.swap bounds.1 (by omega) l r, ?_, ?_, ?_⟩
  · rw [byteAt_swap l r, ite_eq_right (by omega : right ≠ xs.length - 1),
      ite_eq_right (by omega : left ≠ xs.length - 1), h.pivot]
  · intro j past lt
    rw [byteAt_swap l r, ite_eq_right (by omega : right ≠ j)]
    split
    · rwa [← h.pivot]
    exact h.low j past (by omega)
  · intro j past lt
    rw [byteAt_swap l r, ite_eq_right (by omega : left ≠ j)]
    split
    · rwa [← h.pivot]
    exact h.high j (by omega) lt

/-- Once the cursors meet, both algorithms have the same two contiguous
groups. The same final exchange places the pivot between them. -/
theorem Window.finish (h : Window xs lo p equal ys left left)
    (a : lo ≤ left) (inside : left < xs.length) :
    Divided xs lo equal (swapAt ys left (xs.length - 1)) left :=
  Scanned.finish ⟨h.perm, h.prior, h.pivot, h.low, h.high⟩ a inside

end SomeLang.Examples.Contracts.Algorithm.Sort.Hoare
