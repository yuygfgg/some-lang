import Examples.Contracts.Algorithm.Sort.Order

/-! Insertion sort moves one byte at a time through the ordered prefix. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Insertion

def shift (ys : List UInt8) (j : Nat) : List UInt8 :=
  if 0 < j ∧ byteAt ys j < byteAt ys (j - 1) then
    shift (swapAt ys (j - 1) j) (j - 1)
  else ys
termination_by j

theorem shift_correct {ys : List UInt8} {k j : Nat} (inv : Inserting ys k j)
    (inside : j < ys.length) :
    (shift ys j).Perm ys ∧ Run (shift ys j) (k + 1) false := by
  rw [shift]
  split
  · rename_i move
    obtain ⟨perm, sorted⟩ := shift_correct (inv.step move.1 inside move.2)
      (by rw [swapAt_length]; omega)
    exact ⟨perm.trans (swapAt_perm (by omega) inside), sorted⟩
  · exact ⟨.refl _, inv.done (by intro; omega)⟩
termination_by j
decreasing_by omega

@[simp] theorem shift_length (ys : List UInt8) (j : Nat) :
    (shift ys j).length = ys.length := by
  rw [shift]
  split
  · rw [shift_length, swapAt_length]
  · rfl
termination_by j
decreasing_by omega

def extend (ys : List UInt8) (k : Nat) : List UInt8 :=
  if k < ys.length then extend (shift ys k) (k + 1) else ys
termination_by ys.length - k
decreasing_by rw [shift_length]; omega

theorem extend_correct {xs ys : List UInt8} {k : Nat} (perm : ys.Perm xs)
    (ordered : Run ys k false) : extend ys k = sorted xs := by
  rw [extend]
  split
  · rename_i more
    obtain ⟨step, run⟩ := shift_correct ordered.insert more
    exact extend_correct (step.trans perm) run
  · exact run_sorted perm (fun i j lt hj => ordered i j lt (by omega))
termination_by ys.length - k
decreasing_by rw [step.length_eq]; omega

def sort (xs : List UInt8) : List UInt8 := extend xs 1

theorem sort_correct (xs : List UInt8) : sort xs = sorted xs :=
  extend_correct (.refl _) (fun _ _ _ _ => by omega)

end SomeLang.Examples.Contracts.Algorithm.Sort.Insertion
