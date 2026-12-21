import Examples.Contracts.Algorithm.Sort.Heap.Invariant

/-! The list model first builds a max-heap. It then extracts the largest
remaining entry and repairs the shortened heap after each extraction. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Heap

def child (ys : List UInt8) (stop root : Nat) : Nat :=
  let left := 2 * root + 1
  if left + 1 < stop ∧ byteAt ys left < byteAt ys (left + 1) then left + 1 else left

theorem child_largest (ys : List UInt8) {stop root : Nat} (inside : root < stop / 2) :
    Largest ys stop root (child ys stop root) := by
  unfold child
  dsimp only
  split
  · exact Largest.right rfl (by omega) rfl (by omega)
  · exact Largest.left (right := 2 * root + 1 + 1) rfl (by omega) rfl (by intro; omega)

def sift (ys : List UInt8) (stop root : Nat) : List UInt8 :=
  if root < stop / 2 ∧ byteAt ys root < byteAt ys (child ys stop root) then
    sift (swapAt ys root (child ys stop root)) stop (child ys stop root)
  else ys
termination_by stop - root
decreasing_by
  obtain ⟨_, _, _⟩ := (child_largest ys (by omega : root < stop / 2)).child
  omega

theorem sift_correct {ys : List UInt8} {stop start root : Nat} (bound : stop ≤ ys.length)
    (repair : Repair ys stop start root) :
    (sift ys stop root).Perm ys ∧ Built (sift ys stop root) stop start := by
  rw [sift]
  split
  · rename_i move
    have big := child_largest ys move.1
    obtain ⟨lo, _, hi⟩ := big.child
    obtain ⟨perm, fixed⟩ := sift_correct (by simpa) (repair.step bound big move.2)
    exact ⟨perm.trans (swapAt_perm (by omega) (by omega)), fixed⟩
  · refine ⟨.refl _, ?_⟩
    by_cases more : root < stop / 2
    · exact repair.settled (child_largest ys more) (by omega)
    · exact repair.leaf (by omega)
termination_by stop - root
decreasing_by omega

def buildAndExtract (ys : List UInt8) (stop start : Nat) : List UInt8 :=
  if stop ≤ 1 then ys
  else if 0 < start then
    buildAndExtract (sift ys stop (start - 1)) stop (start - 1)
  else
    buildAndExtract (sift (swapAt ys 0 (stop - 1)) (stop - 1) 0) (stop - 1) 0
termination_by stop + start
decreasing_by all_goals omega

theorem buildAndExtract_correct {xs ys : List UInt8} {stop start : Nat}
    (perm : ys.Perm xs) (valid : Built ys stop start) (inside : stop ≤ ys.length) :
    buildAndExtract ys stop start = sorted xs := by
  rw [buildAndExtract]
  split
  · exact valid.done perm (by omega)
  split
  · obtain ⟨step, next⟩ := sift_correct inside
      (valid.extend (show start - 1 + 1 = start by omega))
    exact buildAndExtract_correct (step.trans perm) next (by rwa [step.length_eq])
  · have zero : start = 0 := by omega
    subst start
    have swapped := swapAt_perm (xs := ys) (i := 0) (j := stop - 1) (by omega) (by omega)
    have repair := valid.extract inside (show stop - 1 + 1 = stop by omega) (by omega)
    obtain ⟨step, next⟩ := sift_correct (by rw [swapped.length_eq]; omega) repair
    exact buildAndExtract_correct ((step.trans swapped).trans perm) next
      (by rw [step.length_eq, swapped.length_eq]; omega)
termination_by stop + start
decreasing_by all_goals omega

def sort (xs : List UInt8) : List UInt8 := buildAndExtract xs xs.length (xs.length / 2)

theorem sort_correct (xs : List UInt8) : sort xs = sorted xs :=
  buildAndExtract_correct (.refl _) (initial xs) (Nat.le_refl _)

end SomeLang.Examples.Contracts.Algorithm.Sort.Heap
