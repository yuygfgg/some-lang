import SomeLang.Std.Algorithm.Stability
import Examples.Contracts.Algorithm.Sort.Base

/-! Compare the output with Lean's merge sort. Only the byte order and
the multiset of input bytes determine the result. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

def sorted (xs : List UInt8) : List UInt8 :=
  xs.mergeSort (fun a b => decide (a ≤ b))

@[simp] theorem sorted_length (xs : List UInt8) :
    (sorted xs).length = xs.length := by simp [sorted]

theorem sorted_correct (xs : List UInt8) :
    (sorted xs).Perm xs ∧ (sorted xs).Pairwise (· ≤ ·) := by
  obtain ⟨ordered, keep⟩ := SomeLang.Std.Algorithm.reference_correct UInt8.toNat xs
  simpa [sorted, UInt8.le_iff_toNat_le, SomeLang.Std.Algorithm.OrderedBy] using
    And.intro keep.perm ordered

theorem sorted_perm (xs : List UInt8) : (sorted xs).Perm xs := (sorted_correct xs).1

theorem sorted_pairwise (xs : List UInt8) : (sorted xs).Pairwise (· ≤ ·) :=
  (sorted_correct xs).2

/-- A descending run is strict. An ascending run can contain duplicates. -/
def Run (xs : List UInt8) (n : Nat) (desc : Bool) : Prop :=
  ∀ i j, i < j → j < n → decide (byteAt xs j < byteAt xs i) = desc

theorem Run.ascending {xs : List UInt8} (ordered : xs.Pairwise (· ≤ ·)) :
    Run xs xs.length false := by
  intro i j lt hj
  have hi := Nat.lt_trans lt hj
  simpa [byteAt, hi, hj, UInt8.le_iff_toNat_le] using ordered.rel_getElem_of_lt hi hj lt

theorem run_sorted {xs ys : List UInt8} (perm : ys.Perm xs)
    (ordered : Run ys ys.length false) : ys = sorted xs := by
  have pairwise : ys.Pairwise (· ≤ ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa [byteAt, hi, hj, UInt8.le_iff_toNat_le] using ordered i j lt hj
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => UInt8.le_antisymm)
    pairwise (sorted_pairwise xs) (perm.trans (sorted_perm xs).symm)

theorem sorted_tiny {xs : List UInt8} (small : xs.length ≤ 1) : xs = sorted xs := by
  exact run_sorted (.refl xs) (fun i j lt hi => by omega)

theorem initial_run (xs : List UInt8) :
    Run xs 2 (decide (byteAt xs 1 < byteAt xs 0)) := by
  intro i j lt hi
  rw [show i = 0 by omega, show j = 1 by omega]

theorem Run.advance {xs : List UInt8} {k : Nat} {desc : Bool}
    (run : Run xs k desc) (pos : 0 < k)
    (last : decide (byteAt xs k < byteAt xs (k - 1)) = desc) :
    Run xs (k + 1) desc := by
  intro i j lt hj
  by_cases old : j < k
  · exact run i j lt old
  have eq : j = k := by omega
  subst j
  by_cases prev : i = k - 1
  · rw [prev, last]
  have earlier := run i (k - 1) (by omega) (by omega)
  cases desc <;> simp at * <;> omega

theorem Run.reverse {xs : List UInt8} (run : Run xs xs.length true) :
    Run xs.reverse xs.reverse.length false := by
  intro i j lt hj
  rw [List.length_reverse] at hj
  have earlier := run (xs.length - 1 - j) (xs.length - 1 - i) (by omega) (by omega)
  unfold byteAt
  rw [List.getElem?_reverse hj, List.getElem?_reverse (by omega : i < xs.length)]
  simp only [decide_eq_false_iff_not]
  exact Int.not_lt.mpr (Int.le_of_lt (of_decide_eq_true earlier))

/-- In an insertion step, all pairs except those ending at the moving
index already have the correct order. -/
def Inserting (xs : List UInt8) (k j : Nat) : Prop :=
  ∀ i r, i < r → r ≤ k → r ≠ j → byteAt xs i ≤ byteAt xs r

theorem Run.insert {xs : List UInt8} {k : Nat} (run : Run xs k false) :
    Inserting xs k k := by
  intro i r lt le ne
  simpa using run i r lt (by omega)

theorem Inserting.done {xs : List UInt8} {k j : Nat} (inv : Inserting xs k j)
    (stop : 0 < j → byteAt xs (j - 1) ≤ byteAt xs j) :
    Run xs (k + 1) false := by
  intro i r lt bound
  simp only [decide_eq_false_iff_not, Int.not_lt]
  by_cases final : r = j
  · subst r
    have key := stop (by omega)
    by_cases prev : i = j - 1
    · rw [prev]
      exact key
    exact Int.le_trans (inv i (j - 1) (by omega) (by omega) (by omega)) key
  exact inv i r lt (by omega) final

theorem byteAt_swap {xs : List UInt8} {a b : Nat} (ha : a < xs.length) (hb : b < xs.length)
    (i : Nat) :
    byteAt (swapAt xs a b) i = byteAt xs (if b = i then a else if a = i then b else i) := by
  unfold byteAt
  rw [get_swap xs a b i ha hb]
  split <;> first | rfl | split <;> rfl

theorem Inserting.step {xs : List UInt8} {k j : Nat} (inv : Inserting xs k j)
    (pos : 0 < j) (inside : j < xs.length)
    (less : byteAt xs j < byteAt xs (j - 1)) :
    Inserting (swapAt xs (j - 1) j) k (j - 1) := by
  intro i r lt bound ne
  have prev : j - 1 < xs.length := by omega
  rw [byteAt_swap prev inside, byteAt_swap prev inside]
  by_cases moved : j = r
  · subst r
    by_cases adjacent : j - 1 = i
    · simp [adjacent, Nat.ne_of_gt lt]
      exact Int.le_of_lt (by simpa [adjacent] using less)
    simp only [ite_eq_right (Nat.ne_of_gt lt), ite_eq_right adjacent]
    exact inv i (j - 1) (by omega) (by omega) (by omega)
  simp only [ite_eq_right moved, ite_eq_right (Ne.symm ne)]
  apply inv _ r _ bound (Ne.symm moved)
  split <;> try omega
  split <;> omega

end SomeLang.Examples.Contracts.Algorithm.Sort
