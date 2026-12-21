import Examples.Contracts.Algorithm.Sort.Permutation

/-! In a partition, left separates the accepted and rejected cells.
The unexamined cells lie between the scan cursor and the parked pivot. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Partition

/-- In equal-key mode the preceding lower bound also bounds the pivot above. -/
structure Prior (xs : List UInt8) (lo : Nat) (p : Int) (equal : Bool) : Prop where
  ordered : Prefix xs lo
  same : equal → 0 < lo ∧ p ≤ byteAt xs (lo - 1)

structure Scanned (xs : List UInt8) (lo : Nat) (p : Int) (equal : Bool)
    (ys : List UInt8) (left i : Nat) : Prop where
  perm : ys.Perm xs
  prior : Prior ys lo p equal
  pivot : byteAt ys (xs.length - 1) = p
  low : ∀ j, lo ≤ j → j < left → byteAt ys j ≤ p
  high : ∀ j, left ≤ j → j < i → p ≤ byteAt ys j

/-- Both partitions respect the selected pivot. In equal-key mode the
entire first partition is complete and needs no recursive call. -/
structure Divided (xs : List UInt8) (lo : Nat) (equal : Bool) (ys : List UInt8) (cut : Nat) : Prop where
  perm : ys.Perm xs
  ready : Prefix ys lo
  low : ∀ j, j < cut → byteAt ys j ≤ byteAt ys cut
  high : ∀ j, cut < j → j < ys.length → byteAt ys cut ≤ byteAt ys j
  skip : equal → Prefix ys (cut + 1)

/-- Both partition implementations return the same bounds and ordering guarantees. -/
def Result (xs : List UInt8) (lo : Nat) (equal : Bool) (out : List UInt8 × Nat) : Prop :=
  lo ≤ out.2 ∧ out.2 < xs.length ∧ out.1.length = xs.length ∧
    Divided xs lo equal out.1 out.2

def accepts (equal : Bool) (item pivot : Int) : Bool :=
  if equal then decide (item ≤ pivot) else decide (item < pivot)

theorem accepted {equal : Bool} {item pivot : Int}
    (yes : accepts equal item pivot = true) : item ≤ pivot := by
  cases equal <;> simp [accepts] at yes <;> omega

theorem rejected {equal : Bool} {item pivot : Int}
    (no : ¬accepts equal item pivot = true) : pivot ≤ item := by
  cases equal <;> simp [accepts] at no <;> omega

variable {xs ys : List UInt8} {lo left i : Nat} {p : Int} {equal : Bool}

theorem Prior.swap (h : Prior ys lo p equal) {a b : Nat}
    (ha : lo ≤ a) (hb : lo ≤ b) (ia : a < ys.length) (ib : b < ys.length) :
    Prior (swapAt ys a b) lo p equal := by
  refine ⟨h.ordered.swap ha hb ia ib, ?_⟩
  intro same
  obtain ⟨pos, le⟩ := h.same same
  rw [byteAt_swap ia ib, ite_eq_right (by omega : b ≠ lo - 1), ite_eq_right (by omega : a ≠ lo - 1)]
  exact ⟨pos, le⟩

theorem initial {pivot : Nat} (a : lo ≤ pivot) (b : pivot < xs.length)
    (prior : Prior xs lo (byteAt xs pivot) equal) :
    Scanned xs lo (byteAt xs pivot) equal (swapAt xs pivot (xs.length - 1)) lo lo := by
  have last : xs.length - 1 < xs.length := by omega
  refine ⟨swapAt_perm b last, prior.swap a (by omega) b last, ?_, ?_, ?_⟩
  · rw [byteAt_swap b last, ite_eq_left rfl]
  · intro _ _ _
    omega
  · intro _ _ _
    omega

theorem Scanned.accept (h : Scanned xs lo p equal ys left i)
    (a : lo ≤ left) (b : left ≤ i) (inside : i < xs.length - 1)
    (le : byteAt ys i ≤ byteAt ys (xs.length - 1)) :
    Scanned xs lo p equal (swapAt ys left i) (left + 1) (i + 1) := by
  have size := h.perm.length_eq
  have l : left < ys.length := by omega
  have r : i < ys.length := by omega
  refine ⟨(swapAt_perm l r).trans h.perm, h.prior.swap a (by omega) l r, ?_, ?_, ?_⟩
  · rw [byteAt_swap l r, ite_eq_right (by omega : i ≠ xs.length - 1),
      ite_eq_right (by omega : left ≠ xs.length - 1), h.pivot]
  · intro j lo' lt
    rw [byteAt_swap l r]
    have ok : byteAt ys i ≤ p := by rwa [← h.pivot]
    split
    · rwa [show left = i by omega]
    split
    · exact ok
    exact h.low j lo' (by omega)
  · intro j left' lt
    rw [byteAt_swap l r, ite_eq_right (by omega : left ≠ j)]
    apply h.high
    · split <;> omega
    · split <;> omega

private theorem swap_same (ys : List UInt8) (i : Nat) (inside : i < ys.length) :
    swapAt ys i i = ys := by
  apply List.ext_getElem?
  intro j
  rw [get_swap _ _ _ _ inside inside]
  split
  · next h => rw [h]
  · simp

theorem Scanned.reject (h : Scanned xs lo p equal ys left i)
    (inside : i < xs.length - 1) (le : byteAt ys (xs.length - 1) ≤ byteAt ys i) :
    Scanned xs lo p equal (swapAt ys i i) left (i + 1) := by
  rw [swap_same ys i (by rw [h.perm.length_eq]; omega)]
  refine ⟨h.perm, h.prior, h.pivot, h.low, ?_⟩
  intro j lo' lt
  by_cases last : i = j
  · rwa [← last, ← h.pivot]
  exact h.high _ lo' (by omega)

private theorem skip_equal (prior : Prior ys lo (byteAt ys left) true)
    (low : ∀ j, j < left → byteAt ys j ≤ byteAt ys left)
    (high : ∀ j, left < j → j < ys.length → byteAt ys left ≤ byteAt ys j) :
    Prefix ys (left + 1) := by
  intro i j hi lt hj
  by_cases early : i < lo
  · exact prior.ordered _ _ early lt hj
  have le : byteAt ys i ≤ byteAt ys left := by
    by_cases same : i = left
    · simp [same]
    exact low _ (by omega)
  apply Int.le_trans le
  by_cases late : left < j
  · exact high _ late hj
  obtain ⟨pos, bound⟩ := prior.same rfl
  exact Int.le_trans bound (prior.ordered _ _ (by omega) (by omega) hj)

theorem Scanned.finish (h : Scanned xs lo p equal ys left (xs.length - 1))
    (a : lo ≤ left) (inside : left < xs.length) :
    Divided xs lo equal (swapAt ys left (xs.length - 1)) left := by
  have size := h.perm.length_eq
  have l : left < ys.length := by omega
  have r : xs.length - 1 < ys.length := by omega
  let zs := swapAt ys left (xs.length - 1)
  have prior : Prior zs lo p equal := h.prior.swap a (by omega) l r
  have pivot : byteAt zs left = p := by
    unfold zs
    rw [byteAt_swap l r]
    split
    · next eq => exact eq ▸ h.pivot
    rw [ite_eq_left rfl]
    exact h.pivot
  have low : ∀ j, j < left → byteAt zs j ≤ byteAt zs left := by
    intro j lt
    by_cases early : j < lo
    · exact prior.ordered _ _ early lt (by simpa [zs] using l)
    rw [pivot]
    unfold zs
    rw [byteAt_swap l r, ite_eq_right (by omega : xs.length - 1 ≠ j),
      ite_eq_right (by omega : left ≠ j)]
    exact h.low j (by omega) lt
  have high : ∀ j, left < j → j < zs.length → byteAt zs left ≤ byteAt zs j := by
    intro j lt hj
    simp only [zs, swapAt_length] at hj
    rw [pivot]
    unfold zs
    rw [byteAt_swap l r]
    apply h.high
    · split <;> first | omega | split <;> omega
    · split <;> first | omega | split <;> omega
  refine ⟨(swapAt_perm l r).trans h.perm, prior.ordered, low, high, ?_⟩
  intro same
  rw [← pivot, same] at prior
  exact skip_equal prior low high

end SomeLang.Examples.Contracts.Algorithm.Sort.Partition
