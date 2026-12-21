import Examples.Contracts.Algorithm.Sort.Order

/-! At the start of each quicksort iteration the prefix is sorted and
its largest byte is a lower bound for every byte in the pending suffix. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

def Prefix (xs : List UInt8) (k : Nat) : Prop :=
  ∀ i j, i < k → i < j → j < xs.length → byteAt xs i ≤ byteAt xs j

variable {xs ys : List UInt8} {k a b : Nat}

theorem Prefix.empty (xs : List UInt8) : Prefix xs 0 := by
  intro i j hi
  omega

theorem Prefix.swap (h : Prefix xs k) (ha : k ≤ a) (hb : k ≤ b)
    (ia : a < xs.length) (ib : b < xs.length) : Prefix (swapAt xs a b) k := by
  intro i j hi lt hj
  rw [swapAt_length] at hj
  rw [byteAt_swap ia ib, byteAt_swap ia ib, ite_eq_right (by omega : b ≠ i), ite_eq_right (by omega : a ≠ i)]
  split
  · exact h _ _ hi (by omega) ia
  split
  · exact h _ _ hi (by omega) ib
  exact h _ _ hi lt hj

theorem Prefix.take (h : Prefix xs k) (n : Nat) : Prefix (byteSlice xs 0 n) k := by
  intro i j hi lt hj
  simp only [byteSlice, List.drop_zero, List.length_take] at hj
  simpa [byteSlice, byteAt, List.getElem?_take, show i < n by omega, show j < n by omega]
    using h i j hi lt (by omega)

/-- Permuting an entire range preserves both size and membership. -/
theorem byteOverwrite_perm {start len : Nat}
    (h : ys.Perm (byteSlice xs start len)) : (byteOverwrite xs start ys).Perm xs := by
  have part : byteSlice xs start len = (xs.drop start).take ys.length := by
    rw [h.length_eq, byteSlice, List.take_eq_take_iff, List.length_take]
    omega
  rw [part] at h
  have result := (h.append_right ((xs.drop start).drop ys.length)).append_left (xs.take start)
  rw [byteOverwrite, List.append_assoc, ← List.drop_drop]
  simpa only [List.take_append_drop] using result

private theorem original (perm : ys.Perm xs) (i : Nat) (inside : i < ys.length) :
    ∃ j, j < xs.length ∧ byteAt ys i = byteAt xs j := by
  have mem : ys[i] ∈ xs := perm.mem_iff.mp (List.getElem_mem inside)
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp mem
  exact ⟨j, hj, by simp [byteAt, inside, hj, hj']⟩

/-- Sorting the final suffix completes the entire slice. -/
theorem Prefix.finish (h : Prefix xs k) (inRange : k ≤ xs.length) :
    byteOverwrite xs k (sorted (byteSlice xs k (xs.length - k))) = sorted xs := by
  apply run_sorted (byteOverwrite_perm (sorted_perm _))
  have form : byteOverwrite xs k (sorted (byteSlice xs k (xs.length - k))) =
      xs.take k ++ sorted (xs.drop k) := by
    have full : byteSlice xs k (xs.length - k) = xs.drop k := by
      apply List.take_of_length_le; simp
    rw [full, byteOverwrite, sorted_length, List.length_drop, Nat.add_sub_of_le inRange]
    simp
  rw [form]
  apply Run.ascending
  rw [List.pairwise_append]
  refine ⟨List.pairwise_iff_getElem.mpr ?_, sorted_pairwise _, ?_⟩
  · intro i j hi hj lt
    simp only [List.length_take] at hi hj
    simpa [byteAt, List.getElem?_eq_getElem (show i < xs.length by omega),
      List.getElem?_eq_getElem (show j < xs.length by omega), UInt8.le_iff_toNat_le]
      using h i j (by omega) lt (by omega)
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((sorted_perm _).mem_iff.mp hy)
    simp only [List.length_take] at hi
    simp only [List.length_drop] at hj
    simpa [byteAt, List.getElem?_eq_getElem (show i < xs.length by omega),
      List.getElem?_eq_getElem (show k + j < xs.length by omega), UInt8.le_iff_toNat_le]
      using h i (k + j) (by omega) (by omega) (by omega)

/-- The pivot separates both groups. Sorting the left group extends the
ordered prefix past the pivot and leaves the right group unchanged. -/
theorem prefix_after_left (inside : k < xs.length)
    (left : ∀ i, i < k → byteAt xs i ≤ byteAt xs k)
    (right : ∀ i, k < i → i < xs.length → byteAt xs k ≤ byteAt xs i) :
    Prefix (byteOverwrite xs 0 (sorted (byteSlice xs 0 k))) (k + 1) := by
  let front := sorted (byteSlice xs 0 k)
  have size : front.length = k := by simp [front, byteSlice_length, Nat.min_eq_left (Nat.le_of_lt inside)]
  have before (i : Nat) (hi : i < k) : byteAt front i ≤ byteAt xs k := by
    obtain ⟨j, hj, eq⟩ := original (sorted_perm (byteSlice xs 0 k)) i (by change i < front.length; omega)
    simp only [byteSlice_length] at hj
    rw [eq]
    simpa [byteAt, byteSlice, List.getElem?_take, show j < k by omega] using left j (by omega)
  have old (i : Nat) (hi : k ≤ i) : byteAt (byteOverwrite xs 0 front) i = byteAt xs i := by
    simp [byteOverwrite, byteAt, List.getElem?_append_right (show front.length ≤ i by omega),
      size, Nat.add_sub_of_le hi]
  have new (i : Nat) (hi : i < k) : byteAt (byteOverwrite xs 0 front) i = byteAt front i := by
    simp [byteOverwrite, byteAt, List.getElem?_append_left (show i < front.length by omega)]
  intro i j hi lt hj
  rw [(byteOverwrite_perm (sorted_perm _)).length_eq] at hj
  by_cases earlier : j < k
  · rw [new i (by omega), new j earlier]
    exact Int.not_lt.mp (of_decide_eq_false ((Run.ascending (sorted_pairwise _)) i j lt
      (by change j < front.length; omega)))
  rw [old j (by omega)]
  have le : byteAt xs k ≤ byteAt xs j := by
    by_cases same : j = k
    · exact same ▸ Int.le_refl _
    exact right j (by omega) hj
  by_cases atPivot : i = k
  · rw [old i (by omega), atPivot]
    exact le
  rw [new i (by omega)]
  exact Int.le_trans (before i (by omega)) le

end SomeLang.Examples.Contracts.Algorithm.Sort
