import Examples.Contracts.Algorithm.StableSort.Indices

/-! Slicing, writeback and array growth for the Powersort work buffer. -/

namespace SomeLang

/-- A machine slice must fit entirely inside its source, even for an empty view. -/
theorem Fields.extract_indices (xs : List Nat) (start count : Nat) :
    (Fields.indices xs).extract start count =
      if start + count ≤ xs.length then some (Fields.indices (indexSlice xs start count)) else none := by
  simp [Fields.indices, Fields.extract_ofList, indexSlice]

theorem indexSlice_full (xs : List Nat) : indexSlice xs 0 xs.length = xs := by
  simp [indexSlice]

theorem Fields.replaceRange_indices_at (xs ys : List Nat) (start : Nat) :
    (Fields.indices xs).replaceRange start (Fields.indices ys) =
      if start + ys.length ≤ xs.length then some (Fields.indices (indexOverwrite xs start ys))
      else none := by
  simp [Fields.indices, Fields.replaceRange_ofList, indexOverwrite]

theorem Value.indexArray_layout (xs : List Nat) (c : Nat)
    (layouts : List Layout) (internal : Bool) :
    (Value.array (.int .usize) c (Fields.indices xs)).matchesLayout layouts internal =
      decide (xs.length ≤ c ∧ c < 2^64) := by
  cases internal <;>
    simp [Value.matchesLayout, Ty.isRef, Ty.isShared, Ty.isExclusive, Ty.isInternal,
      Fields.allowVacant (Fields.indices_layout xs layouts)]

private theorem Fields.push_nat (xs : List Nat) (v : Nat) :
    (indices xs).append (.int .usize v) = indices (xs ++ [v]) := by
  simp [Fields.indices, Fields.append_ofList]

private def Fields.appendInt (xs : List Nat) (v : Int) :=
  (indices xs).append (.int .usize v)

theorem Fields.append_index (xs : List Nat) (v : Int) :
    (indices xs).append (.int .usize v) =
      if 0 ≤ v then indices (xs ++ [v.toNat]) else appendInt xs v := by
  split
  · rename_i ok
    rw [← push_nat, Int.toNat_of_nonneg ok]
  · rfl

theorem indexSlice_of_length (xs : List Nat) (n : Nat) (size : n = xs.length) :
    indexSlice xs 0 n = xs := by
  subst n
  exact indexSlice_full xs

theorem indexOverwrite_of_length (xs ys : List Nat) (size : ys.length = xs.length) :
    indexOverwrite xs 0 ys = ys := by
  simp [indexOverwrite, size]

end SomeLang
