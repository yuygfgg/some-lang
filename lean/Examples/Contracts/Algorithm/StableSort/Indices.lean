import SomeLang.Bytes.Mutate

/-! Represent a permutation buffer as a list of machine-sized indices. -/

namespace SomeLang

def Fields.indices (xs : List Nat) : Fields :=
  .ofList (xs.map fun (i : Nat) => .int .usize i)

def indexAt (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

def ValidIndices (xs : List Nat) : Prop := ∀ i ∈ xs, IntTy.usize.inRange i

def indexSlice (xs : List Nat) (start count : Nat) := (xs.drop start).take count

def indexOverwrite (xs : List Nat) (start : Nat) (ys : List Nat) :=
  xs.take start ++ ys ++ xs.drop (start + ys.length)

@[simp] theorem indexSlice_length (xs : List Nat) (start count : Nat) :
    (indexSlice xs start count).length = min count (xs.length - start) := by
  simp [indexSlice]

theorem ValidIndices.range {n : Nat} (size : IntTy.usize.inRange n) :
    ValidIndices (List.range n) := by
  simp only [ValidIndices, List.mem_range, IntTy.inRange_usize] at *
  omega

theorem ValidIndices.slice {xs : List Nat} (h : ValidIndices xs) (start count : Nat) :
    ValidIndices (indexSlice xs start count) := by
  intro i mem
  exact h _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))

@[simp] theorem Fields.indices_valid {xs : List Nat} (ok : ValidIndices xs) :
    (indices xs).valid := by
  apply ofList_valid
  intro v hv
  obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hv
  exact ok i mem

@[simp] theorem Fields.indices_length (xs : List Nat) : (indices xs).length = xs.length := by
  simp [Fields.indices, Fields.length_ofList]

@[simp] theorem Fields.indices_layout (xs : List Nat) (layouts : List Layout) :
    (indices xs).matchesLayout (List.replicate xs.length (.int .usize)) layouts false = true := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (Fields.present (.int .usize i) (indices xs)).matchesLayout _ layouts false = true
    simp [List.replicate_succ, Fields.matchesLayout, Value.ty, Value.matchesLayout, ih]

@[simp] theorem Value.indices_layout (xs : List Nat) (layouts : List Layout) (internal : Bool) :
    (Value.uniqueSlice (.int .usize) (Fields.indices xs)).matchesLayout layouts internal = true := by
  cases internal <;>
    simp [Value.matchesLayout, Ty.isRef, Ty.isShared, Ty.isExclusive, Ty.isInternal,
      Fields.allowVacant (Fields.indices_layout xs layouts)]

@[simp] theorem Value.indexBuffer_layout (xs : List Nat) (layouts : List Layout) (internal : Bool) :
    (Value.buffer (.int .usize) (Fields.indices xs)).matchesLayout layouts internal = true :=
  indices_layout xs layouts internal

theorem Fields.get?_indices (xs : List Nat) (i : Nat) :
    (indices xs).get? i =
      if i < xs.length then some (some (.int .usize (indexAt xs i))) else none := by
  by_cases h : i < xs.length
  · simp [indices, indexAt, h]
  · simp [indices, h]

private theorem Fields.store_index (xs : List Nat) (i v : Nat) :
    (indices xs).set i (some (.int .usize v)) = indices (xs.set i v) := by
  simp [Fields.indices, Fields.set_ofList, List.map_set]

-- The machine accepts Int values. The caller must establish that a
-- stored index is nonnegative before the list representation applies.
private def Fields.writeInt (xs : List Nat) (i : Nat) (v : Int) :=
  (indices xs).set i (some (.int .usize v))

theorem Fields.set_index (xs : List Nat) (i : Nat) (v : Int) :
    (indices xs).set i (some (.int .usize v)) =
      if 0 ≤ v then indices (xs.set i v.toNat) else writeInt xs i v := by
  split
  · rename_i ok
    rw [← store_index, Int.toNat_of_nonneg ok]
  · rfl

end SomeLang
