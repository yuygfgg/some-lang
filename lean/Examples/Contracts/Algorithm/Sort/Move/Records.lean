import Examples.Contracts.Algorithm.Sort.Move.Image
import SomeLang.Bytes.Mutate

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Move

@[simp] theorem records_length (xs : List UInt8) :
    (records xs).length = xs.length := by
  simp [records, Fields.length_ofList]

@[simp] theorem records_valid (xs : List UInt8) : (records xs).valid := by
  apply Fields.ofList_valid
  intro v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  simp [record, Value.valid, Fields.valid]
  have := UInt8.toNat_lt b
  omega

theorem records_get (xs : List UInt8) (i : Nat) :
    (records xs).get? i =
      if i < xs.length then some (some (record (byteAt xs i))) else none := by
  by_cases h : i < xs.length
  · simp [records, byteAt, h]
  · simp [records, h]

private theorem recordLayout (x : Int) (layouts : List Layout) (internal : Bool) :
    (record x).matchesLayout layouts internal = (record 0).matchesLayout layouts internal := by
  simp only [record, Value.matchesLayout, Fields.length]
  split
  · rename_i tys _
    cases tys <;> rfl
  · rfl

private theorem records_match (xs : List UInt8) (ty : Ty)
    (layouts : List Layout) (internal : Bool) :
    (records xs).matchesLayout (List.replicate xs.length ty) layouts internal =
      ((decide (recordTy = ty) && (record 0).matchesLayout layouts internal) || xs.isEmpty) := by
  induction xs with
  | nil => simp [records, Fields.ofList, Fields.matchesLayout]
  | cons b xs ih =>
    change (Fields.present (record b.toNat) (records xs)).matchesLayout _ _ _ = _
    rw [List.length_cons, List.replicate_succ, Fields.matchesLayout, ih, recordLayout]
    change (decide (recordTy = ty) && _ && _) = _
    simp
    exact fun same valid => .inl ⟨same, valid⟩

theorem records_layout (xs : List UInt8) (n : Nat) (ty : Ty)
    (layouts : List Layout) (internal : Bool) :
    (records xs).matchesLayout (List.replicate n ty) layouts internal =
      (n == xs.length &&
        ((decide (recordTy = ty) && (record 0).matchesLayout layouts internal) || xs.isEmpty)) := by
  by_cases size : n = xs.length
  · simp only [size, beq_self_eq_true, Bool.true_and, records_match]
  · rw [beq_eq_false_iff_ne.mpr size, Bool.false_and]
    apply Bool.eq_false_iff.mpr
    intro ok
    exact size (by simpa using (Fields.length_of_match ok).symm)

theorem extract_records (xs : List UInt8) :
    (records xs).extract 0 xs.length = some (records xs) := by
  simp [records, Fields.extract_ofList]
  exact congrArg Fields.ofList (List.take_of_length_le (by simp))

end SomeLang.Examples.Contracts.Algorithm.Sort.Move
