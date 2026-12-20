import SomeLang.Aggregate.Lemmas
import SomeLang.Machine.State

/-! Byte strings as complete, immutable slice arguments. -/

namespace SomeLang

/-- Return zero outside the list. The interpreter checks bounds before reading. -/
def byteAt (xs : List UInt8) (i : Nat) : Int := (xs[i]?.getD 0).toNat

attribute [scoped cbv_opaque] Fields.bytes byteAt

@[simp high] theorem byteAt_inRange (xs : List UInt8) (i : Nat) :
    IntTy.u8.inRange (byteAt xs i) := by
  unfold byteAt
  rw [IntTy.inRange_u8]
  have := UInt8.toNat_lt (xs[i]?.getD 0)
  omega

@[simp] theorem Fields.bytes_valid (xs : List UInt8) : (Fields.bytes xs).valid := by
  apply Fields.ofList_valid
  intro v hv
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hv
  simp [Value.valid]
  have := UInt8.toNat_lt byte
  omega

@[simp] theorem Fields.bytes_length (xs : List UInt8) :
    (Fields.bytes xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg Nat.succ ih

theorem Fields.get?_bytes (xs : List UInt8) (i : Nat) :
    (Fields.bytes xs).get? i =
      if i < xs.length then some (some (.int .u8 (byteAt xs i))) else none := by
  by_cases h : i < xs.length
  · simp [Fields.bytes, byteAt, h]
  · simp [Fields.bytes, h]

@[simp] theorem Fields.bytes_layout (xs : List UInt8) (layouts : List Layout) :
    (Fields.bytes xs).matchesLayout (List.replicate xs.length (.int .u8)) layouts false = true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (Fields.present (.int .u8 b.toNat) (Fields.bytes xs)).matchesLayout _ layouts false = true
    simp [List.replicate_succ, Fields.matchesLayout, Value.ty, Value.matchesLayout, ih]

@[simp] theorem Value.bytes_layout (xs : List UInt8) (layouts : List Layout) (internal : Bool) :
    (Value.frozenSlice (.int .u8) (Fields.bytes xs)).matchesLayout layouts internal = true := by
  cases internal <;>
    simp [Value.matchesLayout, Ty.isRef, Ty.isShared, Ty.isExclusive, Ty.isInternal,
      Fields.allowVacant (Fields.bytes_layout xs layouts)]

@[simp] theorem Value.bytes_valid (xs : List UInt8) : (Value.bytes xs).valid :=
  Fields.bytes_valid xs

@[simp] theorem Value.matchesLayout_bytes (xs : List UInt8) (layouts : List Layout)
    (internal : Bool) : (Value.bytes xs).matchesLayout layouts internal = true :=
  Value.bytes_layout xs layouts internal

@[simp] theorem Value.isLocalRef_bytes (xs : List UInt8) : (Value.bytes xs).isLocalRef = false :=
  rfl

/-- Select at most `count` bytes starting at the zero-based index `start`. -/
def byteSlice (xs : List UInt8) (start count : Nat) : List UInt8 :=
  (xs.drop start).take count

@[simp] theorem byteSlice_length (xs : List UInt8) (start count : Nat) :
    (byteSlice xs start count).length = min count (xs.length - start) := by
  simp [byteSlice]

private theorem Fields.take?_bytes (xs : List UInt8) (n : Nat) :
    (Fields.bytes xs).take? n =
      if n ≤ xs.length then some (Fields.bytes (xs.take n)) else none := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons b xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change ((Fields.bytes xs).take? n).map (Fields.present (.int .u8 b.toNat)) = _
      rw [ih]
      by_cases inside : n ≤ xs.length <;> simp [inside, Fields.bytes, Fields.ofList]

/-- A machine slice must fit entirely inside its source, even for an empty view. -/
theorem Fields.extract_bytes (xs : List UInt8) (start count : Nat) :
    (Fields.bytes xs).extract start count =
      if start + count ≤ xs.length then some (Fields.bytes (byteSlice xs start count)) else none := by
  induction xs generalizing start with
  | nil =>
    cases start with
    | zero => simpa [byteSlice, Fields.extract] using Fields.take?_bytes [] count
    | succ i => simp [Fields.bytes, Fields.ofList, Fields.extract]
  | cons b xs ih =>
    cases start with
    | zero => simpa [byteSlice, Fields.extract] using Fields.take?_bytes (b :: xs) count
    | succ i =>
      change (Fields.bytes xs).extract i count = _
      rw [ih]
      simp [byteSlice, Nat.succ_add]

attribute [scoped cbv_opaque] byteSlice
attribute [scoped cbv_eval] Fields.bytes_length Fields.get?_bytes Fields.extract_bytes Value.bytes_layout

end SomeLang
