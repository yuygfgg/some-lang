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

theorem byteAt_bounds (xs : List UInt8) (i : Nat) :
    0 ≤ byteAt xs i ∧ byteAt xs i ≤ 255 := byteAt_inRange xs i

grind_pattern byteAt_bounds => byteAt xs i

@[simp] theorem Fields.bytes_valid (xs : List UInt8) : (Fields.bytes xs).valid := by
  apply Fields.ofList_valid
  intro v hv
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hv
  simp [Value.valid]
  have := UInt8.toNat_lt byte
  omega

/-- A fully initialized byte slice can be quantified as a list of bytes.
Use validity for the numeric bounds and layout for the type of each cell. -/
theorem Fields.exists_bytes {fs : Fields} {layouts : List Layout} (valid : fs.valid)
    (shape : fs.matchesLayout (List.replicate fs.length (.int .u8)) layouts false = true) :
    ∃ xs, fs = Fields.bytes xs := by
  cases fs with
  | nil => exact ⟨[], rfl⟩
  | vacant => contradiction
  | present v rest =>
    simp only [Fields.length, List.replicate_succ, Fields.matchesLayout, Bool.and_eq_true,
      decide_eq_true_eq] at shape
    obtain ⟨xs, rfl⟩ := Fields.exists_bytes (fs := rest) valid.2 shape.2
    have ty := shape.1.1
    have layout := shape.1.2
    cases v <;> try contradiction
    case int t n =>
      cases show t = .u8 from Ty.int.inj ty
      have range := (IntTy.inRange_u8 n).mp valid.1
      refine ⟨UInt8.ofNatLT n.toNat (show n.toNat < 256 by omega) :: xs, ?_⟩
      change Fields.present (.int .u8 n) _ = Fields.present (.int .u8 n.toNat) (Fields.bytes xs)
      rw [Int.toNat_of_nonneg range.1]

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
