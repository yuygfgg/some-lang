import SomeLang.Bytes
import SomeLang.Machine.Arguments

/-!
Write a byte through an exclusive slice and return the changed buffer
to its caller. Open `SomeLang.ByteUpdates` to reduce symbolic writes.
-/

namespace SomeLang

@[simp] theorem Value.uniqueBytes_layout (xs : List UInt8) (layouts : List Layout)
    (internal : Bool) :
    (Value.uniqueSlice (.int .u8) (Fields.bytes xs)).matchesLayout layouts internal = true :=
  Value.bytes_layout xs layouts internal

@[simp] theorem Value.bufferBytes_layout (xs : List UInt8) (layouts : List Layout)
    (internal : Bool) :
    (Value.buffer (.int .u8) (Fields.bytes xs)).matchesLayout layouts internal = true :=
  Value.bytes_layout xs layouts internal

-- Assignment first drops the old value, then reserves and fills the same slot.
theorem Fields.get?_set_self (fs : Fields) (i : Nat) (v : Option Value) :
    (fs.set i v).get? i = if i < fs.length then some v else none := by
  induction i generalizing fs with
  | zero => cases fs <;> cases v <;> simp [Fields.set, Fields.get?, Fields.length, Fields.cons]
  | succ i ih => cases fs <;> simp [Fields.set, Fields.get?, Fields.length, ih]

theorem Fields.set_set (fs : Fields) (i : Nat) (x y : Option Value) :
    (fs.set i x).set i y = fs.set i y := by
  induction i generalizing fs with
  | zero => cases fs <;> cases x <;> rfl
  | succ i ih => cases fs <;> simp [Fields.set, ih]

theorem Fields.length_set (fs : Fields) (i : Nat) (v : Option Value) :
    (fs.set i v).length = fs.length := by
  induction i generalizing fs with
  | zero => cases fs <;> cases v <;> rfl
  | succ i ih => cases fs <;> simp [Fields.set, Fields.length, ih]

/-- Copy one byte. As with `byteAt`, the machine checks bounds before the copy. -/
def copyByte (xs : List UInt8) (i : Nat) (ys : List UInt8) (j : Nat) : List UInt8 :=
  xs.set i (ys[j]?.getD 0)

@[simp] theorem copyByte_length (xs : List UInt8) (i : Nat) (ys : List UInt8) (j : Nat) :
    (copyByte xs i ys j).length = xs.length := by
  simp [copyByte]

theorem Fields.set_byte (xs : List UInt8) (i : Nat) (ys : List UInt8) (j : Nat) :
    (Fields.bytes xs).set i (some (.int .u8 (byteAt ys j))) =
      Fields.bytes (copyByte xs i ys j) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (Fields.present (.int .u8 x.toNat)) (ih xs)

theorem byteSlice_full (xs : List UInt8) : byteSlice xs 0 xs.length = xs := by
  simp [byteSlice]

/-- Replace a checked range of the original buffer. -/
def byteOverwrite (xs : List UInt8) (start : Nat) (ys : List UInt8) : List UInt8 :=
  xs.take start ++ ys ++ xs.drop (start + ys.length)

private theorem replaceHead (xs ys : List UInt8) :
    (Fields.bytes xs).replaceRange 0 (Fields.bytes ys) =
      if ys.length ≤ xs.length then some (Fields.bytes (ys ++ xs.drop ys.length)) else none := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [Fields.bytes, Fields.ofList, Fields.replaceRange]
  | cons y ys ih =>
    cases xs with
    | nil => simp [Fields.bytes, Fields.ofList, Fields.replaceRange]
    | cons x xs =>
      change ((Fields.bytes xs).replaceRange 0 (Fields.bytes ys)).map
        (Fields.present (.int .u8 y.toNat)) = _
      rw [ih]
      by_cases h : ys.length ≤ xs.length <;> simp [h, Fields.bytes, Fields.ofList]

theorem Fields.replaceRange_bytes_at (xs ys : List UInt8) (start : Nat) :
    (Fields.bytes xs).replaceRange start (Fields.bytes ys) =
      if start + ys.length ≤ xs.length then some (Fields.bytes (byteOverwrite xs start ys))
      else none := by
  induction start generalizing xs with
  | zero => simpa [byteOverwrite] using replaceHead xs ys
  | succ i ih =>
    cases xs with
    | nil => simp [Fields.bytes, Fields.ofList, Fields.replaceRange, Nat.succ_add]
    | cons x xs =>
      change ((Fields.bytes xs).replaceRange i (Fields.bytes ys)).map
        (Fields.present (.int .u8 x.toNat)) = _
      rw [ih]
      by_cases h : i + ys.length ≤ xs.length <;>
        simp [h, byteOverwrite, Nat.succ_add, Fields.bytes, Fields.ofList]

theorem Fields.replaceRange_bytes {xs ys : List UInt8} (h : xs.length = ys.length) :
    (Fields.bytes xs).replaceRange 0 (Fields.bytes ys) = some (Fields.bytes ys) := by
  simp [replaceHead, ← h]

/-- A callee that borrows an entire slice must return the same number of bytes. -/
theorem Machine.restoreSlice_bytes (xs ys : List UInt8) (layouts : List Layout) :
    Machine.restoreSlice layouts 0 xs.length (.buffer (.int .u8) (.bytes ys))
      (.buffer (.int .u8)) (.present (.buffer (.int .u8) (.bytes xs))) =
      if ys.length == xs.length then .ok ((), .present (.buffer (.int .u8) (.bytes ys)))
      else .error .unrestored := by
  by_cases h : xs.length = ys.length
  · simp [Machine.restoreSlice, Machine.components, Fields.replaceRange_bytes h, h]
    rfl
  · simp [Machine.restoreSlice, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rfl

namespace ByteUpdates

-- Consecutive calls can preserve the buffer length while changing its
-- contents. The descriptor may still use the original length expression.
@[scoped simp] theorem slice_of_length (xs : List UInt8) (n : Nat) (size : n = xs.length) :
    byteSlice xs 0 n = xs := by
  subst n
  exact byteSlice_full xs

@[scoped simp] theorem overwrite_of_length (xs ys : List UInt8) (size : ys.length = xs.length) :
    byteOverwrite xs 0 ys = ys := by
  simp [byteOverwrite, size]

attribute [scoped cbv_opaque] Fields.set copyByte byteOverwrite
attribute [scoped cbv_eval] Value.uniqueBytes_layout Value.bufferBytes_layout
  Fields.get?_set_self Fields.set_set Fields.length_set copyByte_length Fields.set_byte
  byteSlice_full Fields.replaceRange_bytes_at Machine.restoreSlice_bytes Nat.beq_refl

end ByteUpdates
end SomeLang
