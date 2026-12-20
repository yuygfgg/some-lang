import SomeLang.Bytes
import SomeLang.Machine.Intrinsic

/-! Open `SomeLang.ByteArrays` to reduce pushes into symbolic byte arrays. -/

namespace SomeLang

/-- A growable array with its current storage capacity. -/
def Value.byteArray (xs : List UInt8) (capacity : Nat) : Value :=
  .array (.int .u8) capacity (.bytes xs)

theorem Value.byteArray_layout (xs : List UInt8) (c : Nat)
    (layouts : List Layout) (internal : Bool) :
    (Value.array (.int .u8) c (Fields.bytes xs)).matchesLayout layouts internal =
      decide (xs.length ≤ c ∧ c < 2^64) := by
  cases internal <;>
    simp [Value.matchesLayout, Ty.isRef, Ty.isShared, Ty.isExclusive, Ty.isInternal,
      Fields.allowVacant (Fields.bytes_layout xs layouts)]

-- An array of bytes has no separately allocated payloads to relocate.
theorem Machine.memberPlan_bytes (xs : List UInt8)
    (a : Address) (loc : Nat → Option Address) (i : Nat) :
    Machine.memberPlan a loc i (Fields.bytes xs) = [] := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change Machine.memberPlan a loc i (.present (.int .u8 x.toNat) (.bytes xs)) = []
    rw [Machine.memberPlan]
    cases loc i <;> exact ih (i + 1)

/-- Append one byte from a checked source position. -/
def pushByte (xs data : List UInt8) (i : Nat) : List UInt8 :=
  xs ++ [data[i]?.getD 0]

@[simp] theorem pushByte_length (xs data : List UInt8) (i : Nat) :
    (pushByte xs data i).length = xs.length + 1 := by simp [pushByte]

theorem Fields.append_byte (xs data : List UInt8) (i : Nat) :
    (Fields.bytes xs).append (.int .u8 (byteAt data i)) = Fields.bytes (pushByte xs data i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Fields.present (.int .u8 x.toNat)) ih

namespace ByteArrays

attribute [scoped cbv_eval] Value.byteArray_layout Machine.memberPlan_bytes
  pushByte_length Fields.append_byte
attribute [scoped cbv_opaque] pushByte Machine.nextCapacity

end ByteArrays
end SomeLang
