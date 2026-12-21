import SomeLang.Bytes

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

/-- Append one byte from a checked source position. -/
def pushByte (xs data : List UInt8) (i : Nat) : List UInt8 :=
  xs ++ [data[i]?.getD 0]

@[simp] theorem pushByte_length (xs data : List UInt8) (i : Nat) :
    (pushByte xs data i).length = xs.length + 1 := by simp [pushByte]

theorem Fields.append_byte (xs data : List UInt8) (i : Nat) :
    (Fields.bytes xs).append (.int .u8 (byteAt data i)) = Fields.bytes (pushByte xs data i) := by
  simp [Fields.bytes, Fields.append_ofList, byteAt, pushByte]

namespace ByteArrays

attribute [scoped cbv_eval] Value.byteArray_layout
  pushByte_length Fields.append_byte
attribute [scoped cbv_opaque] pushByte

end ByteArrays
end SomeLang
