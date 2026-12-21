import Examples.Contracts.Algorithm.Sort.Move.Records
import Examples.Contracts.Algorithm.Reverse

/-!
The noncopyable swap checks a single element for equal indices. Otherwise
it splits the slice at the higher index and moves two disjoint records.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Move

-- The two ranges returned by split_at can coincide only for an empty slice.
theorem equalHalves (i n : Nat) :
    (Nat.beq 0 i && i.beq (n - i)) = (Nat.beq 0 i && Nat.beq 0 n) := by
  cases i <;> rfl

theorem equalHalves' (i n : Nat) :
    (i.beq 0 && (n - i).beq i) = (i.beq 0 && n.beq 0) := by
  cases i <;> rfl

theorem setRecord (xs ys : List UInt8) (i j : Nat) :
    (records xs).set i (some (record (byteAt ys j))) = records (copyByte xs i ys j) := by
  simp [records, Fields.set_ofList, byteAt, copyByte, List.map_set]

theorem swapped (xs : List UInt8) (i j : Nat) :
    copyByte (copyByte xs i xs j) j xs i = swapAt xs i j := rfl

theorem sameIndex (xs : List UInt8) {i : Nat} (hi : i < xs.length) :
    swapAt xs i i = xs := by
  simp [swapAt, hi, List.set_getElem_self]

theorem symmetric (xs : List UInt8) (i j : Nat) :
    swapAt xs i j = swapAt xs j i := by
  by_cases eq : i = j
  · rw [eq]
  · exact List.set_comm _ _ eq

end SomeLang.Examples.Contracts.Algorithm.Sort.Move
