import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-! Decode a slice as an unsigned integer in either byte order. -/

namespace SomeLang.Examples.Contracts.Bytes

open SomeLang.Proof

-- ../../../../std/bytes/bytes.lang:36:1
-- fn read(data: &[u8], little: bool) -> Option<u64>
some_lang read from "input.lang" function "bytes::read"

-- ../../../../std/bytes/bytes.lang:47:8
-- fn read_le(data: &[u8]) -> Option<u64>
some_lang readLe from "input.lang" function "bytes::read_le"

-- ../../../../std/bytes/bytes.lang:48:8
-- fn read_be(data: &[u8]) -> Option<u64>
some_lang readBe from "input.lang" function "bytes::read_be"

/-- The byte at position i has weight 256 ^ i. -/
def valueLE : List UInt8 → Nat
  | [] => 0
  | b :: xs => 256 * valueLE xs + b.toNat

theorem valueLE_lt (xs : List UInt8) : valueLE xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [valueLE, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    omega

def decode (little : Bool) (xs : List UInt8) : Nat :=
  valueLE (if little then xs else xs.reverse)

theorem decode_lt (little : Bool) (xs : List UInt8) :
    decode little xs < 256 ^ xs.length := by
  cases little
  · simpa [decode] using valueLE_lt xs.reverse
  · exact valueLE_lt xs

/-- The reader accepts exactly the slice lengths from one through eight bytes. -/
def readSpec (little : Bool) (xs : List UInt8) : Option Nat :=
  if 0 < xs.length ∧ xs.length ≤ 8 then some (decode little xs) else none

def readResult (little : Bool) (xs : List UInt8) : Value :=
  match readSpec little xs with
  | some n => .aggregate read.resultLayout (some read.tags.Option.Some)
      (.present (.int .u64 n) .nil)
  | none => .aggregate read.resultLayout (some read.tags.Option.None) .nil

-- The loop visits the most significant byte first for either endianness.
private def processed (little : Bool) (xs : List UInt8) (i : Nat) : Int :=
  valueLE (((if little then xs.reverse else xs).take i).reverse)

private def merge (x y : Int) : Int :=
  IntTy.u64.decode (BitVec.ofInt 64 x ||| BitVec.ofInt 64 y)

attribute [local cbv_opaque] readSpec processed merge

@[local cbv_eval] private theorem combine (x y : Int) :
    Numeric.binaryInt .bitOr .u64 x y = .ok (.int .u64 (merge x y)) := rfl

private theorem mergeDigit {x y : Int} (hx : 0 ≤ x ∧ x < 2 ^ 56)
    (hy : 0 ≤ y ∧ y < 256) :
    merge (x.shiftLeft 8) y = 256 * x + y := by
  change ((BitVec.ofInt 64 (x <<< 8) ||| BitVec.ofInt 64 y).toNat : Int) = _
  rw [BitVec.toNat_or, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.shiftLeft_eq]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  rw [show (x * 2 ^ 8 : Int).toNat = 2 ^ 8 * x.toNat by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

private theorem processed_lt (xs : List UInt8) (little : Bool) {i : Nat} (h : i < 8) :
    0 ≤ processed little xs i ∧ processed little xs i < 2 ^ 56 := by
  let ys := ((if little then xs.reverse else xs).take i).reverse
  have bound : 256 ^ ys.length ≤ 256 ^ 7 := by
    apply Nat.pow_le_pow_right (by decide)
    simp [ys]
    omega
  have := valueLE_lt ys
  change 0 ≤ (valueLE ys : Int) ∧ (valueLE ys : Int) < 2 ^ 56
  omega

private theorem appendDigit {xs : List UInt8} {i : Nat} (h : i < xs.length) :
    (valueLE (xs.take (i + 1)).reverse : Int) =
      256 * (valueLE (xs.take i).reverse : Int) + byteAt xs i := by
  rw [List.take_succ_eq_append_getElem h, List.reverse_append]
  simp [valueLE, byteAt, h]

private theorem shiftBound (xs : List UInt8) (little : Bool) {i : Nat} (h : i < 8) :
    0 ≤ (processed little xs i).shiftLeft 8 ∧
      (processed little xs i).shiftLeft 8 ≤ 18446744073709551615 := by
  have := processed_lt xs little h
  change 0 ≤ (processed little xs i) <<< 8 ∧ (processed little xs i) <<< 8 ≤ _
  rw [Int.shiftLeft_eq]
  omega

private theorem readStep {xs : List UInt8} {little : Bool} {i : Int}
    (start : 0 ≤ i) (more : i < xs.length) (limit : xs.length ≤ 8) :
    merge ((processed little xs i.toNat).shiftLeft 8)
      (byteAt xs (if little then (xs.length - 1 - i : Int).toNat else i.toNat)) =
      processed little xs (i + 1).toNat := by
  rw [mergeDigit (processed_lt xs little (by omega)) (by grind),
    show (i + 1).toNat = i.toNat + 1 by omega]
  cases little with
  | false => exact (appendDigit (by omega : i.toNat < xs.length)).symm
  | true =>
    have step := appendDigit (by simp; omega : i.toNat < xs.reverse.length)
    rw [show (xs.length - 1 - i : Int).toNat = xs.length - 1 - i.toNat by omega]
    simpa only [byteAt, processed, ite_true, List.getElem?_reverse (by omega : i.toNat < xs.length)]
      using step.symm

private theorem processed_full (xs : List UInt8) (little : Bool) :
    processed little xs xs.length = decode little xs := by
  cases little <;> simp [processed, decode,
    List.take_of_length_le (by simp : xs.reverse.length ≤ xs.length)]

private def reading (little : Bool) (xs : List UInt8) : Plan (Int × Int) :=
  Plan.range read read.loop0
    (fun i => [.bytes xs, .bool little, .int .usize xs.length, .int .u64 i.2])
    (fun i => (i.1, xs.length))
    (fun i => 0 < xs.length ∧ xs.length ≤ 8 ∧ 0 ≤ i.1 ∧ i.1 ≤ xs.length ∧
      i.2 = processed little xs i.1.toNat)

/-- The helper returns the exact value, including when all 64 bits are set. -/
theorem read_correct (xs : List UInt8) (little : Bool) (size : IntTy.usize.inRange xs.length) :
    Returns read [.bytes xs, .bool little] (readResult little xs) := by
  mir_vcg (reading little xs) with cursor
  all_goals try (rcases cursor with ⟨i, acc⟩; simp only at *)
  · rfl
  · have tooLarge : ¬xs.length ≤ 8 := by omega
    simp [readSpec, tooLarge, read.resultLayout, read.tags.Option.None]
  · exact ⟨List.length_pos_iff.mpr (by assumption), by omega, rfl⟩
  -- Update the accumulator and prove the shift bound in each direction.
  · exact ⟨Int.add_one_le_iff.mpr (by grind),
      readStep (xs := xs) (i := i) (little := true) (by grind) (by grind) (by omega)⟩
  · have := shiftBound xs true (by omega : i.toNat < 8)
    omega
  · exact ⟨Int.add_one_le_iff.mpr (by grind),
      readStep (xs := xs) (i := i) (little := false) (by grind) (by grind) (by omega)⟩
  · have := shiftBound xs false (by omega : i.toNat < 8)
    omega
  · have len : 0 < xs.length ∧ xs.length ≤ 8 := by omega
    rw [show i.toNat = xs.length by omega, processed_full]
    simp [readSpec, len, read.resultLayout, read.tags.Option.Some]

theorem readLe_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns readLe [.bytes xs] (readResult true xs) := by
  mir_vcg using [read_correct]

theorem readBe_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns readBe [.bytes xs] (readResult false xs) := by
  mir_vcg using [read_correct]

end SomeLang.Examples.Contracts.Bytes
