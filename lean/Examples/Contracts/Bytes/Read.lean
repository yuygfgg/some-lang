import SomeLang.Compiler
import SomeLang.Proof.Result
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

def numberResult (value : Option Nat) : Value :=
  match value with
  | some n => .aggregate read.resultLayout (some read.tags.Option.Some)
      (.present (.int .u64 n) .nil)
  | none => .aggregate read.resultLayout (some read.tags.Option.None) .nil

-- The loop visits the most significant byte first for either endianness.
def processed (little : Bool) (xs : List UInt8) (i : Nat) : Int :=
  valueLE (((if little then xs.reverse else xs).take i).reverse)

def merge (x y : Int) : Int :=
  IntTy.u64.decode (BitVec.ofInt 64 x ||| BitVec.ofInt 64 y)

theorem combine (x y : Int) :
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

theorem shiftBound (xs : List UInt8) (little : Bool) {i : Nat} (h : i < 8) :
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

/-- Accumulate bytes in order of decreasing significance. -/
def accumulate (little : Bool) (xs : List UInt8) (i : Nat) (value : Int) : Int :=
  if i < xs.length then
    let j := if little then xs.length - 1 - i else i
    accumulate little xs (i + 1) (merge (value.shiftLeft 8) (byteAt xs j))
  else value
termination_by xs.length - i

theorem accumulate_correct (little : Bool) (xs : List UInt8) (i : Nat)
    (inside : i ≤ xs.length) (width : xs.length ≤ 8) :
    accumulate little xs i (processed little xs i) = decode little xs := by
  rw [accumulate]
  split
  · rename_i more
    have step := readStep (xs := xs) (little := little) (i := i) (by omega) (by omega) width
    rw [Int.toNat_natCast, show ((i : Int) + 1).toNat = i + 1 by omega,
      show ((xs.length : Int) - 1 - i).toNat = xs.length - 1 - i by omega] at step
    dsimp only
    rw [step]
    exact accumulate_correct little xs (i + 1) (by omega) width
  · rw [show i = xs.length by omega, processed_full]
termination_by xs.length - i
decreasing_by omega

def readNumber (little : Bool) (xs : List UInt8) : Option Nat :=
  if xs.length = 0 ∨ 8 < xs.length then none else some (accumulate little xs 0 0).toNat

theorem readNumber_correct (little : Bool) (xs : List UInt8) :
    readNumber little xs = readSpec little xs := by
  unfold readNumber readSpec
  split
  · rw [ite_eq_right (by omega)]
  · have endValue := accumulate_correct little xs 0 (by omega) (by omega)
    have zero : processed little xs 0 = 0 := by simp [processed, valueLE]
    rw [zero] at endValue
    rw [ite_eq_left (by omega), endValue, Int.toNat_natCast]

def readResult (little : Bool) (xs : List UInt8) : Value := numberResult (readSpec little xs)

def checkedRead (little : Bool) (xs : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute (if little then readLe else readBe) [.bytes xs] fuel).observe =
    .stopped (.returned (numberResult (readNumber little xs))))

theorem read_correct (little : Bool) (xs : List UInt8) (fuel : Nat)
    (ok : checkedRead little xs fuel = true) :
    Returns (if little then readLe else readBe) [.bytes xs] (readResult little xs) := by
  unfold checkedRead at ok
  rw [readNumber_correct] at ok
  exact ⟨fuel, of_decide_eq_true ok⟩

end SomeLang.Examples.Contracts.Bytes
