import Examples.Contracts.Bytes.Read
import SomeLang.Bytes.Mutate

/-! Write fixed-width unsigned integers into mutable byte slices. -/

namespace SomeLang.Examples.Contracts.Bytes

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

-- ../../../../std/bytes/bytes.lang:50:1
-- fn write(dst: &mut [u8], @value: u64, little: bool) -> bool
some_lang write from "input.lang" function "bytes::write"

-- ../../../../std/bytes/bytes.lang:62:8
-- fn write_le(dst: &mut [u8], value: u64) -> bool
some_lang writeLe from "input.lang" function "bytes::write_le"

-- ../../../../std/bytes/bytes.lang:63:8
-- fn write_be(dst: &mut [u8], value: u64) -> bool
some_lang writeBe from "input.lang" function "bytes::write_be"

/-- Return n base-256 digits, starting with the least significant one. -/
def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: digits n (x / 256)

@[simp] theorem digits_length (n x : Nat) : (digits n x).length = n := by
  induction n generalizing x <;> simp [digits, *]

theorem valueLE_digits {n x : Nat} (fits : x < 256 ^ n) : valueLE (digits n x) = x := by
  induction n generalizing x with
  | zero => simp [digits, valueLE]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [digits, valueLE, UInt8.toNat_ofNat', ih (by omega)]
    omega

theorem digits_valueLE (xs : List UInt8) : digits xs.length (valueLE xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, digits, valueLE]
    have hb := b.toNat_lt
    rw [show UInt8.ofNat (256 * valueLE xs + b.toNat) = b by
          apply UInt8.toNat_inj.mp
          rw [UInt8.toNat_ofNat']
          omega,
        show (256 * valueLE xs + b.toNat) / 256 = valueLE xs by omega, ih]

def encode (little : Bool) (n x : Nat) : List UInt8 :=
  if little then digits n x else (digits n x).reverse

@[simp] theorem encode_length (little : Bool) (n x : Nat) :
    (encode little n x).length = n := by
  cases little <;> simp [encode]

theorem decode_encode (little : Bool) {n x : Nat} (fits : x < 256 ^ n) :
    decode little (encode little n x) = x := by
  cases little <;> simp [decode, encode, valueLE_digits fits]

theorem encode_decode (little : Bool) (xs : List UInt8) :
    encode little xs.length (decode little xs) = xs := by
  cases little with
  | true => exact digits_valueLE xs
  | false => simpa [encode, decode] using congrArg List.reverse (digits_valueLE xs.reverse)

/-- An n-byte write rejects zero length, widths above eight, and truncation. -/
abbrev Fits (n x : Nat) : Prop :=
  0 < n ∧ n ≤ 8 ∧ x < 256 ^ n

def writeOK (n x : Nat) : Bool := decide (Fits n x)

def writeBytes (little : Bool) (xs : List UInt8) (x : Nat) : List UInt8 :=
  if Fits xs.length x then encode little xs.length x else xs

@[simp, local cbv_eval] theorem writeBytes_length (little : Bool) (xs : List UInt8) (x : Nat) :
    (writeBytes little xs x).length = xs.length := by
  unfold writeBytes
  split <;> simp

private def low (x : Int) : Int := (UInt8.ofNat (IntTy.u64.toBits x)).toNat

private def putLow (xs : List UInt8) (i : Nat) (x : Int) : List UInt8 :=
  xs.set i (UInt8.ofNat (IntTy.u64.toBits x))

attribute [local cbv_opaque] writeOK writeBytes low putLow

@[local cbv_eval] private theorem mask (x : Int) :
    Numeric.binaryInt .bitAnd .u64 x 255 = .ok (.int .u64 (low x)) := by
  have h : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 255).toNat =
      (UInt8.ofNat (IntTy.u64.toBits x)).toNat := by
    rw [BitVec.toNat_and, UInt8.toNat_ofNat']
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  exact congrArg (fun n : Nat => Except.ok (Value.int .u64 n)) h

@[local cbv_eval] private theorem setLow (xs : List UInt8) (i : Nat) (x : Int) :
    (Fields.bytes xs).set i (some (.int .u8 (low x))) = Fields.bytes (putLow xs i x) :=
  Fields.set_byte xs i [UInt8.ofNat (IntTy.u64.toBits x)] 0

@[simp, local cbv_eval] private theorem putLow_length (xs : List UInt8) (i : Nat) (x : Int) :
    (putLow xs i x).length = xs.length := by
  simp [putLow]

-- The loop writes the least significant byte first. The destination index
-- depends on byte order. The remaining quotient does not.
private def Written (little : Bool) (x : Nat) (ys : List UInt8) (i : Nat) : Prop :=
  ∀ j, j < i →
    ys[if little then j else ys.length - 1 - j]? = some (UInt8.ofNat (x / 256 ^ j))

private def Remaining (x i : Nat) (r : Int) : Prop :=
  r = (x / 256 ^ i : Nat)

attribute [local cbv_opaque] Written Remaining

private theorem shiftFits {x : Int} (nonneg : 0 ≤ x) (n : Nat) :
    x.shiftRight ((n : Int) * 8).toNat = 0 ↔ x.toNat < 256 ^ n := by
  change x >>> ((n : Int) * 8).toNat = 0 ↔ _
  rw [show ((n : Int) * 8).toNat = n * 8 by omega, Int.shiftRight_eq_div_pow, Nat.pow_mul']
  have eq := Int.natCast_ediv x.toNat (256 ^ n)
  rw [Int.toNat_of_nonneg nonneg] at eq
  change x / ((256 ^ n : Nat) : Int) = 0 ↔ _
  rw [← eq, Int.natCast_eq_zero, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]

private theorem low_bound (x : Int) : 0 ≤ low x ∧ low x ≤ 255 := by
  have := (UInt8.ofNat (IntTy.u64.toBits x)).toNat_lt
  unfold low
  omega

private theorem Remaining.step {x i : Nat} {r : Int} (h : Remaining x i r) :
    Remaining x (i + 1) (r.shiftRight 8) := by
  change r >>> 8 = ((x / 256 ^ (i + 1) : Nat) : Int)
  rw [show r = ((x / 256 ^ i : Nat) : Int) from h,
    ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
  rfl

private theorem Remaining.inRange {x i : Nat} {r : Int} (h : Remaining x i r)
    (bound : x < 2 ^ 64) : 0 ≤ r ∧ r ≤ 18446744073709551615 := by
  have := Nat.div_le_self x (256 ^ i)
  unfold Remaining at h
  rw [h]
  exact ⟨Int.natCast_nonneg _, by omega⟩

private theorem digitAt (x : Nat) {i n : Nat} (inside : i < n) :
    (digits n x)[i]? = some (UInt8.ofNat (x / 256 ^ i)) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [digits]
    | succ i =>
      rw [digits, List.getElem?_cons_succ, ih _ (by omega), Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm 256]

private theorem Written.step {little : Bool} {x i : Nat} {r : Int} {ys : List UInt8}
    (done : Written little x ys i) (more : i < ys.length) (eq : Remaining x i r)
    (bound : x < 2 ^ 64) :
    Written little x (putLow ys (if little then i else ys.length - 1 - i) r) (i + 1) := by
  have hr := eq.inRange bound
  have bits : IntTy.u64.toBits r = x / 256 ^ i := by
    change (BitVec.ofInt 64 r).toNat = _
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hr.1 (by omega)]
    rw [show r = ((x / 256 ^ i : Nat) : Int) from eq]
    rfl
  intro j before
  rw [putLow_length, putLow, List.getElem?_set, bits]
  by_cases same : i = j
  · subst j
    cases little <;> simp [more, show ys.length - 1 - i < ys.length by omega]
  · have diff : ys.length - 1 - i ≠ ys.length - 1 - j := by omega
    specialize done j (by omega)
    cases little <;> simpa [same, diff] using done

private theorem Written.done {little : Bool} {x : Nat} {ys : List UInt8}
    (done : Written little x ys ys.length) : ys = encode little ys.length x := by
  have eq : (if little then ys else ys.reverse) = digits ys.length x := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < ys.length
    · rw [digitAt x inside]
      specialize done i inside
      cases little <;> simpa [List.getElem?_reverse inside] using done
    · rw [List.getElem?_eq_none (by cases little <;> simp [Nat.le_of_not_gt inside]),
          List.getElem?_eq_none (by simp [Nat.le_of_not_gt inside])]
  cases little with
  | true => exact eq
  | false => simpa [encode] using congrArg List.reverse eq

private theorem shiftBoundU64 {x : Int} (valid : 0 ≤ x ∧ x ≤ 18446744073709551615)
    (n : Nat) : 0 ≤ x.shiftRight n ∧ x.shiftRight n ≤ 18446744073709551615 := by
  change 0 ≤ x >>> n ∧ x >>> n ≤ _
  rw [Int.shiftRight_eq_div_pow]
  exact ⟨Int.ediv_nonneg valid.1 (Int.natCast_nonneg _),
    Int.le_trans (Int.ediv_le_self _ valid.1) valid.2⟩

private theorem rejected {little : Bool} {xs : List UInt8} {x : Nat}
    (bad : ¬Fits xs.length x) :
    writeOK xs.length x = false ∧ Fields.bytes xs = Fields.bytes (writeBytes little xs x) := by
  simp [writeOK, writeBytes, bad]

private theorem nextByte {xs ys : List UInt8} {x i r : Int} {little : Bool}
    (valid : x ≤ 18446744073709551615) (start : 0 ≤ i) (more : i < xs.length)
    (len : ys.length = xs.length) (eq : Remaining x.toNat i.toNat r)
    (done : Written little x.toNat ys i.toNat) :
    i + 1 ≤ xs.length ∧ Remaining x.toNat (i + 1).toNat (r.shiftRight 8) ∧
      Written little x.toNat
        (putLow ys (if little then i.toNat else (xs.length - 1 - i : Int).toNat) r)
        (i + 1).toNat := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega,
      show (xs.length - 1 - i : Int).toNat = ys.length - 1 - i.toNat by omega]
  exact ⟨by omega, eq.step, done.step (by omega) eq (by omega)⟩

private def writing (little : Bool) (xs : List UInt8) (x : Int) :
    Plan (Int × Int × List UInt8) :=
  Plan.range write write.loop0
    (fun s => [.uniqueSlice (.int .u8) (.bytes s.2.2), .int .u64 s.2.1, .bool little,
      .int .usize xs.length])
    (fun s => (s.1, xs.length))
    (fun s => 0 ≤ s.1 ∧ s.1 ≤ xs.length ∧ s.2.2.length = xs.length ∧
      Fits xs.length x.toNat ∧ Remaining x.toNat s.1.toNat s.2.1 ∧
      Written little x.toNat s.2.2 s.1.toNat)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
/-- The helper changes the slice only when the full value fits. -/
theorem write_correct (xs : List UInt8) (x : Int) (little : Bool)
    (size : IntTy.usize.inRange xs.length) (valid : IntTy.u64.inRange x) :
    Returns write [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x, .bool little]
      (.bool (writeOK xs.length x.toNat))
      [.present (.buffer (.int .u8) (.bytes (writeBytes little xs x.toNat)))] := by
  mir_vcg (writing little xs x) with cursor
  -- Invalid widths and discarded high bits take separate early returns.
  · simp [writeOK, writeBytes, Fits]
  · apply rejected
    unfold Fits
    omega
  · apply rejected
    intro fits
    exact (by assumption : ¬x.shiftRight ((xs.length : Int) * 8).toNat = 0)
      ((shiftFits valid.1 xs.length).mpr fits.2.2)
  · have fits := (shiftFits valid.1 xs.length).mp (by assumption)
    refine ⟨⟨List.length_pos_iff.mpr (by assumption), by omega, ?_⟩, ?_⟩
    · simpa using (Int.toNat_lt valid.1).mp fits
    · simp [Remaining, Written, Int.toNat_of_nonneg valid.1]
  · have := shiftBoundU64 valid ((xs.length : Int) * 8).toNat
    omega
  -- An eight-byte field accepts every u64 without shifting by 64.
  · have width : xs.length = 8 := by omega
    simp [Remaining, Written, width, Int.toNat_of_nonneg valid.1]
    omega
  all_goals rcases cursor with ⟨i, r, ys⟩; simp only at *
  · apply nextByte (xs := xs) (ys := ys) (little := true) (i := i) (r := r)
      valid.2 <;> grind
  · have eq : Remaining x.toNat i.toNat r := by grind
    have := eq.step.inRange (by omega)
    omega
  · have := low_bound r
    omega
  · apply nextByte (xs := xs) (ys := ys) (little := false) (i := i) (r := r)
      valid.2 <;> grind
  · have eq : Remaining x.toNat i.toNat r := by grind
    have := eq.step.inRange (by omega)
    omega
  · have := low_bound r
    omega
  · have fits : Fits xs.length x.toNat := by grind
    have len : ys.length = xs.length := by grind
    have done : Written little x.toNat ys i.toNat := by grind
    rw [show i.toNat = ys.length by omega] at done
    rw [writeOK, decide_eq_true fits, writeBytes, ite_eq_left fits, ← len, ← done.done]
    exact ⟨rfl, rfl⟩

theorem writeLe_correct (xs : List UInt8) (x : Int)
    (size : IntTy.usize.inRange xs.length) (valid : IntTy.u64.inRange x) :
    Returns writeLe [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x]
      (.bool (writeOK xs.length x.toNat))
      [.present (.buffer (.int .u8) (.bytes (writeBytes true xs x.toNat)))] := by
  mir_vcg using [write_correct]

theorem writeBe_correct (xs : List UInt8) (x : Int)
    (size : IntTy.usize.inRange xs.length) (valid : IntTy.u64.inRange x) :
    Returns writeBe [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x]
      (.bool (writeOK xs.length x.toNat))
      [.present (.buffer (.int .u8) (.bytes (writeBytes false xs x.toNat)))] := by
  mir_vcg using [write_correct]

/-- A rejected call preserves every byte of the original slice. -/
theorem write_rejected (little : Bool) (xs : List UInt8) (x : Int)
    (size : IntTy.usize.inRange xs.length) (valid : IntTy.u64.inRange x)
    (bad : ¬Fits xs.length x.toNat) :
    Returns (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x] (.bool false)
      [.present (.buffer (.int .u8) (.bytes xs))] := by
  cases little
  · simpa [writeOK, writeBytes, bad] using writeBe_correct xs x size valid
  · simpa [writeOK, writeBytes, bad] using writeLe_correct xs x size valid

/-- The public reader recovers the exact integer from the public writer's output.
The caller can choose any initial contents for the destination. -/
theorem write_read (little : Bool) (xs : List UInt8) (x : Nat) (fits : Fits xs.length x) :
    Returns (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x] (.bool true)
      [.present (.buffer (.int .u8) (.bytes (encode little xs.length x)))] ∧
    Returns (if little then readLe else readBe) [.bytes (encode little xs.length x)]
      (.aggregate read.resultLayout (some read.tags.Option.Some)
        (.present (.int .u64 x) .nil)) := by
  have size : IntTy.usize.inRange xs.length := by
    rw [IntTy.inRange_usize]
    unfold Fits at fits
    omega
  have valid : IntTy.u64.inRange x := by
    have := Nat.pow_le_pow_right (by decide : 256 > 0) fits.2.1
    rw [IntTy.inRange_u64]
    unfold Fits at fits
    omega
  constructor
  · cases little
    · simpa [writeOK, writeBytes, fits, ite_eq_left fits] using writeBe_correct xs x size valid
    · simpa [writeOK, writeBytes, fits, ite_eq_left fits] using writeLe_correct xs x size valid
  · have size' : IntTy.usize.inRange (encode little xs.length x).length := by
      rw [encode_length]
      exact size
    have readBack : Returns (if little then readLe else readBe) [.bytes (encode little xs.length x)]
        (readResult little (encode little xs.length x)) := by
      cases little
      · exact readBe_correct _ size'
      · exact readLe_correct _ size'
    simpa [readResult, readSpec, fits.1, fits.2.1, decode_encode little fits.2.2] using readBack

/-- Reading a valid slice and writing the result at the same width restores the slice. -/
theorem read_write (little : Bool) (xs dst : List UInt8)
    (width : 0 < xs.length ∧ xs.length ≤ 8) (len : dst.length = xs.length) :
    Returns (if little then readLe else readBe) [.bytes xs]
      (.aggregate read.resultLayout (some read.tags.Option.Some)
        (.present (.int .u64 (decode little xs)) .nil)) ∧
    Returns (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes dst), .int .u64 (decode little xs)] (.bool true)
      [.present (.buffer (.int .u8) (.bytes xs))] := by
  have fits : Fits dst.length (decode little xs) := by
    rw [len]
    exact ⟨width.1, width.2, decode_lt little xs⟩
  have both := write_read little dst (decode little xs) fits
  rw [len, encode_decode] at both
  exact both.symm

end SomeLang.Examples.Contracts.Bytes
