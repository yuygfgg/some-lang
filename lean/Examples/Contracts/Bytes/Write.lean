import Examples.Contracts.Bytes.Read
import SomeLang.Bytes.Mutate

/-! Write fixed-width unsigned integers into mutable byte slices. -/

namespace SomeLang.Examples.Contracts.Bytes

open SomeLang.Proof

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

@[simp] theorem writeBytes_length (little : Bool) (xs : List UInt8) (x : Nat) :
    (writeBytes little xs x).length = xs.length := by
  unfold writeBytes
  split <;> simp

def low (x : Int) : Int := (UInt8.ofNat (IntTy.u64.toBits x)).toNat

def putLow (xs : List UInt8) (i : Nat) (x : Int) : List UInt8 :=
  xs.set i (UInt8.ofNat (IntTy.u64.toBits x))

theorem mask (x : Int) :
    Numeric.binaryInt .bitAnd .u64 x 255 = .ok (.int .u64 (low x)) := by
  have h : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 255).toNat =
      (UInt8.ofNat (IntTy.u64.toBits x)).toNat := by
    rw [BitVec.toNat_and, UInt8.toNat_ofNat']
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  exact congrArg (fun n : Nat => Except.ok (Value.int .u64 n)) h

theorem setLow (xs : List UInt8) (i : Nat) (x : Int) :
    (Fields.bytes xs).set i (some (.int .u8 (low x))) = Fields.bytes (putLow xs i x) :=
  Fields.set_byte xs i [UInt8.ofNat (IntTy.u64.toBits x)] 0

@[simp] private theorem putLow_length (xs : List UInt8) (i : Nat) (x : Int) :
    (putLow xs i x).length = xs.length := by
  simp [putLow]

-- The loop writes the least significant byte first. The destination index
-- depends on byte order. The remaining quotient does not.
private def Written (little : Bool) (x : Nat) (ys : List UInt8) (i : Nat) : Prop :=
  ∀ j, j < i →
    ys[if little then j else ys.length - 1 - j]? = some (UInt8.ofNat (x / 256 ^ j))

private def Remaining (x i : Nat) (r : Int) : Prop :=
  r = (x / 256 ^ i : Nat)

private theorem shiftFits {x : Int} (nonneg : 0 ≤ x) (n : Nat) :
    x.shiftRight ((n : Int) * 8).toNat = 0 ↔ x.toNat < 256 ^ n := by
  change x >>> ((n : Int) * 8).toNat = 0 ↔ _
  rw [show ((n : Int) * 8).toNat = n * 8 by omega, Int.shiftRight_eq_div_pow, Nat.pow_mul']
  have eq := Int.natCast_ediv x.toNat (256 ^ n)
  rw [Int.toNat_of_nonneg nonneg] at eq
  change x / ((256 ^ n : Nat) : Int) = 0 ↔ _
  rw [← eq, Int.natCast_eq_zero, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]

theorem low_bound (x : Int) : 0 ≤ low x ∧ low x ≤ 255 := by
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

theorem shiftBoundU64 {x : Int} (valid : 0 ≤ x ∧ x ≤ 18446744073709551615)
    (n : Nat) : 0 ≤ x.shiftRight n ∧ x.shiftRight n ≤ 18446744073709551615 := by
  change 0 ≤ x >>> n ∧ x >>> n ≤ _
  rw [Int.shiftRight_eq_div_pow]
  exact ⟨Int.ediv_nonneg valid.1 (Int.natCast_nonneg _),
    Int.le_trans (Int.ediv_le_self _ valid.1) valid.2⟩

/-- Shift once per digit. The current remainder is the quotient after
discarding the low bytes already stored. -/
private def storeDigits (little : Bool) (n : Nat) (ys : List UInt8) (i : Nat) (r : Int) :
    List UInt8 :=
  if i < n then
    let j := if little then i else n - 1 - i
    storeDigits little n (putLow ys j r) (i + 1) (r.shiftRight 8)
  else ys
termination_by n - i

private theorem storeDigits_correct {little : Bool} {ys : List UInt8} {x n i : Nat} {r : Int}
    (len : ys.length = n) (inside : i ≤ n) (valid : x < 2^64)
    (eq : Remaining x i r) (done : Written little x ys i) :
    storeDigits little n ys i r = encode little n x := by
  rw [storeDigits]
  split
  · dsimp only
    apply storeDigits_correct (by rw [putLow_length, len]) (by omega) valid eq.step
    simpa only [len] using done.step (by omega) eq valid
  · have full : Written little x ys ys.length := by rwa [show ys.length = i by omega]
    rw [← len]
    exact full.done
termination_by n - i
decreasing_by omega

/-- At width eight, every u64 fits. Avoid shifting by 64. -/
def accepts (n x : Nat) : Bool :=
  decide (0 < n ∧ n ≤ 8 ∧ (n = 8 ∨ (x : Int).shiftRight (n * 8) = 0))

theorem accepts_iff (n x : Nat) (valid : x < 2^64) : accepts n x = true ↔ Fits n x := by
  have fits := shiftFits (Int.natCast_nonneg x) n
  rw [Int.toNat_natCast, show ((n : Int) * 8).toNat = n * 8 by omega] at fits
  rw [accepts, decide_eq_true_eq, fits]
  unfold Fits
  by_cases eight : n = 8
  · subst n
    omega
  · simp [eight]

def storeNumber (little : Bool) (xs : List UInt8) (x : Nat) : Bool × List UInt8 :=
  if accepts xs.length x then (true, storeDigits little xs.length xs 0 x)
  else (false, xs)

theorem storeNumber_correct (little : Bool) (xs : List UInt8) (x : Nat) (valid : x < 2^64) :
    storeNumber little xs x = (writeOK xs.length x, writeBytes little xs x) := by
  simp only [storeNumber, accepts_iff _ _ valid, writeOK, writeBytes]
  split
  · rw [storeDigits_correct rfl (by omega) valid (by simp [Remaining]) (by simp [Written])]
    simp_all
  · simp_all

/-- Out-of-range writes leave every byte intact. -/
theorem write_rejected (little : Bool) (xs : List UInt8) (x : Nat)
    (valid : x < 2^64) (bad : ¬Fits xs.length x) :
    storeNumber little xs x = (false, xs) := by
  simp [storeNumber_correct little xs x valid, writeOK, writeBytes, bad]

/-- Every accepted value round-trips at the original width. -/
theorem write_read (little : Bool) (xs : List UInt8) (x : Nat) (fits : Fits xs.length x) :
    storeNumber little xs x = (true, encode little xs.length x) ∧
      readNumber little (encode little xs.length x) = some x := by
  have valid : x < 2^64 :=
    Nat.lt_of_lt_of_le fits.2.2 (Nat.pow_le_pow_right (by decide : 0 < 256) fits.2.1)
  rw [storeNumber_correct little xs x valid, readNumber_correct]
  simp [writeOK, writeBytes, fits, readSpec, decode_encode little fits.2.2]

/-- Decoding and rewriting at the same width restores the original bytes. -/
theorem read_write (little : Bool) (xs dst : List UInt8)
    (width : 0 < xs.length ∧ xs.length ≤ 8) (len : dst.length = xs.length) :
    readNumber little xs = some (decode little xs) ∧
      storeNumber little dst (decode little xs) = (true, xs) := by
  have fits : Fits dst.length (decode little xs) := by
    rw [len]
    exact ⟨width.1, width.2, decode_lt little xs⟩
  have both := write_read little dst (decode little xs) fits
  rw [len, encode_decode] at both
  exact both.symm

def checkedWrite (little : Bool) (xs : List UInt8) (x fuel : Nat) : Bool :=
  let result := storeNumber little xs x
  decide (x < 2^64 ∧
    (Runtime.execute (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x] fuel).observe =
      .stopped (.returned (.bool result.1) [.present (.buffer (.int .u8) (.bytes result.2))]))

theorem write_correct (little : Bool) (xs : List UInt8) (x fuel : Nat)
    (ok : checkedWrite little xs x fuel = true) :
    Returns (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x] (.bool (writeOK xs.length x))
      [.present (.buffer (.int .u8) (.bytes (writeBytes little xs x)))] := by
  unfold checkedWrite at ok
  obtain ⟨valid, checked⟩ := of_decide_eq_true ok
  rw [storeNumber_correct little xs x valid] at checked
  exact ⟨fuel, checked⟩

/-- Compose two completed executions with the proven round-trip law. -/
theorem checked_roundtrip (little : Bool) (xs : List UInt8) (x n m : Nat)
    (fits : Fits xs.length x) (written : checkedWrite little xs x n = true)
    (readBack : checkedRead little (encode little xs.length x) m = true) :
    Returns (if little then writeLe else writeBe)
      [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 x] (.bool true)
      [.present (.buffer (.int .u8) (.bytes (encode little xs.length x)))] ∧
    Returns (if little then readLe else readBe) [.bytes (encode little xs.length x)]
      (numberResult (some x)) := by
  constructor
  · simpa [writeOK, writeBytes, fits, ite_eq_left fits] using write_correct little xs x n written
  · have decoded := (write_read little xs x fits).2
    rw [readNumber_correct] at decoded
    simpa only [readResult, decoded] using read_correct little _ m readBack

end SomeLang.Examples.Contracts.Bytes
