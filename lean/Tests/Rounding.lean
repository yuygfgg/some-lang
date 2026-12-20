import SomeLang.Float.Operations

/-! Symbolic consequences of the rounding and encoding laws. -/

namespace SomeLang.Tests.Rounding
open SomeLang.FloatTy

-- Halfway between q and q+1, the lower endpoint wins exactly when even.
example (q d : Nat) (positive : d > 0) (even : q % 2 = 0) :
    roundEven (2 * d * q + d) (2 * d) = q := by
  rw [roundEven_eq_iff _ _ _ (by omega), scaledError]
  omega

example (q d : Nat) (positive : d > 0) (odd : q % 2 = 1) :
    roundEven (2 * d * q + d) (2 * d) = q + 1 := by
  rw [roundEven_eq_iff _ _ _ (by omega), scaledError, Nat.mul_succ]
  omega

-- Changing the scale of an exact dyadic number must not introduce a
-- second rounding step, even for an input with more than 64 bits.
example (t : FloatTy) (s : Bool) (n j k : Nat) (e : Int) :
    t.round s (n * 2 ^ j * 2 ^ k) 1 (e - j - k) = t.round s n 1 e := by
  rw [round_scale, round_scale]

example (x : Int) (lo : -32768 ≤ x) (hi : x ≤ 32767) :
    f32.trunc? (f32.ofInt x) = some x := by
  apply trunc?_ofInt
  change x.natAbs < 16777216
  omega

example (x : Int) (lo : -2147483648 ≤ x) (hi : x ≤ 2147483647) :
    f64.trunc? (f64.ofInt x) = some x := by
  apply trunc?_ofInt
  change x.natAbs < 9007199254740992
  omega

-- The second cast can change a NaN payload, but the result stays unordered.
example (x y : Nat) (nan : f32.isNaN x) :
    f32.compare? y (f64.cast f32 (f32.cast f64 x)) = none := by
  apply compare?_isNaN_right
  simpa using nan

example (x : Nat) (valid : x < 2 ^ 32) (ordered : f32.compare? x x ≠ none) :
    f64.cast f32 (f32.cast f64 (f32.neg (f32.neg x))) = x := by
  rw [neg_neg (t := f32) valid]
  apply cast_f32_f64_f32 valid
  simpa [compare?_none_iff] using ordered

example (t : FloatTy) (s : Bool) :
    t.neg (t.signed s 0) = t.signed (!s) 0 := by
  simp [neg]

-- Width checks eliminate the masks that the machine applies on every write.
example (x : Nat) (valid : x < 2 ^ 32) (ordered : f32.isNaN x = false) :
    f64.cast f32 (f32.cast f64 x % 2 ^ 64) % 2 ^ 32 = x := by
  have h : f32.cast f64 x < 2 ^ 64 := cast_lt (t := f32) f64 valid
  rw [Nat.mod_eq_of_lt h, cast_f32_f64_f32 valid ordered, Nat.mod_eq_of_lt valid]

example (t : FloatTy) (x y : Nat) (okX : x < 2 ^ t.width) (okY : y < 2 ^ t.width) :
    t.add (t.mul x y) (t.div x y) true < 2 ^ t.width :=
  add_lt (mul_lt okX okY) (div_lt okX okY) true

-- Ordered values, including negative zero and infinity, survive both identity operations.
example (t : FloatTy) (x : Nat) (valid : x < 2 ^ t.width) (ordered : t.isNaN x = false) :
    t.div (t.mul x t.one) t.one = x := by
  rw [mul_one valid ordered, div_one valid ordered]

example (t : FloatTy) (x : Nat) (finite : t.magnitude x < t.infinity)
    (nonzero : t.isZero x = false) :
    t.div x x = t.one ∧ t.add x x true = 0 :=
  ⟨div_self finite nonzero, sub_self finite⟩

-- Negative zero is an identity for addition. Positive zero changes the
-- bit pattern of a negative-zero operand even though they compare equal.
example (t : FloatTy) (x : Nat) (valid : x < 2 ^ t.width) (ordered : t.isNaN x = false) :
    t.add x (t.signed true 0) = x := by
  rw [add_zero true valid ordered]
  split
  · rename_i zero
    have mag : t.magnitude x = 0 := eq_of_beq zero
    rw [Bool.and_true, ← mag, signed_magnitude valid]
  · rfl

example (t : FloatTy) : t.add (t.signed true 0) (t.signed false 0) = 0 := by
  rw [zero_add_zero]
  rfl

example (t : FloatTy) : t.div t.one (t.signed true 0) = t.signed true t.infinity := by
  rw [div_zero true (isNaN_one t) (isZero_one t), negative_one]
  rfl

example (t : FloatTy) (s r : Bool) :
    t.div (t.signed s 0) (t.signed r 0) = t.nan := zero_div_zero t s r

-- In an overflowing division the sign still follows the input signs.
example (t : FloatTy) (x y : Nat) (hx : t.magnitude x < t.infinity)
    (hy : t.magnitude y < t.infinity) (nz : t.isZero y = false) :
    t.negative (t.div x y) = (t.negative x != t.negative y) :=
  (div_precision hx hy nz).sign

-- Measure the rounded quotient at the original spacing, including any
-- carry from the largest subnormal to the smallest normal.
example (t : FloatTy) (x y : Nat) (hx : t.magnitude x < t.infinity)
    (hy : t.magnitude y < t.infinity) (nz : t.isZero y = false)
    (positive : 0 < t.significand x) (finite : t.magnitude (t.div x y) < t.infinity) :
    let e := t.exponent x - t.exponent y
    let u := t.unitExponent (t.significand x) (t.significand y) e
    let denominator := t.significand y <<< (u - e).toNat
    let output := t.coefficient (t.div x y) u
    2 * scaledError (t.significand x <<< (e - u).toNat) denominator output ≤ denominator :=
  ((div_precision hx hy nz).precision positive finite).2.1

example (t : FloatTy) (s : Bool) :
    t.isInf (t.round s 1 1 (t.bias + 1)) = true := by
  apply (round_isInf_iff t s (n := 1) (d := 1) (by decide) (by decide) _).mpr
  left
  rw [unitExponent, show ratioExponent 1 1 = 0 from rfl]
  omega

example (t : FloatTy) (s : Bool) :
    t.isZero (t.round s 1 2 (1 - (t.bias : Int) - t.fractionBits)) = true := by
  apply (round_isZero_iff t s (n := 1) (d := 2) (by decide) (by decide) _).mpr
  have ratio : ratioExponent 1 2 = -1 := by rfl
  have eq : t.unitExponent 1 2 (1 - (t.bias : Int) - t.fractionBits) =
      1 - (t.bias : Int) - t.fractionBits := by
    rw [unitExponent, ratio]
    omega
  rw [eq, Int.sub_self]
  decide

example (t : FloatTy) (x y : Nat) (hx : t.magnitude x < t.infinity)
    (hy : t.magnitude y < t.infinity) :
    t.isNaN (t.add x y) = false ∧ t.isNaN (t.add x y true) = false ∧
      t.isNaN (t.mul x y) = false :=
  ⟨(add_precision hx hy).ordered, (sub_precision hx hy).ordered, (mul_precision hx hy).ordered⟩

end SomeLang.Tests.Rounding
