import SomeLang.Float

/-!
Properties of the integer rounding kernel and the IEEE binary formats.
All bit-pattern arguments are natural numbers in the declared word range.
-/

namespace SomeLang.FloatTy

section Rounding

/-- Scale the absolute error of rounding `n / d` to `q` by the denominator. -/
def scaledError (n d q : Nat) : Nat := ((n : Int) - ↑(d * q)).natAbs

/-- The error is at most half a unit. The selected endpoint is even at a tie. -/
theorem roundEven_spec (n d : Nat) (hd : 0 < d) :
    2 * scaledError n d (roundEven n d) ≤ d ∧
    (2 * scaledError n d (roundEven n d) = d → roundEven n d % 2 = 0) := by
  have h := Nat.div_add_mod n d
  have r := Nat.mod_lt n hd
  simp only [scaledError, roundEven]
  split
  · rw [Nat.mul_succ]; omega
  · omega

/-- No other natural number is closer to the exact quotient. -/
theorem roundEven_nearest (n d k : Nat) (hd : 0 < d) :
    scaledError n d (roundEven n d) ≤ scaledError n d k := by
  have h := (roundEven_spec n d hd).1
  generalize roundEven n d = q at *
  unfold scaledError at *
  rcases Nat.lt_trichotomy q k with lt | eq | gt
  · have gap := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at gap
    omega
  · simp [eq]
  · have gap := Nat.mul_le_mul_left d gt
    rw [Nat.mul_succ] at gap
    omega

/-- The half-unit bound and the ties-to-even rule determine a unique result. -/
theorem roundEven_eq_iff (n d k : Nat) (hd : 0 < d) :
    roundEven n d = k ↔
      2 * scaledError n d k ≤ d ∧ (2 * scaledError n d k = d → k % 2 = 0) := by
  constructor
  · rintro rfl
    exact roundEven_spec n d hd
  rintro ⟨bound, tie⟩
  have ⟨ok, even⟩ := roundEven_spec n d hd
  generalize roundEven n d = q at *
  unfold scaledError at *
  have close (i j : Nat) (hi : 2 * ((n : Int) - ↑(d * i)).natAbs ≤ d)
      (hj : 2 * ((n : Int) - ↑(d * j)).natAbs ≤ d) : i ≤ j + 1 := by
    by_cases h : i ≤ j + 1
    · exact h
    have gap := Nat.mul_le_mul_left d (show j + 2 ≤ i by omega)
    rw [Nat.mul_add, Nat.mul_two] at gap
    omega
  have left := close q k ok bound
  have right := close k q bound ok
  rcases Nat.lt_trichotomy q k with lt | eq | gt
  · have gap := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at gap
    omega
  · exact eq
  · have gap := Nat.mul_le_mul_left d gt
    rw [Nat.mul_succ] at gap
    omega

@[simp] theorem roundEven_mul (q d : Nat) (hd : 0 < d) : roundEven (q * d) d = q := by
  rw [roundEven_eq_iff _ _ _ hd, scaledError, Nat.mul_comm q d]
  simp [Nat.ne_of_lt hd]

@[simp] theorem roundEven_one (n : Nat) : roundEven n 1 = n := by
  simpa using roundEven_mul n 1 (by decide)

/-- A common positive factor does not affect rounding. -/
theorem roundEven_mul_both (n d : Nat) {k : Nat} (hk : 0 < k) :
    roundEven (n * k) (d * k) = roundEven n d := by
  simp only [roundEven, Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right,
    ← Nat.mul_assoc, Nat.mul_right_cancel_iff hk, Nat.mul_lt_mul_right hk]

end Rounding

section Encoding

variable {t : FloatTy} {x y : Nat}

@[simp] theorem signBit_pos (t : FloatTy) : 0 < t.signBit := by
  cases t <;> decide

@[simp] theorem implicitBit_pos (t : FloatTy) : 0 < t.implicitBit := by
  cases t <;> decide

theorem infinity_lt_signBit (t : FloatTy) : t.infinity < t.signBit := by
  cases t <;> decide

theorem twice_signBit (t : FloatTy) : t.signBit + t.signBit = 2 ^ t.width := by
  cases t <;> rfl

theorem magnitude_lt (t : FloatTy) (x : Nat) : t.magnitude x < t.signBit :=
  Nat.mod_lt _ t.signBit_pos

theorem signed_lt (s : Bool) (h : x < t.signBit) : t.signed s x < 2 ^ t.width := by
  rw [← twice_signBit]
  cases s <;> simp [signed] <;> omega

@[simp] theorem magnitude_signed (s : Bool) (h : x < t.signBit) :
    t.magnitude (t.signed s x) = x := by
  cases s <;> simp [signed, magnitude, Nat.add_mod_left, Nat.mod_eq_of_lt h]

@[simp] theorem negative_signed (s : Bool) (h : x < t.signBit) :
    t.negative (t.signed s x) = s := by
  cases s <;> simp [signed, negative] <;> omega

theorem signed_magnitude (h : x < 2 ^ t.width) :
    t.signed (t.negative x) (t.magnitude x) = x := by
  rw [← twice_signBit] at h
  by_cases b : x < t.signBit
  · simp [signed, negative, magnitude, Nat.mod_eq_of_lt b, Nat.not_le.mpr b]
  · have eq : t.signBit + (x - t.signBit) = x := by omega
    have rest : x - t.signBit < t.signBit := by omega
    change t.signed true (x - t.signBit) = x at eq
    rw [← eq, negative_signed _ rest, magnitude_signed _ rest]

@[simp] theorem magnitude_neg (t : FloatTy) (x : Nat) : t.magnitude (t.neg x) = t.magnitude x :=
  magnitude_signed _ (magnitude_lt t x)

@[simp] theorem negative_neg (t : FloatTy) (x : Nat) : t.negative (t.neg x) = !t.negative x :=
  negative_signed _ (magnitude_lt t x)

theorem neg_lt (t : FloatTy) (x : Nat) : t.neg x < 2 ^ t.width :=
  signed_lt _ (magnitude_lt t x)

/-- Negation preserves all magnitude bits, including signed zero and NaN payloads. -/
@[simp] theorem neg_neg (h : x < 2 ^ t.width) : t.neg (t.neg x) = x := by
  change t.signed (!t.negative (t.neg x)) (t.magnitude (t.neg x)) = x
  rw [negative_neg, Bool.not_not, magnitude_neg, signed_magnitude h]

@[simp] theorem isNaN_neg (t : FloatTy) (x : Nat) : t.isNaN (t.neg x) = t.isNaN x := by
  simp [isNaN]

@[simp] theorem isInf_neg (t : FloatTy) (x : Nat) : t.isInf (t.neg x) = t.isInf x := by
  simp [isInf]

@[simp] theorem isZero_neg (t : FloatTy) (x : Nat) : t.isZero (t.neg x) = t.isZero x := by
  simp [isZero]

@[simp] theorem cast_self (t : FloatTy) (x : Nat) : t.cast t x = x := by
  cases t <;> rfl

@[simp] theorem trunc?_isNaN (h : t.isNaN x) : t.trunc? x = none := by
  have hi : t.magnitude x > t.infinity := of_decide_eq_true h
  simp [trunc?, Nat.le_of_lt hi]

@[simp] theorem trunc?_isInf (h : t.isInf x) : t.trunc? x = none := by
  have hi : t.magnitude x = t.infinity := eq_of_beq h
  simp [trunc?, hi]

@[simp] theorem compare?_isNaN_left (h : t.isNaN x) : t.compare? x y = none := by
  simp [compare?, h]

@[simp] theorem compare?_isNaN_right (h : t.isNaN y) : t.compare? x y = none := by
  simp [compare?, h]

theorem compare?_none_iff : t.compare? x y = none ↔ t.isNaN x ∨ t.isNaN y := by
  simp only [compare?, Bool.or_eq_true]
  split <;> rename_i h
  · simp [h]
  · rw [iff_false_intro h]
    split
    · simp
    · split <;> simp

theorem compare?_self (t : FloatTy) (x : Nat) :
    t.compare? x x = if t.isNaN x then none else some .eq := by
  cases hs : t.negative x <;> simp [compare?, hs]

@[simp] theorem compare?_zeros (t : FloatTy) (s r : Bool) :
    t.compare? (t.signed s 0) (t.signed r 0) = some .eq := by
  simp [compare?, isNaN, isZero]

end Encoding

section Exact

variable {t : FloatTy} {x n : Nat}

theorem infinity_field (t : FloatTy) : (2 * t.bias + 1) * t.implicitBit = t.infinity := by
  cases t <;> rfl

theorem ratioExponent_one (hn : n ≠ 0) : ratioExponent n 1 = n.log2 := by
  have h := Nat.log2_self_le hn
  simp [ratioExponent, Nat.shiftLeft_eq, show Nat.log2 1 = 0 from rfl, Nat.not_lt.mpr h]

private theorem log2_scale (hn : n ≠ 0) (k : Nat) :
    (n * 2 ^ k).log2 = n.log2 + k := by
  have pos := Nat.two_pow_pos k
  apply (Nat.log2_eq_iff (Nat.mul_ne_zero hn (Nat.ne_of_gt pos))).mpr
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn)
  · rw [Nat.add_right_comm, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self pos

private theorem roundEven_shift (n k : Nat) (shift : Int) :
    roundEven ((n * 2 ^ k) <<< (shift - k).toNat) (1 <<< (-(shift - k)).toNat) =
      roundEven (n <<< shift.toNat) (1 <<< (-shift).toNat) := by
  let more := k - shift.toNat
  have num : k + (shift - k).toNat = shift.toNat + more := by unfold more; omega
  have den : (-(shift - k)).toNat = (-shift).toNat + more := by unfold more; omega
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mul_assoc, ← Nat.pow_add, num, Nat.pow_add, ← Nat.mul_assoc,
    den, Nat.pow_add, roundEven_mul_both _ _ (Nat.two_pow_pos more)]

/-- Shifting a significand and compensating in the exponent leaves the
rounded word unchanged. This also covers subnormal and overflow results. -/
theorem round_scale (t : FloatTy) (s : Bool) (n k : Nat) (e : Int) :
    t.round s (n * 2 ^ k) 1 (e - k) = t.round s n 1 e := by
  by_cases zero : n = 0
  · simp [zero, round]
  have pos := Nat.mul_ne_zero zero (Nat.ne_of_gt (Nat.two_pow_pos k))
  have same : (((n.log2 + k : Nat) : Int) + (e - k)) = (n.log2 : Int) + e := by omega
  have diff (f : Int) : e - k - f + t.fractionBits = e - f + t.fractionBits - k := by omega
  simp only [round, zero, pos, ↓reduceIte, ratioExponent_one pos, ratioExponent_one zero,
    log2_scale zero, same, diff, roundEven_shift]

theorem round_lt (t : FloatTy) (s : Bool) (n d : Nat) (e : Int) :
    t.round s n d e < 2 ^ t.width := by
  simp only [round]
  split
  · exact signed_lt s t.signBit_pos
  · exact signed_lt s (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit)

private theorem packed_lt (e : Int) (size : n < 2 * t.implicitBit)
    (hi : e ≤ (t.bias : Int)) :
    (e + t.bias - 1).toNat * t.implicitBit + n < t.infinity := by
  have h : (e + t.bias - 1).toNat + 2 ≤ 2 * t.bias + 1 := by
    have pos : 0 < t.bias := by cases t <;> decide
    omega
  have cap := Nat.mul_le_mul_right t.implicitBit h
  rw [Nat.add_mul, infinity_field] at cap
  omega

/-- Encode an exact significand at an unbiased exponent. The smallest exponent
also admits subnormal significands and both signs of zero. -/
theorem round_exact (s : Bool) (e : Int) (size : n < 2 * t.implicitBit)
    (normal : t.implicitBit ≤ n ∨ e = 1 - t.bias)
    (lo : 1 - (t.bias : Int) ≤ e) (hi : e ≤ (t.bias : Int)) :
    t.round s n 1 (e - t.fractionBits) =
      t.signed s ((e + t.bias - 1).toNat * t.implicitBit + n) := by
  have pos := t.implicitBit_pos
  by_cases zero : n = 0
  · have h : (e + t.bias - 1).toNat = 0 := by omega
    simp [round, zero, h]
  have exp : max (1 - (t.bias : Int)) ((n.log2 : Int) + (e - t.fractionBits)) = e := by
    have upper : n.log2 < t.fractionBits + 1 := by
      rw [Nat.log2_lt zero, Nat.pow_succ, Nat.mul_comm]
      exact size
    have lower : t.implicitBit ≤ n → t.fractionBits ≤ n.log2 := (Nat.le_log2 zero).mpr
    omega
  have fits := Nat.le_of_lt (packed_lt e size hi)
  have shift : e - t.fractionBits - e + t.fractionBits = 0 := by omega
  simp only [round, zero, ↓reduceIte, ratioExponent_one zero, exp, shift, Int.toNat_zero,
    Int.neg_zero, Nat.shiftLeft_zero, roundEven_one, Nat.min_eq_right fits]

/-- Decoding and re-encoding a finite bit pattern is exact, even at the
normal/subnormal boundary and at negative zero. -/
theorem round_decode (hx : x < 2 ^ t.width) (finite : t.magnitude x < t.infinity) :
    t.round (t.negative x) (t.significand x) 1 (t.exponent x) = x := by
  let field := t.magnitude x / t.implicitBit
  let e := (↑(max 1 field) : Int) - t.bias
  have limit : field < 2 * t.bias + 1 := by
    apply (Nat.div_lt_iff_lt_mul t.implicitBit_pos).mpr
    rwa [infinity_field]
  have rem := Nat.mod_lt (t.magnitude x) t.implicitBit_pos
  have pos := t.implicitBit_pos
  have size : t.significand x < 2 * t.implicitBit := by
    simp only [significand]
    split <;> omega
  have normal : t.implicitBit ≤ t.significand x ∨ e = 1 - t.bias := by
    simp only [significand, e, field]
    split
    · rename_i small
      rw [Nat.div_eq_of_lt small]
      omega
    · omega
  have lo : 1 - (t.bias : Int) ≤ e := by unfold e; omega
  have hi : e ≤ (t.bias : Int) := by
    have b : 0 < t.bias := by cases t <;> decide
    unfold e
    omega
  change t.round _ _ 1 (e - t.fractionBits) = _
  rw [round_exact _ e size normal lo hi]
  suffices (e + t.bias - 1).toNat * t.implicitBit + t.significand x = t.magnitude x by
    rw [this, signed_magnitude hx]
  simp only [significand]
  split
  · rename_i small
    have h : field = 0 := Nat.div_eq_of_lt small
    have : (e + t.bias - 1).toNat = 0 := by unfold e; omega
    simp [this]
  · rename_i large
    have h : 1 ≤ field := (Nat.one_le_div_iff t.implicitBit_pos).mpr (by omega)
    have eq : (e + t.bias - 1).toNat + 1 = field := by unfold e; omega
    rw [← Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, eq, Nat.mul_comm field]
    exact Nat.div_add_mod _ _

end Exact

section Integer

variable {t : FloatTy} {m n : Nat}

/-- Decode the exact bits of a normal value. -/
theorem decode_normal (s : Bool) (e : Int) (lower : t.implicitBit ≤ m)
    (upper : m < 2 * t.implicitBit)
    (lo : 1 - (t.bias : Int) ≤ e) (hi : e ≤ (t.bias : Int)) :
    let word := t.signed s ((e + t.bias - 1).toNat * t.implicitBit + m)
    t.magnitude word < t.infinity ∧ t.negative word = s ∧
      t.significand word = m ∧ t.exponent word = e - t.fractionBits := by
  let field := (e + t.bias - 1).toNat
  have fits := packed_lt e upper hi
  have packed := Nat.lt_trans fits t.infinity_lt_signBit
  have div : (field * t.implicitBit + m) / t.implicitBit = field + 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.add_assoc, Nat.add_mul, Nat.one_add]; omega
  have rem : (field * t.implicitBit + m) % t.implicitBit = m - t.implicitBit := by
    rw [Nat.mod_eq_sub_div_mul, div, Nat.add_mul, Nat.one_mul]
    omega
  dsimp only
  refine ⟨by rw [magnitude_signed _ packed]; exact fits, negative_signed _ packed, ?_, ?_⟩
  · simp only [significand, magnitude_signed _ packed]
    rw [rem]
    split <;> omega
  · rw [exponent, magnitude_signed _ packed, div]
    unfold field
    omega

private theorem normalized (positive : n ≠ 0) (small : n < 2 ^ (t.fractionBits + 1)) :
    let factor := 2 ^ (t.fractionBits - n.log2)
    t.implicitBit ≤ n * factor ∧ n * factor < 2 * t.implicitBit := by
  have low := Nat.log2_self_le positive
  have high := Nat.lt_log2_self (n := n)
  have log : n.log2 ≤ t.fractionBits := Nat.le_of_lt_succ ((Nat.log2_lt positive).mpr small)
  let diff := t.fractionBits - n.log2
  have eq : n.log2 + diff = t.fractionBits := by unfold diff; omega
  have low' := Nat.mul_le_mul_right (2 ^ diff) low
  have high' := Nat.mul_lt_mul_of_pos_right high (Nat.two_pow_pos diff)
  rw [← Nat.pow_add, eq] at low'
  rw [Nat.pow_succ', Nat.mul_assoc, ← Nat.pow_add, eq] at high'
  exact ⟨low', high'⟩

/-- Exact conversion of a nonzero binary fraction into the normal range.
The decoded significand gains only trailing zeros. -/
theorem round_normal (s : Bool) (e : Int) (pos : n ≠ 0)
    (precision : n < 2 ^ (t.fractionBits + 1))
    (lo : 1 - (t.bias : Int) ≤ n.log2 + e) (hi : n.log2 + e ≤ (t.bias : Int)) :
    let shift := t.fractionBits - n.log2
    let word := t.round s n 1 e
    t.magnitude word < t.infinity ∧ t.negative word = s ∧
      t.significand word = n * 2 ^ shift ∧ t.exponent word = e - shift := by
  let shift := t.fractionBits - n.log2
  have k_le := Nat.le_of_lt_succ ((Nat.log2_lt pos).mpr precision)
  have norm := normalized pos precision
  have eq : e - shift = (n.log2 : Int) + e - t.fractionBits := by unfold shift; omega
  dsimp only
  rw [← round_scale t s n shift e, eq, round_exact _ _ norm.2 (.inl norm.1) lo hi]
  exact decode_normal s _ norm.1 norm.2 lo hi

/-- Integers shorter than the destination precision never lose bits, for
both signs. This includes every i16 in binary32 and every i32 in binary64. -/
theorem trunc?_ofInt {x : Int} (small : x.natAbs < 2 ^ (t.fractionBits + 1)) :
    t.trunc? (t.ofInt x) = some x := by
  by_cases zero : x = 0
  · subst x; cases t <;> rfl
  have positive := mt Int.natAbs_eq_zero.mp zero
  have k_le := Nat.le_of_lt_succ ((Nat.log2_lt positive).mpr small)
  have bias : t.fractionBits < t.bias := by cases t <;> decide
  have ⟨finite, sign, sig, exp⟩ :=
    round_normal (decide (x < 0)) 0 positive small (by omega) (by omega)
  rw [ofInt, trunc?, ite_eq_right (Nat.not_le.mpr finite), sig, sign, exp]
  simp only [Int.zero_sub, Int.toNat_neg_natCast, Int.neg_neg, Int.toNat_natCast,
    Nat.shiftLeft_zero, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    decide_eq_true_eq]
  split <;> congr 1 <;> omega

end Integer

section Conversion

variable {t dst : FloatTy} {x : Nat}

@[simp] theorem isNaN_infinity (t : FloatTy) (s : Bool) :
    t.isNaN (t.signed s t.infinity) = false := by
  simp [isNaN, magnitude_signed _ t.infinity_lt_signBit]

@[simp] theorem isInf_infinity (t : FloatTy) (s : Bool) :
    t.isInf (t.signed s t.infinity) = true := by
  simp [isInf, magnitude_signed _ t.infinity_lt_signBit]

@[simp] theorem round_zero (t : FloatTy) (s : Bool) (d : Nat) (e : Int) :
    t.round s 0 d e = t.signed s 0 := by
  simp [round]

@[simp] theorem round_not_nan (t : FloatTy) (s : Bool) (n d : Nat) (e : Int) :
    t.isNaN (t.round s n d e) = false := by
  simp only [isNaN, round]
  split
  · simp
  · rw [magnitude_signed _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.min_le_left _ _

@[simp] theorem cast_zero (t dst : FloatTy) (s : Bool) :
    t.cast dst (t.signed s 0) = dst.signed s 0 := by
  cases t <;> cases dst <;> cases s <;> rfl

@[simp] theorem cast_infinity (t dst : FloatTy) (s : Bool) :
    t.cast dst (t.signed s t.infinity) = dst.signed s dst.infinity := by
  cases t <;> cases dst <;> cases s <;> rfl

/-- Quieting or resizing a payload never produces infinity and never
spills into the sign bit. -/
theorem quiet_payload_range (t dst : FloatTy) (x : Nat) :
    let payload := t.magnitude x % t.implicitBit * dst.implicitBit / t.implicitBit
    let mask := payload ||| dst.quietBit
    0 < mask ∧ dst.infinity + mask < dst.signBit := by
  let payload := (t.magnitude x % t.implicitBit) * dst.implicitBit / t.implicitBit
  have fit : payload < dst.implicitBit := by
    apply (Nat.div_lt_iff_lt_mul t.implicitBit_pos).mpr
    rw [Nat.mul_comm dst.implicitBit]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ t.implicitBit_pos) dst.implicitBit_pos
  have hi : payload ||| dst.quietBit < dst.implicitBit :=
    Nat.or_lt_two_pow fit (by cases dst <;> decide)
  have lo : 0 < payload ||| dst.quietBit :=
    Nat.lt_of_lt_of_le (by cases dst <;> decide) Nat.right_le_or
  have bound : dst.infinity + (payload ||| dst.quietBit) < dst.signBit := by
    have : dst.infinity + dst.implicitBit = dst.signBit := by cases dst <;> decide
    omega
  exact ⟨lo, bound⟩

/-- A precision change can alter a NaN payload but preserves the class. -/
@[simp] theorem isNaN_cast (t dst : FloatTy) (x : Nat) :
    dst.isNaN (t.cast dst x) = t.isNaN x := by
  by_cases same : t = dst
  · subst dst; rw [cast_self]
  have neq : (t == dst) = false := by cases t <;> cases dst <;> first | rfl | contradiction
  rw [cast, neq]
  by_cases nan : t.isNaN x
  · have ⟨lo, bound⟩ := quiet_payload_range t dst x
    simp only [nan, Bool.false_eq_true, ↓reduceIte]
    rw [isNaN, magnitude_signed _ bound]
    exact decide_eq_true (by omega)
  · simp only [nan, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- Every non-NaN binary32 word makes an exact round trip through binary64.
The proof includes both infinities, signed zeros, and all subnormals. -/
theorem cast_f32_f64_f32 (hx : x < 2 ^ 32) (hn : f32.isNaN x = false) :
    f64.cast f32 (f32.cast f64 x) = x := by
  have restore := signed_magnitude (t := f32) hx
  have le : f32.magnitude x ≤ f32.infinity := by
    simpa [isNaN] using hn
  rcases Nat.eq_or_lt_of_le le with inf | finite
  · have hs := restore
    rw [inf] at hs
    rw [← hs, cast_infinity, cast_infinity]
  by_cases zero : f32.magnitude x = 0
  · have hs := restore
    rw [zero] at hs
    rw [← hs, cast_zero, cast_zero]
  have pos : f32.significand x ≠ 0 := by
    have bit := f32.implicitBit_pos
    simp only [significand]
    split <;> omega
  have fit : f32.significand x < 2 ^ 24 := by
    have h := Nat.mod_lt (f32.magnitude x) f32.implicitBit_pos
    change _ < 2 * f32.implicitBit
    simp only [significand]
    split <;> omega
  have expBound : -149 ≤ f32.exponent x ∧ f32.exponent x ≤ 104 := by
    have bits : f32.magnitude x / f32.implicitBit < 255 := by
      exact (Nat.div_lt_iff_lt_mul f32.implicitBit_pos).mpr finite
    simp only [exponent, bias, fractionBits]
    omega
  have hi := (Nat.log2_lt pos).mpr fit
  have precision : f32.significand x < 2 ^ (f64.fractionBits + 1) :=
    Nat.lt_trans fit (by decide)
  have ⟨wide, sign, sig, exp⟩ := round_normal (f32.negative x) (f32.exponent x) pos precision
    (by simp only [bias]; omega) (by simp only [bias]; omega)
  have narrow : f32.cast f64 x = f64.round (f32.negative x) (f32.significand x) 1 (f32.exponent x) := by
    have hi : f32.isInf x = false := by simp [isInf, Nat.ne_of_lt finite]
    simp [cast, hn, hi, show (f32 == f64) = false from rfl]
  rw [narrow, cast]
  have notInf := Nat.ne_of_lt wide
  simp only [show (f64 == f32) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    round_not_nan, isInf, beq_eq_false_iff_ne.mpr notInf, sign, sig, exp]
  rw [round_scale, round_decode hx finite]

end Conversion

end SomeLang.FloatTy
