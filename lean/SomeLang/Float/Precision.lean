import SomeLang.Float.Arithmetic

/-!
Rounding at the precision of the target format. The exponent determines the
spacing of adjacent values before rounding. For a subnormal, this spacing
stays fixed. At a carry into the next exponent, the spacing can double.
-/

namespace SomeLang.FloatTy

variable {t : FloatTy} {n d q : Nat}

private theorem shift_mono (n : Nat) {i j : Nat} (h : i ≤ j) : n <<< i ≤ n <<< j := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

/-- The selected binary exponent puts the exact magnitude between the
implicit bit and the next binade, before accounting for subnormals. -/
private theorem normalized_ratio (hn : 0 < n) (hd : 0 < d) (p : Nat) :
    let k := (p : Int) - ratioExponent n d
    let numerator := n <<< k.toNat
    let denominator := d <<< (-k).toNat
    2 ^ p * denominator ≤ numerator ∧ numerator < 2 * (2 ^ p * denominator) := by
  let r := ratioExponent n d
  let extra := p - r.toNat
  have a : ((p : Int) - r).toNat = (-r).toNat + extra := by unfold extra; omega
  have b : p + (-((p : Int) - r)).toNat = r.toNat + extra := by unfold extra; omega
  have num : n <<< ((p : Int) - r).toNat = (n <<< (-r).toNat) * 2 ^ extra := by
    rw [a, Nat.shiftLeft_add, Nat.shiftLeft_eq _ extra]
  have den : 2 ^ p * (d <<< (-((p : Int) - r)).toNat) =
      (d <<< r.toNat) * 2 ^ extra := by
    rw [Nat.shiftLeft_eq, Nat.mul_left_comm, ← Nat.pow_add, b, Nat.pow_add,
      Nat.shiftLeft_eq, Nat.mul_assoc]
  dsimp only
  rw [num, den, ← Nat.mul_assoc 2]
  have facts := ratioExponent_spec hn hd
  exact ⟨Nat.mul_le_mul_right _ facts.1,
    Nat.mul_lt_mul_of_pos_right facts.2 (Nat.two_pow_pos _)⟩

private theorem roundEven_lower (hd : 0 < d) (h : q * d ≤ n) : q ≤ roundEven n d := by
  have bound := (roundEven_spec n d hd).1
  by_cases low : q ≤ roundEven n d
  · exact low
  have gap := Nat.mul_le_mul_left d (Nat.lt_of_not_ge low)
  rw [Nat.mul_succ, Nat.mul_comm d q] at gap
  unfold scaledError at bound
  omega

private theorem roundEven_upper (hd : 0 < d) (h : n ≤ q * d) : roundEven n d ≤ q := by
  have bound := (roundEven_spec n d hd).1
  by_cases high : roundEven n d ≤ q
  · exact high
  have gap := Nat.mul_le_mul_left d (Nat.lt_of_not_ge high)
  rw [Nat.mul_succ, Nat.mul_comm d q] at gap
  unfold scaledError at bound
  omega

/-- Exponent of one unit in the last place of the unrounded value
`n / d * 2^e`. Both `n` and `d` must be positive. -/
def unitExponent (t : FloatTy) (n d : Nat) (e : Int) : Int :=
  max (1 - (t.bias : Int)) (ratioExponent n d + e) - t.fractionBits

private theorem coefficient_limits (t : FloatTy) (hn : 0 < n) (hd : 0 < d) (e : Int) :
    let unit := t.unitExponent n d e
    let nearest := roundEven (n <<< (e - unit).toNat) (d <<< (unit - e).toNat)
    nearest ≤ 2 * t.implicitBit ∧
      (t.implicitBit ≤ nearest ∨ unit = 1 - t.bias - t.fractionBits) := by
  let unit := t.unitExponent n d e
  let shift := (t.fractionBits : Int) - ratioExponent n d
  have lo : e - unit ≤ shift := by unfold unit unitExponent shift; omega
  have hi : -shift ≤ unit - e := by omega
  have pos : 0 < d <<< (unit - e).toNat := Nat.shiftLeft_pos_iff.mpr hd
  have bounds := normalized_ratio hn hd t.fractionBits
  constructor
  · apply roundEven_upper pos
    rw [Nat.mul_assoc]
    exact Nat.le_trans (shift_mono n (Int.toNat_le_toNat lo)) (Nat.le_trans
      (Nat.le_of_lt bounds.2) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (shift_mono d (Int.toNat_le_toNat hi)))))
  · by_cases normal : e - unit = shift
    · left
      apply roundEven_lower pos
      have same : unit - e = -shift := by omega
      rw [normal, same]
      exact bounds.1
    · right
      unfold unit unitExponent shift at *
      omega

/-- Count units of the original spacing in a decoded result. A carry into
the next exponent doubles the weight of each stored significand bit. -/
def coefficient (t : FloatTy) (x : Nat) (unit : Int) : Nat :=
  t.significand x <<< (t.exponent x - unit).toNat

private def packed (t : FloatTy) (unit : Int) (q : Nat) : Nat :=
  (unit + t.fractionBits + t.bias - 1).toNat * t.implicitBit + q

private theorem round_packed (t : FloatTy) (s : Bool) (hn : 0 < n) (d : Nat) (e : Int) :
    let unit := t.unitExponent n d e
    let nearest := roundEven (n <<< (e - unit).toNat) (d <<< (unit - e).toNat)
    t.round s n d e = t.signed s (min t.infinity (t.packed unit nearest)) := by
  let exp := max (1 - (t.bias : Int)) (ratioExponent n d + e)
  have a : e - (exp - t.fractionBits) = e - exp + t.fractionBits := by omega
  have b : exp - t.fractionBits - e = -(e - exp + t.fractionBits) := by omega
  unfold exp at a b
  simp only [round, Nat.ne_of_gt hn, ↓reduceIte, packed, unitExponent,
    Int.sub_add_cancel, a, b]

private theorem overflow {unit : Int} (hi : q ≤ 2 * t.implicitBit)
    (lo : t.implicitBit ≤ q ∨ unit = 1 - t.bias - t.fractionBits) :
    t.infinity ≤ t.packed unit q ↔
      (t.bias : Int) < unit + t.fractionBits ∨
      (unit + t.fractionBits = (t.bias : Int) ∧ q = 2 * t.implicitBit) := by
  let field := (unit + t.fractionBits + t.bias - 1).toNat
  have b : 0 < t.bias := by cases t <;> decide
  change t.infinity ≤ field * t.implicitBit + q ↔ _
  rcases Int.lt_trichotomy (unit + t.fractionBits) (t.bias : Int) with lt | eq | gt
  · have room : field + 2 < 2 * t.bias + 1 := by unfold field; omega
    have cap := Nat.mul_lt_mul_of_pos_right room t.implicitBit_pos
    rw [Nat.add_mul, infinity_field] at cap
    omega
  · have full : field + 2 = 2 * t.bias + 1 := by unfold field; omega
    have cap := t.infinity_field
    rw [← full, Nat.add_mul] at cap
    omega
  · have tooLarge : 2 * t.bias + 1 ≤ field + 1 := by unfold field; omega
    have cap := Nat.mul_le_mul_right t.implicitBit tooLarge
    rw [infinity_field, Nat.add_mul, Nat.one_mul] at cap
    omega

/-- A nonzero finite ratio rounds to infinity exactly when the initial
exponent overflows, or a carry overflows the largest exponent. -/
theorem round_isInf_iff (t : FloatTy) (s : Bool) (hn : 0 < n) (hd : 0 < d) (e : Int) :
    let unit := t.unitExponent n d e
    let nearest := roundEven (n <<< (e - unit).toNat) (d <<< (unit - e).toNat)
    t.isInf (t.round s n d e) = true ↔
      (t.bias : Int) < unit + t.fractionBits ∨
      (unit + t.fractionBits = (t.bias : Int) ∧ nearest = 2 * t.implicitBit) := by
  have ⟨hi, lo⟩ := coefficient_limits t hn hd e
  dsimp only
  rw [round_packed t s hn d e, isInf, magnitude_signed _
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit), ← overflow hi lo,
    beq_iff_eq]
  omega

private theorem decode_packed {unit : Int} (s : Bool)
    (minUnit : 1 - (t.bias : Int) - t.fractionBits ≤ unit)
    (hi : q ≤ 2 * t.implicitBit)
    (lo : t.implicitBit ≤ q ∨ unit = 1 - t.bias - t.fractionBits)
    (finite : t.packed unit q < t.infinity) :
    let x := t.signed s (t.packed unit q)
    t.negative x = s ∧ unit ≤ t.exponent x ∧ t.exponent x ≤ unit + 1 ∧
      t.coefficient x unit = q := by
  let exp := unit + t.fractionBits
  have noOverflow := mt (overflow hi lo).mpr (Nat.not_le.mpr finite)
  have lowExp : 1 - (t.bias : Int) ≤ exp := by unfold exp; omega
  have maxExp : exp ≤ (t.bias : Int) := by unfold exp; omega
  have positive := t.implicitBit_pos
  dsimp only
  refine ⟨negative_signed _ (Nat.lt_trans finite t.infinity_lt_signBit), ?_⟩
  by_cases subnormal : q < t.implicitBit
  · have minExp : unit = 1 - t.bias - t.fractionBits := by omega
    have field : (unit + t.fractionBits + t.bias - 1).toNat = 0 := by omega
    have m : t.packed unit q = q := by simp [packed, field]
    have small := Nat.lt_trans subnormal (show t.implicitBit < t.signBit by cases t <;> decide)
    rw [m]
    have e : t.exponent (t.signed s q) = unit := by
      rw [exponent, magnitude_signed _ small, Nat.div_eq_of_lt subnormal, minExp]
      rfl
    simp [coefficient, significand, magnitude_signed _ small, e, subnormal]
    omega
  by_cases carry : q = 2 * t.implicitBit
  · have next : exp + 1 ≤ (t.bias : Int) := by unfold exp; omega
    have field : (exp + 1 + t.bias - 1).toNat = (exp + t.bias - 1).toNat + 1 := by omega
    have bits : t.packed unit q = (exp + 1 + t.bias - 1).toNat * t.implicitBit + t.implicitBit := by
      rw [field, Nat.add_mul, Nat.one_mul, carry]
      unfold packed exp
      omega
    have highBit : t.implicitBit < 2 * t.implicitBit := by omega
    have facts := decode_normal s (exp + 1) (Nat.le_refl _) highBit (by omega) next
    have e : exp + 1 - t.fractionBits = unit + 1 := by unfold exp; omega
    rw [bits, coefficient, facts.2.2.1, facts.2.2.2, e,
      show unit + 1 - unit = 1 by omega, Nat.shiftLeft_eq]
    simp [carry, Nat.mul_comm]
    omega
  have facts := decode_normal s exp (Nat.le_of_not_lt subnormal) (by omega) lowExp maxExp
  have e : exp - t.fractionBits = unit := by unfold exp; omega
  change unit ≤ t.exponent (t.signed s ((exp + t.bias - 1).toNat * t.implicitBit + q)) ∧ _
  unfold packed coefficient
  rw [facts.2.2.2, facts.2.2.1, e]
  simp
  omega

/-- Read a finite rounded word in units of the original spacing. Its integer
coefficient is the nearest-even rounding of the exact scaled ratio. -/
theorem round_coefficient (s : Bool) (hn : 0 < n) (hd : 0 < d) (e : Int)
    (finite : t.magnitude (t.round s n d e) < t.infinity) :
    let unit := t.unitExponent n d e
    let x := t.round s n d e
    t.negative x = s ∧ unit ≤ t.exponent x ∧ t.exponent x ≤ unit + 1 ∧
      t.coefficient x unit = roundEven (n <<< (e - unit).toNat) (d <<< (unit - e).toNat) := by
  have ⟨hi, lo⟩ := coefficient_limits t hn hd e
  have minUnit : 1 - (t.bias : Int) - t.fractionBits ≤ t.unitExponent n d e := by
    unfold unitExponent
    omega
  dsimp only
  rw [round_packed t s hn d e] at finite ⊢
  rw [magnitude_signed _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit)] at finite
  have smaller : t.packed (t.unitExponent n d e)
      (roundEven (n <<< (e - t.unitExponent n d e).toNat)
        (d <<< (t.unitExponent n d e - e).toNat)) < t.infinity := by omega
  rw [Nat.min_eq_right (Nat.le_of_lt smaller)]
  exact decode_packed s minUnit hi lo smaller

/-- The exact input and the decoded output differ by at most half a unit
of the target precision. If the error is exactly half a unit, the output
coefficient is even. Multiplication by the positive denominator keeps both
bounds integral. -/
theorem round_precision (s : Bool) (hn : 0 < n) (hd : 0 < d) (e : Int)
    (finite : t.magnitude (t.round s n d e) < t.infinity) :
    let unit := t.unitExponent n d e
    let numerator := n <<< (e - unit).toNat
    let denominator := d <<< (unit - e).toNat
    let output := t.coefficient (t.round s n d e) unit
    let error := scaledError numerator denominator output
    (∀ k, error ≤ scaledError numerator denominator k) ∧
      2 * error ≤ denominator ∧ (2 * error = denominator → output % 2 = 0) := by
  dsimp only
  rw [(round_coefficient s hn hd e finite).2.2.2]
  exact ⟨fun k => roundEven_nearest _ _ k (Nat.shiftLeft_pos_iff.mpr hd),
    roundEven_spec _ _ (Nat.shiftLeft_pos_iff.mpr hd)⟩

/-- Signed underflow to zero occurs up to and including half of the
smallest subnormal increment, with a tie going to zero. -/
theorem round_isZero_iff (t : FloatTy) (s : Bool) (hn : 0 < n) (hd : 0 < d) (e : Int) :
    let unit := t.unitExponent n d e
    t.isZero (t.round s n d e) = true ↔
      2 * (n <<< (e - unit).toNat) ≤ d <<< (unit - e).toNat := by
  let unit := t.unitExponent n d e
  let numerator := n <<< (e - unit).toNat
  let denominator := d <<< (unit - e).toNat
  let q := roundEven numerator denominator
  have pos : 0 < denominator := Nat.shiftLeft_pos_iff.mpr hd
  have limit : t.implicitBit ≤ q ∨ unit = 1 - t.bias - t.fractionBits :=
    (coefficient_limits t hn hd e).2
  have eq : t.packed unit q = 0 ↔ q = 0 := by
    constructor
    · unfold packed; omega
    intro h
    have hi := t.implicitBit_pos
    have field : (unit + t.fractionBits + t.bias - 1).toNat = 0 := by omega
    simp [packed, field, h]
  have inf : 0 < t.infinity := by cases t <;> decide
  dsimp only
  rw [round_packed t s hn d e, isZero, magnitude_signed _
    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit), beq_iff_eq]
  change min t.infinity (t.packed unit q) = 0 ↔ 2 * numerator ≤ denominator
  have iff : q = 0 ↔ 2 * numerator ≤ denominator := by
    unfold q
    rw [roundEven_eq_iff _ _ 0 pos]
    simp [scaledError]
  omega

end SomeLang.FloatTy
