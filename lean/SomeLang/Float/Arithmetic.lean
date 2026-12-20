import SomeLang.Float.Bounds

/-!
Properties of binary arithmetic on encoded values. The hypotheses separate
finite operations from the exceptional cases required by the language.
-/

namespace SomeLang.FloatTy

variable {t : FloatTy} {x y : Nat}

/-- The exact word for positive one. -/
def one (t : FloatTy) : Nat := t.bias * t.implicitBit

@[simp] theorem isZero_one (t : FloatTy) : t.isZero t.one = false := by cases t <;> rfl
@[simp] theorem isNaN_one (t : FloatTy) : t.isNaN t.one = false := by cases t <;> rfl
@[simp] theorem isInf_one (t : FloatTy) : t.isInf t.one = false := by cases t <;> rfl
@[simp] theorem negative_one (t : FloatTy) : t.negative t.one = false := by cases t <;> rfl
@[simp] theorem significand_one (t : FloatTy) : t.significand t.one = t.implicitBit := by
  cases t <;> rfl
@[simp] theorem exponent_one (t : FloatTy) : t.exponent t.one = -(t.fractionBits : Int) := by
  cases t <;> rfl

theorem propagated_none (hx : t.isNaN x = false) (hy : t.isNaN y = false) :
    t.propagated x y = none := by
  simp [propagated, hx, hy]

theorem not_nan_of_finite (h : t.magnitude x < t.infinity) : t.isNaN x = false := by
  simp [isNaN, Nat.le_of_lt h]

theorem not_inf_of_finite (h : t.magnitude x < t.infinity) : t.isInf x = false := by
  simp [isInf, Nat.ne_of_lt h]

private theorem product_bounds {n : Nat} (hn : 0 < n) (k : Nat) :
    2 ^ (n.log2 + k) ≤ n <<< k ∧ n <<< k < 2 * 2 ^ (n.log2 + k) := by
  have pos := Nat.ne_of_gt hn
  have lo := Nat.mul_le_mul_right (2 ^ k) (Nat.log2_self_le pos)
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos k)
  rw [Nat.pow_succ', Nat.mul_assoc, ← Nat.pow_add] at hi
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact ⟨lo, by rwa [← Nat.pow_add]⟩

/-- A positive quotient divided by its selected power of two lies in [1, 2).
Shifting the numerator accommodates negative exponents without fractions. -/
theorem ratioExponent_spec {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    let e := ratioExponent n d
    d <<< e.toNat ≤ n <<< (-e).toNat ∧ n <<< (-e).toNat < 2 * (d <<< e.toNat) := by
  let k : Int := (n.log2 : Int) - d.log2
  have eq : n.log2 + (-k).toNat = d.log2 + k.toNat := by unfold k; omega
  have left := product_bounds hn (-k).toNat
  rw [eq] at left
  have right := product_bounds hd k.toNat
  dsimp only
  rw [show ratioExponent n d = if n <<< (-k).toNat < d <<< k.toNat then k - 1 else k from rfl]
  split
  · by_cases sign : k ≤ 0
    · have num : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
      have den : (k - 1).toNat = k.toNat := by omega
      rw [num, den, Nat.shiftLeft_add, Nat.shiftLeft_eq _ 1]
      omega
    · have num : (-(k - 1)).toNat = (-k).toNat := by omega
      have den : k.toNat = (k - 1).toNat + 1 := by omega
      have same : d <<< k.toNat = (d <<< (k - 1).toNat) * 2 := by
        rw [den, Nat.shiftLeft_add, Nat.shiftLeft_eq _ 1]
      rw [num]
      omega
  · omega

private theorem ratioExponent_pow {n : Nat} (pos : n ≠ 0) (k : Nat) :
    ratioExponent n (2 ^ k) = (n.log2 : Int) - k := by
  let diff := (n.log2 : Int) - k
  have same : n.log2 + (-diff).toNat = k + diff.toNat := by unfold diff; omega
  have lower := Nat.mul_le_mul_right (2 ^ (-diff).toNat) (Nat.log2_self_le pos)
  rw [← Nat.pow_add, same, Nat.pow_add] at lower
  simp only [ratioExponent, Nat.log2_two_pow, Nat.shiftLeft_eq]
  exact ite_eq_right (Nat.not_lt.mpr lower)

private theorem roundEven_div_shift (n k : Nat) (shift : Int) :
    roundEven (n <<< (shift + k).toNat) ((2 ^ k) <<< (-(shift + k)).toNat) =
      roundEven (n <<< shift.toNat) (1 <<< (-shift).toNat) := by
  let more := k - (-shift).toNat
  have num : (shift + k).toNat = shift.toNat + more := by unfold more; omega
  have den : k + (-(shift + k)).toNat = (-shift).toNat + more := by unfold more; omega
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  rw [num, Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add 2 k, den, Nat.pow_add,
    roundEven_mul_both _ _ (Nat.two_pow_pos more)]

/-- Division by an exact power of two offsets the exponent without rounding. -/
theorem round_div_pow (t : FloatTy) (s : Bool) (n k : Nat) (e : Int) :
    t.round s n (2 ^ k) (e + k) = t.round s n 1 e := by
  by_cases zero : n = 0
  · simp [zero]
  have same : (n.log2 : Int) - k + (e + k) = (n.log2 : Int) + e := by omega
  have diff (f : Int) : e + k - f + t.fractionBits = e - f + t.fractionBits + k := by omega
  simp only [round, zero, ↓reduceIte, ratioExponent_pow zero, ratioExponent_one zero,
    same, diff, roundEven_div_shift]

private theorem signed_inf (hx : x < 2 ^ t.width) (h : t.magnitude x = t.infinity) :
    t.signed (t.negative x) t.infinity = x := by
  rw [← h, signed_magnitude hx]

/-- Multiplication by positive one preserves non-NaN words bit for bit. -/
theorem mul_one (hx : x < 2 ^ t.width) (ordered : t.isNaN x = false) :
    t.mul x t.one = x := by
  have le : t.magnitude x ≤ t.infinity := by simpa [isNaN] using ordered
  rcases Nat.eq_or_lt_of_le le with inf | finite
  · have hi : t.isInf x := by simp [isInf, inf]
    have nz : t.isZero x = false := by
      have pos : t.infinity > 0 := by cases t <;> decide
      simp [isZero, inf, Nat.ne_of_gt pos]
    simp [mul, propagated_none ordered (isNaN_one t), hi, nz, signed_inf hx inf]
  · simp only [mul, propagated_none ordered (isNaN_one t), not_inf_of_finite finite,
      isInf_one, Bool.or_false, Bool.false_eq_true, ↓reduceIte, negative_one, Bool.bne_false,
      significand_one, exponent_one, implicitBit, ← Int.sub_eq_add_neg, round_scale,
      round_decode hx finite]

/-- Division by positive one preserves non-NaN words bit for bit. -/
theorem div_one (hx : x < 2 ^ t.width) (ordered : t.isNaN x = false) :
    t.div x t.one = x := by
  have le : t.magnitude x ≤ t.infinity := by simpa [isNaN] using ordered
  rcases Nat.eq_or_lt_of_le le with inf | finite
  · have hi : t.isInf x := by simp [isInf, inf]
    simp [div, propagated_none ordered (isNaN_one t), hi, signed_inf hx inf]
  · by_cases z : t.isZero x
    · have same : t.signed (t.negative x) 0 = x := by
        rw [← show t.magnitude x = 0 from eq_of_beq z, signed_magnitude hx]
      simp [div, propagated_none ordered (isNaN_one t), not_inf_of_finite finite, z, same]
    have nz := Bool.eq_false_iff.mpr z
    simp only [div, propagated_none ordered (isNaN_one t), not_inf_of_finite finite,
      isInf_one, isZero_one, nz, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      negative_one, Bool.bne_false, significand_one, exponent_one, implicitBit, Int.sub_neg,
      round_div_pow, round_decode hx finite]

@[simp] theorem round_self (t : FloatTy) {n : Nat} (pos : 0 < n) :
    t.round false n n 0 = t.one := by
  have lo : 1 - (t.bias : Int) ≤ 0 := by cases t <;> decide
  have ratio : ratioExponent n n = 0 := by simp [ratioExponent]
  have eq : ((t.bias : Int) - 1).toNat + 1 = t.bias := by omega
  have upper : t.bias * t.implicitBit ≤ t.infinity := by
    rw [← infinity_field]
    exact Nat.mul_le_mul_right _ (by omega)
  have exactDiv : roundEven (n * 2 ^ t.fractionBits) n = t.implicitBit := by
    rw [Nat.mul_comm]
    exact roundEven_mul _ _ pos
  simp only [round, Nat.ne_of_gt pos, ↓reduceIte, ratio, Int.add_zero, Int.max_eq_right lo,
    Int.sub_zero, Int.zero_add, Int.toNat_natCast, Int.toNat_neg_natCast,
    Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one, exactDiv]
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, eq, Nat.min_eq_right upper]
  rfl

theorem div_self (finite : t.magnitude x < t.infinity) (nonzero : t.isZero x = false) :
    t.div x x = t.one := by
  have ordered := not_nan_of_finite finite
  have nz : 0 < t.magnitude x := by simpa [isZero, Nat.pos_iff_ne_zero] using nonzero
  have pos : 0 < t.significand x := by
    have hi := t.implicitBit_pos
    simp only [significand]
    split <;> omega
  simp [div, propagated_none ordered ordered, not_inf_of_finite finite, nonzero, round_self t pos]

section Zero

@[simp] theorem isNaN_zero (t : FloatTy) (s : Bool) :
    t.isNaN (t.signed s 0) = false := by simp [isNaN]

@[simp] theorem isInf_zero (t : FloatTy) (s : Bool) :
    t.isInf (t.signed s 0) = false := by cases t <;> cases s <;> rfl

@[simp] theorem isZero_zero (t : FloatTy) (s : Bool) :
    t.isZero (t.signed s 0) = true := by simp [isZero]

@[simp] theorem significand_zero (t : FloatTy) (s : Bool) :
    t.significand (t.signed s 0) = 0 := by simp [significand]

@[simp] theorem exponent_zero (t : FloatTy) (s : Bool) :
    t.exponent (t.signed s 0) = 1 - (t.bias : Int) - t.fractionBits := by
  cases t <;> cases s <;> rfl

@[simp] theorem scaled_zero (t : FloatTy) (s : Bool) (base : Int) :
    t.scaled (t.signed s 0) base = 0 := by
  simp [scaled]

@[simp] theorem scaled_neg (t : FloatTy) (x : Nat) (base : Int) :
    t.scaled (t.neg x) base = - t.scaled x base := by
  cases sign : t.negative x <;> simp [scaled, significand, exponent, sign]

/-- Cancellation of finite opposite values gives positive zero,
including when the operands already have zero magnitude. -/
theorem sub_self (finite : t.magnitude x < t.infinity) : t.add x x true = 0 := by
  have ordered := not_nan_of_finite finite
  simp [add, propagated_none ordered ordered, not_inf_of_finite finite, Int.add_right_neg, signed]

theorem mul_zero (s : Bool) (finite : t.magnitude x < t.infinity) :
    t.mul x (t.signed s 0) = t.signed (t.negative x != s) 0 := by
  simp [mul, propagated_none (not_nan_of_finite finite) (isNaN_zero t s),
    not_inf_of_finite finite]

/-- The sign of a zero denominator determines the sign of the infinity. -/
theorem div_zero (s : Bool) (ordered : t.isNaN x = false) (nonzero : t.isZero x = false) :
    t.div x (t.signed s 0) = t.signed (t.negative x != s) t.infinity := by
  simp [div, propagated_none ordered (isNaN_zero t s), nonzero]

theorem zero_div (s : Bool) (ordered : t.isNaN x = false) (nonzero : t.isZero x = false) :
    t.div (t.signed s 0) x = t.signed (s != t.negative x) 0 := by
  simp [div, propagated_none (isNaN_zero t s) ordered, nonzero]

@[simp] theorem zero_div_zero (t : FloatTy) (s r : Bool) :
    t.div (t.signed s 0) (t.signed r 0) = t.nan := by
  simp [div, propagated_none (isNaN_zero t s) (isNaN_zero t r)]

@[simp] theorem zero_add_zero (t : FloatTy) (s r : Bool) :
    t.add (t.signed s 0) (t.signed r 0) = t.signed (s && r) 0 := by
  simp [add, propagated_none (isNaN_zero t s) (isNaN_zero t r)]

private theorem round_scaled {base : Int} (hx : x < 2 ^ t.width)
    (finite : t.magnitude x < t.infinity) (lo : base ≤ t.exponent x) :
    t.round (t.negative x) (t.scaled x base).natAbs 1 base = x := by
  have abs : (t.scaled x base).natAbs =
      t.significand x * 2 ^ (t.exponent x - base).toNat := by
    cases h : t.negative x <;> simp only [scaled, h, Bool.false_eq_true, ↓reduceIte,
      Int.natAbs_neg, Int.natAbs_natCast, Nat.shiftLeft_eq]
  have same : t.exponent x - (↑(t.exponent x - base).toNat : Int) = base := by omega
  have result := round_scale t (t.negative x) (t.significand x)
    (t.exponent x - base).toNat (t.exponent x)
  rw [same, round_decode hx finite] at result
  rw [abs]
  exact result

private theorem scaled_sign (nz : t.isZero x = false) (e : Int) :
    t.scaled x e ≠ 0 ∧ decide (t.scaled x e < 0) = t.negative x := by
  have pos : 0 < t.significand x := by
    have mag : 0 < t.magnitude x := by simpa [isZero, Nat.pos_iff_ne_zero] using nz
    have bit := t.implicitBit_pos
    simp only [significand]
    split <;> omega
  have shifted : 0 < t.significand x <<< (t.exponent x - e).toNat := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos pos (Nat.two_pow_pos _)
  unfold scaled
  cases h : t.negative x <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

/-- Adding signed zero preserves every ordered nonzero value. Adding two
zeros gives negative zero only when both inputs are negative. -/
theorem add_zero (s : Bool) (hx : x < 2 ^ t.width) (ordered : t.isNaN x = false) :
    t.add x (t.signed s 0) = if t.isZero x then t.signed (t.negative x && s) 0 else x := by
  cases z : t.isZero x with
  | true =>
    have h : t.signed (t.negative x) 0 = x := by
      rw [← show t.magnitude x = 0 from eq_of_beq z, signed_magnitude hx]
    simpa only [h, ↓reduceIte] using zero_add_zero t (t.negative x) s
  | false =>
    have le : t.magnitude x ≤ t.infinity := by simpa [isNaN] using ordered
    rcases Nat.eq_or_lt_of_le le with inf | finite
    · have hi : t.isInf x := by simp [isInf, inf]
      simp [add, propagated_none ordered (isNaN_zero t s), hi]
    let base := min (t.exponent x) (t.exponent (t.signed s 0))
    have ⟨nz, sign⟩ := scaled_sign z base
    have result := round_scaled hx finite (show base ≤ t.exponent x from Int.min_le_left ..)
    simp only [add, propagated_none ordered (isNaN_zero t s), not_inf_of_finite finite,
      isInf_zero, Bool.false_eq_true, ↓reduceIte, scaled_zero, Int.add_zero]
    rw [sign, beq_eq_false_iff_ne.mpr nz, Bool.false_and, Bool.false_and, Bool.or_false]
    exact result

end Zero

end SomeLang.FloatTy
