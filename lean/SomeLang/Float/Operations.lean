import SomeLang.Float.Precision

/-!
Per-operation precision guarantees for finite inputs. Addition and subtraction
align the exact integers at the smaller input exponent. Multiplication and
division use the product and ratio of significands respectively.
-/

namespace SomeLang.FloatTy

variable {t : FloatTy} {x y n d : Nat}

/-- A word represents the signed ratio `n / d * 2^e` rounded once to format
`t`. The sign applies even on overflow and signed underflow. All error
comparisons use integer multiples of the original unit in the last place. -/
structure Rounded (t : FloatTy) (bits : Nat) (negative : Bool) (n d : Nat) (e : Int) : Prop where
  denominator : 0 < d
  valid : bits < 2 ^ t.width
  ordered : t.isNaN bits = false
  sign : t.negative bits = negative
  exactZero : n = 0 → bits = t.signed negative 0
  overflow : 0 < n →
    let unit := t.unitExponent n d e
    let nearest := roundEven (n <<< (e - unit).toNat) (d <<< (unit - e).toNat)
    t.isInf bits = true ↔
      (t.bias : Int) < unit + t.fractionBits ∨
      (unit + t.fractionBits = (t.bias : Int) ∧ nearest = 2 * t.implicitBit)
  underflow : 0 < n →
    let unit := t.unitExponent n d e
    t.isZero bits = true ↔ 2 * (n <<< (e - unit).toNat) ≤ d <<< (unit - e).toNat
  precision : 0 < n → t.magnitude bits < t.infinity →
    let unit := t.unitExponent n d e
    let numerator := n <<< (e - unit).toNat
    let denominator := d <<< (unit - e).toNat
    let output := t.coefficient bits unit
    let error := scaledError numerator denominator output
    (∀ k, error ≤ scaledError numerator denominator k) ∧
      2 * error ≤ denominator ∧ (2 * error = denominator → output % 2 = 0)

theorem round_correct (t : FloatTy) (s : Bool) (n : Nat) (hd : 0 < d) (e : Int) :
    t.Rounded (t.round s n d e) s n d e := by
  refine ⟨hd, round_lt .., round_not_nan .., ?_, ?_, fun hn => round_isInf_iff t s hn hd e,
    fun hn => round_isZero_iff t s hn hd e, fun hn => round_precision s hn hd e⟩
  · simp only [round]
    split
    · exact negative_signed _ t.signBit_pos
    · exact negative_signed _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) t.infinity_lt_signBit)
  · rintro rfl
    exact round_zero ..

theorem add_precision (hx : t.magnitude x < t.infinity) (hy : t.magnitude y < t.infinity) :
    let e := min (t.exponent x) (t.exponent y)
    let sum := t.scaled x e + t.scaled y e
    let sign := sum < 0 || (sum == 0 && t.negative x && t.negative y)
    t.Rounded (t.add x y) sign sum.natAbs 1 e := by
  simp only [add, propagated_none (not_nan_of_finite hx) (not_nan_of_finite hy),
    not_inf_of_finite hx, not_inf_of_finite hy, Bool.false_eq_true, ↓reduceIte]
  exact round_correct _ _ _ (by decide) _

theorem sub_precision (hx : t.magnitude x < t.infinity) (hy : t.magnitude y < t.infinity) :
    let e := min (t.exponent x) (t.exponent y)
    let diff := t.scaled x e - t.scaled y e
    let sign := diff < 0 || (diff == 0 && t.negative x && !t.negative y)
    t.Rounded (t.add x y true) sign diff.natAbs 1 e := by
  have same : t.exponent (t.neg y) = t.exponent y := by simp [exponent]
  simp only [add, propagated_none (not_nan_of_finite hx) (not_nan_of_finite hy),
    isInf_neg, not_inf_of_finite hx, not_inf_of_finite hy, Bool.false_eq_true, ↓reduceIte,
    same, scaled_neg, Int.add_neg_eq_sub, negative_neg]
  exact round_correct _ _ _ (by decide) _

theorem mul_precision (hx : t.magnitude x < t.infinity) (hy : t.magnitude y < t.infinity) :
    t.Rounded (t.mul x y) (t.negative x != t.negative y)
      (t.significand x * t.significand y) 1 (t.exponent x + t.exponent y) := by
  simp only [mul, propagated_none (not_nan_of_finite hx) (not_nan_of_finite hy),
    not_inf_of_finite hx, not_inf_of_finite hy, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact round_correct _ _ _ (by decide) _

/-- A nonzero divisor gives an exact ratio before the single rounding step.
For a zero divisor use `div_zero` or `zero_div_zero`. -/
theorem div_precision (hx : t.magnitude x < t.infinity) (hy : t.magnitude y < t.infinity)
    (nonzero : t.isZero y = false) :
    t.Rounded (t.div x y) (t.negative x != t.negative y)
      (t.significand x) (t.significand y) (t.exponent x - t.exponent y) := by
  have pos : 0 < t.significand y := by
    have mag : 0 < t.magnitude y := by simpa [isZero, Nat.pos_iff_ne_zero] using nonzero
    have bit := t.implicitBit_pos
    simp only [significand]
    split <;> omega
  simp only [div, propagated_none (not_nan_of_finite hx) (not_nan_of_finite hy),
    not_inf_of_finite hx, not_inf_of_finite hy, nonzero, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have h := round_correct t (t.negative x != t.negative y) (t.significand x) pos
    (t.exponent x - t.exponent y)
  split
  · rename_i zero
    have m : t.significand x = 0 := by simp [significand, show t.magnitude x = 0 from eq_of_beq zero]
    rw [m, round_zero] at h
    rw [m]
    exact h
  · exact h

theorem ofInt_precision (t : FloatTy) (x : Int) :
    t.Rounded (t.ofInt x) (x < 0) x.natAbs 1 0 :=
  round_correct _ _ _ (by decide) _

theorem cast_precision (dst : FloatTy) (hx : x < 2 ^ t.width)
    (finite : t.magnitude x < t.infinity) :
    dst.Rounded (t.cast dst x) (t.negative x) (t.significand x) 1 (t.exponent x) := by
  have h := round_correct dst (t.negative x) (t.significand x) (show 0 < 1 by decide) (t.exponent x)
  by_cases same : t = dst
  · subst dst
    rw [round_decode hx finite] at h
    rw [cast_self]
    exact h
  have diff : (t == dst) = false := by cases t <;> cases dst <;> first | rfl | contradiction
  simp only [cast, diff, not_nan_of_finite finite, not_inf_of_finite finite,
    Bool.false_eq_true, ↓reduceIte]
  exact h

end SomeLang.FloatTy
