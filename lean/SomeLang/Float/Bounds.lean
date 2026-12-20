import SomeLang.Float.Lemmas

/-!
Well-formed floating words fit their declared storage type after arithmetic
and conversions. These bounds justify removing a final word mask in proofs.
-/

namespace SomeLang.FloatTy

variable {t : FloatTy} {x y : Nat}

theorem cast_lt (dst : FloatTy) (hx : x < 2 ^ t.width) :
    t.cast dst x < 2 ^ dst.width := by
  by_cases same : t = dst
  · subst dst; rwa [cast_self]
  have neq : (t == dst) = false := by cases t <;> cases dst <;> first | rfl | contradiction
  simp only [cast, neq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact signed_lt _ (quiet_payload_range t dst x).2
  split
  · exact signed_lt _ dst.infinity_lt_signBit
  · exact round_lt ..

@[simp] theorem cast_mod (dst : FloatTy) (hx : x < 2 ^ t.width) :
    t.cast dst x % 2 ^ dst.width = t.cast dst x :=
  Nat.mod_eq_of_lt (cast_lt dst hx)

@[simp] theorem neg_mod (t : FloatTy) (x : Nat) :
    t.neg x % 2 ^ t.width = t.neg x :=
  Nat.mod_eq_of_lt (neg_lt t x)

theorem ofInt_lt (t : FloatTy) (x : Int) : t.ofInt x < 2 ^ t.width := round_lt ..

@[simp] theorem ofInt_mod (t : FloatTy) (x : Int) :
    t.ofInt x % 2 ^ t.width = t.ofInt x :=
  Nat.mod_eq_of_lt (ofInt_lt t x)


theorem nan_lt (t : FloatTy) : t.nan < 2 ^ t.width := by cases t <;> decide

private theorem quiet_lt (hx : x < 2 ^ t.width) (low : t.magnitude x < t.nan) :
    x + t.quietBit < 2 ^ t.width := by
  have split := signed_magnitude hx
  have limit : t.nan + t.quietBit = t.signBit := by cases t <;> rfl
  rw [← twice_signBit]
  unfold signed at split
  split at split <;> omega

theorem propagated_lt {v : Nat} (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width)
    (pick : t.propagated x y = some v) : v < 2 ^ t.width := by
  unfold propagated at pick
  split at pick
  · rename_i first
    cases pick
    simp only [Bool.and_eq_true, decide_eq_true_eq] at first
    exact quiet_lt hx first.2
  split at pick
  · rename_i second
    cases pick
    simp only [Bool.and_eq_true, decide_eq_true_eq] at second
    exact quiet_lt hy second.2
  split at pick
  · cases pick; exact hx
  split at pick
  · cases pick; exact hy
  · contradiction

theorem add_lt (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) (subtract := false) :
    t.add x y subtract < 2 ^ t.width := by
  unfold add
  split
  · exact propagated_lt hx hy (by assumption)
  dsimp only
  have hb : (if subtract then t.neg y else y) < 2 ^ t.width := by
    split
    · exact neg_lt t y
    · exact hy
  generalize (if subtract then t.neg y else y) = z at hb ⊢
  split
  · split
    · exact nan_lt t
    · exact hx
  · split
    · exact hb
    · exact round_lt ..

theorem mul_lt (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) :
    t.mul x y < 2 ^ t.width := by
  unfold mul
  split
  · exact propagated_lt hx hy (by assumption)
  dsimp only
  split
  · split
    · exact nan_lt t
    · exact signed_lt _ t.infinity_lt_signBit
  · exact round_lt ..

theorem div_lt (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) :
    t.div x y < 2 ^ t.width := by
  unfold div
  split
  · exact propagated_lt hx hy (by assumption)
  dsimp only
  split
  · exact nan_lt t
  split
  · exact signed_lt _ t.infinity_lt_signBit
  split
  · exact signed_lt _ t.signBit_pos
  · exact round_lt ..

@[simp] theorem add_mod (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) (subtract : Bool) :
    t.add x y subtract % 2 ^ t.width = t.add x y subtract :=
  Nat.mod_eq_of_lt (add_lt hx hy subtract)

@[simp] theorem mul_mod (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) :
    t.mul x y % 2 ^ t.width = t.mul x y := Nat.mod_eq_of_lt (mul_lt hx hy)

@[simp] theorem div_mod (hx : x < 2 ^ t.width) (hy : y < 2 ^ t.width) :
    t.div x y % 2 ^ t.width = t.div x y := Nat.mod_eq_of_lt (div_lt hx hy)

end SomeLang.FloatTy
