import SomeLang.Numeric

/-! Integer representation laws and rewrite rules for scalar MIR proofs. -/

namespace SomeLang

namespace IntTy

theorem width_pos (t : IntTy) : 0 < t.width := by cases t <;> decide

theorem decode_inRange (t : IntTy) (w : BitVec t.width) : t.inRange (t.decode w) := by
  cases hs : t.signed <;> simp only [decode, inRange, minValue, maxValue, hs, Bool.false_eq_true,
    ↓reduceIte]
  · have h := Int.ofNat_lt.mpr w.isLt
    rw [Int.natCast_pow] at h
    exact ⟨Int.natCast_nonneg _, Int.le_sub_one_of_lt h⟩
  · exact ⟨BitVec.le_toInt w, BitVec.toInt_le⟩

@[simp] theorem ofInt_decode (t : IntTy) (w : BitVec t.width) :
    BitVec.ofInt t.width (t.decode w) = w := by
  cases hs : t.signed <;> simp [decode, hs]

theorem decode_ofInt {t : IntTy} {x : Int} (h : t.inRange x) :
    t.decode (BitVec.ofInt t.width x) = x := by
  cases hs : t.signed <;> simp only [decode, inRange, minValue, maxValue, hs, Bool.false_eq_true,
    ↓reduceIte] at h ⊢
  · rw [BitVec.toNat_ofInt, Int.natCast_pow, Int.cast_ofNat_Int,
        Int.emod_eq_of_lt h.1 (Int.lt_of_le_sub_one h.2)]
    exact Int.toNat_of_nonneg h.1
  · exact BitVec.toInt_ofInt_eq_self (width_pos t) h.1 (Int.lt_of_le_sub_one h.2)

theorem fromBits_inRange (t : IntTy) (bits : Nat) : t.inRange (t.fromBits bits) :=
  decode_inRange _ _

theorem toBits_lt (t : IntTy) (x : Int) : t.toBits x < 2 ^ t.width :=
  (BitVec.ofInt t.width x).isLt

theorem fromBits_toBits {t : IntTy} {x : Int} (h : t.inRange x) :
    t.fromBits (t.toBits x) = x := by
  unfold fromBits toBits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, decode_ofInt h]

theorem toBits_fromBits (t : IntTy) (bits : Nat) :
    t.toBits (t.fromBits bits) = bits % 2 ^ t.width := by
  unfold fromBits toBits
  rw [ofInt_decode, BitVec.toNat_ofNat]

variable {t : IntTy} {x y : Int}

/-- Reinterpreting a word at another signedness preserves every bit. -/
theorem reinterpret_twice {u : IntTy} (hw : t.width = u.width) (hx : t.inRange x) :
    t.fromBits (u.toBits (u.fromBits (t.toBits x))) = x := by
  rw [toBits_fromBits, ← hw, Nat.mod_eq_of_lt (t.toBits_lt x), fromBits_toBits hx]

theorem inRange_neg (ht : t.signed) (hx : t.inRange x) (hne : x ≠ t.minValue) :
    t.inRange (-x) := by
  simp only [inRange, minValue, maxValue, ht, ↓reduceIte] at *
  omega

private theorem signed_word (ht : t.signed) (hx : t.inRange x) :
    (BitVec.ofInt t.width x).toInt = x := by
  simpa only [decode, ht, ↓reduceIte] using decode_ofInt hx

private theorem signed_range (ht : t.signed) (word : BitVec t.width) :
    t.inRange word.toInt := by
  simpa only [decode, ht, ↓reduceIte] using decode_inRange t word

/-- The only signed quotient outside the input type is `MIN / -1`. -/
theorem inRange_tdiv (hx : t.inRange x) (hy : t.inRange y)
    (safe : x ≠ t.minValue ∨ y ≠ -1) : t.inRange (x.tdiv y) := by
  cases ht : t.signed with
  | false =>
    simp only [inRange, minValue, ht, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    exact ⟨Int.tdiv_nonneg hx.1 hy.1, Int.le_trans (Int.tdiv_le_self y hx.1) hx.2⟩
  | true =>
    let a := BitVec.ofInt t.width x
    let b := BitVec.ofInt t.width y
    have ha : a.toInt = x := signed_word ht hx
    have hb : b.toInt = y := signed_word ht hy
    have h : a ≠ BitVec.intMin t.width ∨ b ≠ -1#t.width := by
      rcases safe with hx' | hy'
      · left
        intro eq
        apply hx'
        rw [← ha, eq, BitVec.toInt_intMin_of_pos t.width_pos, minValue, ite_eq_left ht]
      · right
        intro eq
        apply hy'
        rw [← hb, eq, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left t.width_pos]
    rw [← ha, ← hb, ← BitVec.toInt_sdiv_of_ne_or_ne a b h]
    exact signed_range ht _

/-- The source still checks `MIN % -1` before it computes the remainder. -/
theorem inRange_tmod (hx : t.inRange x) (hy : t.inRange y) : t.inRange (x.tmod y) := by
  cases ht : t.signed with
  | false =>
    simp only [inRange, minValue, ht, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    refine ⟨Int.tmod_nonneg _ hx.1, ?_⟩
    by_cases h : y = 0
    · simp [h, hx.2]
    · exact Int.le_trans (Int.le_of_lt (Int.tmod_lt_of_pos x (by omega : 0 < y))) hy.2
  | true =>
    rw [← signed_word ht hx, ← signed_word ht hy, ← BitVec.toInt_srem]
    exact signed_range ht _

/-- Truncation puts the product of the quotient and divisor between
the dividend and zero. This also holds for a negative dividend. -/
theorem inRange_tdiv_mul (hx : t.inRange x) (y : Int) : t.inRange (x.tdiv y * y) := by
  have origin : t.inRange 0 := by cases t <;> decide
  have bound := Nat.mod_le x.natAbs y.natAbs
  rw [← Int.natAbs_tmod] at bound
  rw [Int.tdiv_mul_self]
  unfold inRange at *
  rcases Int.le_total 0 x with pos | neg
  · have := Int.tmod_nonneg y pos
    omega
  · have := Int.tmod_nonneg y (Int.neg_nonneg.mpr neg)
    rw [Int.neg_tmod] at this
    omega

theorem inRange_shr (hx : t.inRange x) (n : Nat) : t.inRange (x >>> n) := by
  cases ht : t.signed with
  | false =>
    simp only [inRange, minValue, ht, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    rw [Int.shiftRight_eq_div_pow]
    exact ⟨Int.ediv_nonneg hx.1 (Int.natCast_nonneg _), Int.le_trans (Int.ediv_le_self _ hx.1) hx.2⟩
  | true =>
    rw [← signed_word ht hx, ← BitVec.toInt_sshiftRight]
    exact signed_range ht _

end IntTy

@[simp] theorem FloatTy.toBits_lt (t : FloatTy) (bits : Nat) :
    t.toBits bits < 2 ^ t.width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem FloatTy.toBits_of_lt {t : FloatTy} {bits : Nat} (h : bits < 2 ^ t.width) :
    t.toBits bits = bits := Nat.mod_eq_of_lt h

namespace Numeric

variable {t u : IntTy} {x y : Int} {reason : AbortReason} {v : Value}

@[simp] theorem checked_ok_iff :
    checked t x reason = .ok v ↔ t.inRange x ∧ v = .int t x := by
  unfold checked
  split <;> simp_all
  exact eq_comm

@[simp] theorem checked_error_iff {fault : Fault} :
    checked t x reason = .error fault ↔ ¬t.inRange x ∧ fault = .abort reason := by
  unfold checked
  split <;> simp_all
  exact eq_comm

theorem checked_of_inRange (h : t.inRange x) (reason : AbortReason) :
    checked t x reason = .ok (.int t x) := ite_eq_left h

theorem bitCast_inverse (hw : t.width = u.width) (h : t.inRange x) :
    (bitCast (.int t x) (.int u)).bind (fun w => bitCast w (.int t)) = .ok (.int t x) := by
  simp only [bitCast, reinterpret, NumTy.width, hw, ↓reduceIte, Except.bind]
  rw [IntTy.reinterpret_twice hw h]

@[simp] theorem adapt_same (v : Value) : adapt v.ty v = v := by
  cases v <;> simp [adapt, Value.ty]

@[simp] theorem binary_int (op : BinaryOp) :
    binary op (.int t x) (.int t y) = binaryInt op t x y := by
  simp [binary]

theorem checked_valid (h : checked t x reason = .ok v) : v.valid := by
  obtain ⟨hx, rfl⟩ := checked_ok_iff.mp h
  exact hx

theorem floating_valid (f : FloatTy) (bits : Nat) : (floating f bits).valid :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem convert_valid {arg : Value} {dst : NumTy} (h : convert arg dst = .ok v) : v.valid := by
  cases arg <;> cases dst <;> simp only [convert] at h <;> try contradiction
  · exact checked_valid h
  · cases h; exact floating_valid _ _
  · split at h
    · exact checked_valid h
    · contradiction
  · cases h; exact floating_valid _ _

theorem reinterpret_valid {width bits : Nat} {dst : NumTy}
    (h : reinterpret width bits dst = .ok v) : v.valid := by
  unfold reinterpret at h
  split at h
  · cases dst <;> cases h
    · exact IntTy.fromBits_inRange _ _
    · exact floating_valid _ _
  · contradiction

theorem bitCast_valid {arg : Value} {dst : NumTy} (h : bitCast arg dst = .ok v) : v.valid := by
  cases arg <;> first | exact reinterpret_valid h | contradiction

theorem adapt_valid {dest : Ty} (h : v.valid) : (adapt dest v).valid := by
  unfold adapt
  split
  · split
    · assumption
    · split
      · exact IntTy.fromBits_inRange _ _
      · assumption
  · assumption

theorem unary_valid {op : UnaryOp} {arg : Value}
    (ha : arg.valid) (h : unary op arg = .ok v) : v.valid := by
  cases op <;> cases arg <;> simp only [unary, reduceCtorEq, Except.ok.injEq] at h
    <;> try contradiction
  all_goals first
    | subst v; exact True.intro
    | subst v; exact IntTy.decode_inRange _ _
    | subst v; exact floating_valid _ _
    | subst v; exact ha
    | split at h <;> first | exact checked_valid h | contradiction

theorem binaryInt_valid {op : BinaryOp} (h : binaryInt op t x y = .ok v) : v.valid := by
  cases op <;> simp only [binaryInt, divide, shift] at h
  all_goals repeat' first | split at h | contradiction
  all_goals first
    | exact checked_valid h
    | cases h; exact IntTy.decode_inRange _ _
    | cases h; exact True.intro

theorem binaryFloat_valid {op : BinaryOp} {f : FloatTy} {x y : Nat}
    (h : binaryFloat op f x y = .ok v) : v.valid := by
  cases op <;> simp only [binaryFloat] at h <;> first
    | contradiction
    | cases h; exact floating_valid _ _
    | cases h; exact True.intro

theorem binary_valid {op : BinaryOp} {left right : Value}
    (h : binary op left right = .ok v) : v.valid := by
  unfold binary at h
  split at h <;> try contradiction
  all_goals split at h <;> first | exact binaryInt_valid h | exact binaryFloat_valid h | contradiction

end Numeric
end SomeLang
