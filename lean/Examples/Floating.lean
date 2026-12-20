import SomeLang.Compiler
import SomeLang.Float.Arithmetic
import SomeLang.Numeric.Lemmas
import SomeLang.Proof

/-! Bit-preserving operations and a lossless numeric conversion. -/

namespace SomeLang.Examples.Floating
open SomeLang.Proof

-- floating.lang:1:1
-- fn raw(x: f64) -> u64
some_lang raw from "floating.lang" function "raw"

-- floating.lang:19:1
-- fn negate_twice(x: f64) -> f64
some_lang negateTwice from "floating.lang" function "negate_twice"

-- floating.lang:17:1
-- fn restore_i16(x: i16) -> i16
some_lang restore from "floating.lang" function "restore_i16"

-- floating.lang:9:1
-- fn truncate(x: f64) -> i64
some_lang truncate from "floating.lang" function "truncate"

-- floating.lang:21:1
-- fn widen_then_narrow(x: f32) -> f32
some_lang widen from "floating.lang" function "widen_then_narrow"

-- floating.lang:15:1
-- fn quotient_f64(x: f64, y: f64) -> f64
some_lang quotient from "floating.lang" function "quotient_f64"

attribute [local cbv_opaque] FloatTy.ofInt FloatTy.trunc? FloatTy.neg FloatTy.toBits FloatTy.cast
attribute [local cbv_opaque] FloatTy.div

theorem raw_correct (bits : Nat) (valid : bits < 2 ^ 64) :
    Returns raw [.float .f64 bits] (.int .u64 bits) := by
  mir_vcg
  · exact valid
  · change (↑(BitVec.ofNat 64 bits).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid]

theorem negate_twice (bits : Nat) (valid : bits < 2 ^ 64) :
    Returns negateTwice [.float .f64 bits] (.float .f64 bits) := by
  mir_vcg
  · exact valid
  · simp only [FloatTy.toBits_of_lt (FloatTy.f64.neg_lt _)]
    exact FloatTy.neg_neg (t := .f64) valid

theorem restore_correct (x : Int) (valid : IntTy.i16.inRange x) :
    Returns restore [.int .i16 x] (.int .i16 x) := by
  have exactCast : FloatTy.f32.trunc? (FloatTy.f32.toBits (FloatTy.f32.ofInt x)) = some x := by
    rw [FloatTy.toBits_of_lt (FloatTy.f32.ofInt_lt x)]
    apply FloatTy.trunc?_ofInt
    change x.natAbs < 16777216
    simp at valid
    omega
  mir_vcg

theorem nonfinite_aborts (bits : Nat) (valid : bits < 2 ^ 64)
    (special : FloatTy.f64.isNaN bits ∨ FloatTy.f64.isInf bits) :
    Aborts truncate [.float .f64 bits] .conversionFailure := by
  have rejected : FloatTy.f64.trunc? bits = none := by
    rcases special with nan | inf
    · exact FloatTy.trunc?_isNaN nan
    · exact FloatTy.trunc?_isInf inf
  mir_vcg
  exact valid

theorem divide_self (bits : Nat) (valid : bits < 2 ^ 64)
    (finite : FloatTy.f64.magnitude bits < FloatTy.f64.infinity)
    (nonzero : FloatTy.f64.isZero bits = false) :
    Returns quotient [.float .f64 bits, .float .f64 bits] (.float .f64 0x3ff0000000000000) := by
  mir_vcg
  · exact valid
  · rw [FloatTy.div_self finite nonzero]
    rfl

-- This includes signed zero, infinity and every subnormal value.
theorem widen_then_narrow (bits : Nat) (valid : bits < 2 ^ 32)
    (ordered : FloatTy.f32.isNaN bits = false) :
    Returns widen [.float .f32 bits] (.float .f32 bits) := by
  mir_vcg
  · exact valid
  · rw [FloatTy.toBits_of_lt (FloatTy.cast_lt (t := .f32) .f64 valid),
        FloatTy.cast_f32_f64_f32 valid ordered, FloatTy.toBits_of_lt (t := .f32) valid]

end SomeLang.Examples.Floating
