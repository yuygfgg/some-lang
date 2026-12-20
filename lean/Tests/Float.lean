import SomeLang.Float

/-! Bit patterns at rounding boundaries. The kernel reduces these examples. -/

open SomeLang

namespace FloatTests

-- The smallest subnormal, half of it and one and a half times it.
example : FloatTy.f32.round false 1 1 (-149) = 1 := by decide
example : FloatTy.f32.round false 1 1 (-150) = 0 := by decide
example : FloatTy.f32.round false 3 1 (-150) = 2 := by decide
example : FloatTy.f64.round true 1 1 (-1075) = 0x8000000000000000 := by decide
example : FloatTy.f64.round false 3 1 (-1075) = 2 := by decide

-- A carry advances the exponent and can produce infinity.
example : FloatTy.f32.add 0x007fffff 1 = 0x00800000 := by decide
example : FloatTy.f64.add 0x000fffffffffffff 1 = 0x0010000000000000 := by decide
example : FloatTy.f32.mul 0x7f7fffff 0x40000000 = 0x7f800000 := by decide
example : FloatTy.f64.cast .f32 0x7fefffffffffffff = 0x7f800000 := by decide

-- Sign, exceptional inputs and unordered comparisons.
example : FloatTy.f32.add 0x80000000 0x80000000 = 0x80000000 := by decide
example : FloatTy.f32.add 0xbf800000 0xbf800000 true = 0 := by decide
example : FloatTy.f32.div 0x3f800000 0x80000000 = 0xff800000 := by decide
example : FloatTy.f64.div 0x3ff0000000000000 0x4008000000000000 =
    0x3fd5555555555555 := by decide
example : FloatTy.f32.compare? 0x80000000 0 = some .eq := by decide
example : FloatTy.f32.compare? 0x7fc00017 0x7fc00017 = none := by decide
example : FloatTy.f64.isNaN (FloatTy.f64.div 0 0) = true := by decide
example : FloatTy.f32.trunc? 0x7f800000 = none := by decide

-- Integer precision boundaries and a narrowing halfway case.
example : FloatTy.f32.ofInt 16777217 = 0x4b800000 := by decide
example : FloatTy.f32.ofInt 16777219 = 0x4b800002 := by decide
example : FloatTy.f64.ofInt 9007199254740993 = 0x4340000000000000 := by decide
example : FloatTy.f64.cast .f32 0x3ff0000010000000 = 0x3f800000 := by decide
example : FloatTy.f64.cast .f32 0x3ff0000010000001 = 0x3f800001 := by decide

end FloatTests
