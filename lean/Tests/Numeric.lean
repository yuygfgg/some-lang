import SomeLang.Numeric.Lemmas

/-! Scalar boundary cases from `tests/numeric.rs`, checked by kernel reduction. -/

namespace SomeLang.Tests.Numeric
open SomeLang.Numeric

example (t : IntTy) :
    binary .add (.int t t.maxValue) (.int t 1) = .error (.abort .arithmeticOverflow) := by
  cases t <;> rfl

example (t : IntTy) :
    binary .sub (.int t t.minValue) (.int t 1) = .error (.abort .arithmeticOverflow) := by
  cases t <;> rfl

example : binary .mul (.int .u64 4294967296) (.int .u64 4294967296)
    = .error (.abort .arithmeticOverflow) := rfl

example : binary .div (.int .i64 (-7)) (.int .i64 2) = .ok (.int .i64 (-3)) := rfl
example : binary .remainder (.int .i64 (-7)) (.int .i64 2) = .ok (.int .i64 (-1)) := rfl
example : binary .div (.int .i32 7) (.int .i32 (-2)) = .ok (.int .i32 (-3)) := rfl
example : binary .remainder (.int .i32 7) (.int .i32 (-2)) = .ok (.int .i32 1) := rfl
example : binary .div (.int .u8 1) (.int .u8 0) = .error (.abort .divisionByZero) := rfl
example : binary .remainder (.int .i16 1) (.int .i16 0) = .error (.abort .divisionByZero) := rfl
example : binary .div (.int .i8 (-128)) (.int .i8 (-1))
    = .error (.abort .arithmeticOverflow) := rfl
example : binary .remainder (.int .i8 (-128)) (.int .i8 (-1))
    = .error (.abort .arithmeticOverflow) := rfl

example : unary .neg (.int .i16 (-32768)) = .error (.abort .arithmeticOverflow) := rfl
example : unary .neg (.int .i8 (-127)) = .ok (.int .i8 127) := rfl
example : unary .neg (.int .u8 1) = .error .typeMismatch := rfl
example : unary .plus (.int .u64 42) = .ok (.int .u64 42) := rfl
example : unary .not (.bool false) = .ok (.bool true) := rfl
example : unary .not (.int .i8 0) = .error .typeMismatch := rfl
example : unary .bitNot (.int .u8 0) = .ok (.int .u8 255) := rfl
example : unary .bitNot (.int .i8 0) = .ok (.int .i8 (-1)) := rfl
example : binary .bitAnd (.int .i8 (-3)) (.int .i8 7) = .ok (.int .i8 5) := rfl
example : binary .bitOr (.int .u8 128) (.int .u8 3) = .ok (.int .u8 131) := rfl
example : binary .bitXor (.int .i8 (-1)) (.int .i8 1) = .ok (.int .i8 (-2)) := rfl

example : binary .shl (.int .i8 1) (.int .i8 7) = .error (.abort .arithmeticOverflow) := rfl
example : binary .shl (.int .i8 (-1)) (.int .i8 7) = .ok (.int .i8 (-128)) := rfl
example : binary .shl (.int .u8 1) (.int .u8 7) = .ok (.int .u8 128) := rfl
example : binary .shl (.int .u8 0) (.int .u8 8) = .error (.abort .invalidShift) := rfl
example : binary .shr (.int .i8 (-7)) (.int .i8 1) = .ok (.int .i8 (-4)) := rfl
example : binary .shr (.int .i8 1) (.int .i8 (-1)) = .error (.abort .invalidShift) := rfl
example : binary .shr (.int .u8 128) (.int .u8 1) = .ok (.int .u8 64) := rfl

example : convert (.int .i8 (-1)) (.int .u8) = .error (.abort .conversionFailure) := rfl
example : convert (.int .u8 255) (.int .i8) = .error (.abort .conversionFailure) := rfl
example : convert (.int .i64 (-1)) (.int .i32) = .ok (.int .i32 (-1)) := rfl
example : convert (.bool true) (.int .u8) = .error .typeMismatch := rfl
example : bitCast (.int .i8 (-1)) (.int .u8) = .ok (.int .u8 255) := rfl
example : bitCast (.int .u8 255) (.int .i8) = .ok (.int .i8 (-1)) := rfl
example : bitCast (.int .i8 0) (.int .i16) = .error .typeMismatch := rfl
example : adapt (.int .usize) (.int .i64 (-1)) = .int .usize 18446744073709551615 := rfl
example : adapt (.int .i8) (.int .i64 1000) = .int .i64 1000 := rfl

example : binary .gt (.int .u64 18446744073709551615) (.int .u64 0) = .ok (.bool true) := rfl
example : binary .lt (.int .i8 (-1)) (.int .i8 0) = .ok (.bool true) := rfl
example : binary .le (.int .i16 0) (.int .i16 0) = .ok (.bool true) := rfl
example : binary .ge (.int .i16 0) (.int .i16 0) = .ok (.bool true) := rfl
example : binary .eq (.int .i8 1) (.int .u8 1) = .error .typeMismatch := rfl
example : binary .eq (.bool true) (.bool false) = .error .typeMismatch := rfl
example : binary .ne (.int .usize 0) (.int .usize 1) = .ok (.bool true) := rfl

example (x : Int) (hx : IntTy.i64.inRange x) (h : x < 9223372036854775807) :
    binary .add (.int .i64 x) (.int .i64 1) = .ok (.int .i64 (x + 1)) := by
  simp [binaryInt] at *
  omega

end SomeLang.Tests.Numeric
