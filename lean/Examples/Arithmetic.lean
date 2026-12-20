import SomeLang.Compiler
import SomeLang.Numeric.Lemmas
import SomeLang.Proof

/-! Prove the return value or the precise abort category of checked arithmetic. -/

namespace SomeLang.Examples.Arithmetic
open SomeLang.Proof

-- arithmetic.lang:1:1
-- fn narrow(x: i64) -> u8
some_lang narrow from "arithmetic.lang" function "narrow"

-- arithmetic.lang:3:1
-- fn restore_bits(x: i8) -> i8
some_lang restoreBits from "arithmetic.lang" function "restore_bits"

-- arithmetic.lang:8:1
-- fn quotient(x: i8, y: i8) -> i8
some_lang quotient from "arithmetic.lang" function "quotient"

-- arithmetic.lang:9:1
-- fn residue(x: i8, y: i8) -> i8
some_lang residue from "arithmetic.lang" function "residue"

-- arithmetic.lang:10:1
-- fn shift_left(x: i8, count: i8) -> i8
some_lang shiftLeft from "arithmetic.lang" function "shift_left"

-- arithmetic.lang:11:1
-- fn shift_right(x: i8, count: i8) -> i8
some_lang shiftRight from "arithmetic.lang" function "shift_right"

theorem narrow_ok (x : Int) (h : IntTy.u8.inRange x) :
    Returns narrow [.int .i64 x] (.int .u8 x) := by mir_vcg

theorem narrow_out_of_range (x : Int) (hx : IntTy.i64.inRange x) (h : ¬IntTy.u8.inRange x) :
    Aborts narrow [.int .i64 x] .conversionFailure := by mir_vcg

/-- Reinterpreting all eight bits twice recovers even a negative input. -/
theorem restoreBits_correct (x : Int) (hx : IntTy.i8.inRange x) :
    Returns restoreBits [.int .i8 x] (.int .i8 x) := by
  mir_vcg
  exact IntTy.reinterpret_twice (t := .i8) (u := .u8) rfl hx

/-- Division and remainder reject exactly the same two exceptional cases. -/
theorem division_failure (x y : Int) (hx : IntTy.i8.inRange x) (hy : IntTy.i8.inRange y)
    (invalid : y = 0 ∨ (x = -128 ∧ y = -1)) :
    let reason := if y = 0 then AbortReason.divisionByZero else .arithmeticOverflow
    Aborts quotient [.int .i8 x, .int .i8 y] reason ∧
    Aborts residue [.int .i8 x, .int .i8 y] reason := by
  constructor <;> mir_vcg

theorem quotient_correct (x y : Int) (hx : IntTy.i8.inRange x) (hy : IntTy.i8.inRange y)
    (nonzero : y ≠ 0) (safe : x ≠ -128 ∨ y ≠ -1) :
    Returns quotient [.int .i8 x, .int .i8 y] (.int .i8 (x.tdiv y)) := by
  have fits := IntTy.inRange_tdiv hx hy safe
  mir_vcg

theorem residue_correct (x y : Int) (hx : IntTy.i8.inRange x) (hy : IntTy.i8.inRange y)
    (nonzero : y ≠ 0) (safe : x ≠ -128 ∨ y ≠ -1) :
    Returns residue [.int .i8 x, .int .i8 y] (.int .i8 (x.tmod y)) := by
  have fits := IntTy.inRange_tmod hx hy
  mir_vcg

theorem reconstruct_dividend (x y : Int) (hx : IntTy.i8.inRange x) (hy : IntTy.i8.inRange y)
    (nonzero : y ≠ 0) (safe : x ≠ -128 ∨ y ≠ -1) :
    ∃ q r, Returns quotient [.int .i8 x, .int .i8 y] (.int .i8 q) ∧
      Returns residue [.int .i8 x, .int .i8 y] (.int .i8 r) ∧ q * y + r = x :=
  ⟨_, _, quotient_correct x y hx hy nonzero safe,
    residue_correct x y hx hy nonzero safe, Int.tdiv_mul_add_tmod x y⟩

theorem invalid_shift (x count : Int) (hx : IntTy.i8.inRange x) (hc : IntTy.i8.inRange count)
    (bad : count < 0 ∨ 8 ≤ count) :
    Aborts shiftLeft [.int .i8 x, .int .i8 count] .invalidShift ∧
    Aborts shiftRight [.int .i8 x, .int .i8 count] .invalidShift := by
  constructor <;> mir_vcg

theorem shiftRight_correct (x count : Int) (hx : IntTy.i8.inRange x)
    (valid : 0 ≤ count ∧ count < 8) :
    Returns shiftRight [.int .i8 x, .int .i8 count] (.int .i8 (x >>> count.toNat)) := by
  have fits : IntTy.i8.inRange (x.shiftRight count.toNat) := IntTy.inRange_shr hx count.toNat
  mir_vcg

theorem shiftLeft_correct (x count : Int) (hx : IntTy.i8.inRange x)
    (valid : 0 ≤ count ∧ count < 8) (fits : IntTy.i8.inRange (x.shiftLeft count.toNat)) :
    Returns shiftLeft [.int .i8 x, .int .i8 count] (.int .i8 (x <<< count.toNat)) := by
  mir_vcg

theorem shiftLeft_overflow (x count : Int) (hx : IntTy.i8.inRange x)
    (valid : 0 ≤ count ∧ count < 8) (big : ¬IntTy.i8.inRange (x.shiftLeft count.toNat)) :
    Aborts shiftLeft [.int .i8 x, .int .i8 count] .arithmeticOverflow := by mir_vcg

end SomeLang.Examples.Arithmetic
