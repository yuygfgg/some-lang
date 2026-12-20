import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Machine.ParseI64.Lemmas

/-!
Decimal parsing can produce a value or a recoverable error. Addition
after two successful parses can still abort on signed overflow.
-/

namespace SomeLang.Examples.Parse

open SomeLang SomeLang.Proof

-- parse.lang:1:1
-- fn parse_or(text: &[u8], fallback: i64) -> i64
some_lang parseOr from "parse.lang" function "parse_or"

-- parse.lang:8:1
-- fn sum_decimal(left: &[u8], right: &[u8]) -> Result<i64, ParseError>
some_lang sumDecimal from "parse.lang" function "sum_decimal"

theorem parseOr_correct (text : List UInt8) (fallback : Int)
    (valid : IntTy.i64.inRange fallback) :
    Returns parseOr [.bytes text, .int .i64 fallback]
      (.int .i64 ((ParseI64.parse text).getD fallback)) := by
  cases parsed : ParseI64.parse text <;> mir_vcg

theorem parseOr_success (text : List UInt8) (fallback n : Int)
    (valid : IntTy.i64.inRange fallback) (decimal : ParseI64.Represents text n) :
    Returns parseOr [.bytes text, .int .i64 fallback] (.int .i64 n) := by
  simpa [ParseI64.parse_eq_some_iff.mpr decimal] using parseOr_correct text fallback valid

theorem parseOr_fallback (text : List UInt8) (fallback : Int)
    (valid : IntTy.i64.inRange fallback) (invalid : ¬ ∃ n, ParseI64.Represents text n) :
    Returns parseOr [.bytes text, .int .i64 fallback] (.int .i64 fallback) := by
  simpa [ParseI64.parse_eq_none_iff.mpr invalid] using parseOr_correct text fallback valid

def success (n : Int) : Value :=
  .aggregate sumDecimal.resultLayout (some sumDecimal.tags.Result.Ok) (.present (.int .i64 n) .nil)

def invalid : Value :=
  .aggregate sumDecimal.resultLayout (some sumDecimal.tags.Result.Err)
    (.present (.aggregate sumDecimal.layouts.ParseError
      (some sumDecimal.tags.ParseError.Invalid) .nil) .nil)

/-- Classify outcomes using decimal spellings and mathematical addition.
Invalid input takes precedence over the checked addition. -/
def sumResult (left right : List UInt8) (out : Outcome) : Prop :=
  (∃ x, ParseI64.Represents left x ∧ ∃ y, ParseI64.Represents right y ∧
    if IntTy.i64.inRange (x + y) then out = .returned (success (x + y))
    else ∃ pc, out = .failed pc (.abort .arithmeticOverflow)) ∨
  (out = .returned invalid ∧
    ((¬ ∃ x, ParseI64.Represents left x) ∨ ¬ ∃ y, ParseI64.Represents right y))

attribute [local cbv_opaque] sumResult

theorem sumDecimal_total (left right : List UInt8) :
    Total sumDecimal [.bytes left, .bytes right] (sumResult left right) := by
  cases a : ParseI64.parse left <;> cases b : ParseI64.parse right <;>
    mir_vcg <;> simp_all [sumResult, ← ParseI64.parse_eq_some_iff, success, invalid] <;> decide

-- Specialize the total contract without executing the MIR again.
variable {left right : List UInt8} {x y : Int}

private theorem validSum (hx : ParseI64.Represents left x) (hy : ParseI64.Represents right y)
    (o : Outcome) :
    sumResult left right o ↔
      if IntTy.i64.inRange (x + y) then o = .returned (success (x + y))
      else ∃ pc, o = .failed pc (.abort .arithmeticOverflow) := by
  simp [sumResult, ← ParseI64.parse_eq_some_iff, ParseI64.parse_eq_some_iff.mpr hx,
    ParseI64.parse_eq_some_iff.mpr hy]

theorem sumDecimal_success (hx : ParseI64.Represents left x) (hy : ParseI64.Represents right y)
    (fits : IntTy.i64.inRange (x + y)) :
    Returns sumDecimal [.bytes left, .bytes right] (success (x + y)) := by
  refine (sumDecimal_total left right).mono ?_
  intro o result
  have allowed := (validSum hx hy o).mp result
  rwa [ite_eq_left fits] at allowed

theorem sumDecimal_overflow (hx : ParseI64.Represents left x) (hy : ParseI64.Represents right y)
    (large : ¬ IntTy.i64.inRange (x + y)) :
    Aborts sumDecimal [.bytes left, .bytes right] .arithmeticOverflow := by
  refine (sumDecimal_total left right).mono ?_
  intro o result
  have allowed := (validSum hx hy o).mp result
  rw [ite_eq_right large] at allowed
  obtain ⟨pc, rfl⟩ := allowed
  rfl

theorem sumDecimal_invalid
    (bad : (¬ ∃ x, ParseI64.Represents left x) ∨ ¬ ∃ y, ParseI64.Represents right y) :
    Returns sumDecimal [.bytes left, .bytes right] invalid := by
  refine (sumDecimal_total left right).mono ?_
  intro o result
  grind [sumResult]

end SomeLang.Examples.Parse
