import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.ParseI64.Lemmas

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

def success (n : Int) : Value :=
  .aggregate sumDecimal.resultLayout (some sumDecimal.tags.Result.Ok) (.present (.int .i64 n) .nil)

def invalid : Value :=
  .aggregate sumDecimal.resultLayout (some sumDecimal.tags.Result.Err)
    (.present (.aggregate sumDecimal.layouts.ParseError
      (some sumDecimal.tags.ParseError.Invalid) .nil) .nil)

theorem fallback (n : Int) (valid : IntTy.i64.inRange n) :
    Returns parseOr [.bytes [], .int .i64 n] (.int .i64 n) := by
  mir_vcg

theorem signedSum : Returns sumDecimal [.bytes [45, 50], .bytes [43, 55]] (success 5) := by
  exact ⟨256, by decide +kernel⟩

-- The first invalid spelling propagates its error through the result type.
theorem invalidSum : Returns sumDecimal [.bytes [], .bytes [49]] invalid := by
  exact ⟨256, by decide +kernel⟩

end SomeLang.Examples.Parse
