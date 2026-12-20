import SomeLang.Compiler
import SomeLang.Proof

/-!
The callback runs twice. The first result becomes the second argument.
The counter also writes its environment back between the two calls.
-/

namespace SomeLang.Examples.Closures
open SomeLang.Proof

-- closures.lang:6:1
-- fn offset(n: i64, bias: i64) -> i64
some_lang offset from "closures.lang" function "offset"

-- closures.lang:11:1
-- fn counter(start: i64) -> i64
some_lang counter from "closures.lang" function "counter"

-- closures.lang:34:1
-- fn adjusted(n: i64, bias: i64, subtract: bool, enabled: bool) -> i64
some_lang adjusted from "closures.lang" function "adjusted"

/-- A result outside the signed range must cause an arithmetic abort.
Both additions or both subtractions move in the same direction. -/
def checkedResult (expected : Int) : Outcome → Prop
  | .returned v [] => IntTy.i64.inRange expected ∧ v = .int .i64 expected
  | .failed _ (.abort .arithmeticOverflow) => ¬IntTy.i64.inRange expected
  | _ => False

theorem offset_total (n bias : Int) (hn : IntTy.i64.inRange n) (hb : IntTy.i64.inRange bias) :
    Total offset [.int .i64 n, .int .i64 bias] (checkedResult (n + bias + bias)) := by
  mir_vcg

-- The compiler supplies the environment layout and tag separately from
-- the function number. The exclusive argument carries the updated counter.
def counterCell (x : Int) : Value :=
  .aggregate counter.functions.closure0.layout (some counter.functions.closure0.tag)
    (.present (.int .i64 x) .nil)

theorem next_correct (x : Int) (hx : IntTy.i64.inRange x) (room : IntTy.i64.inRange (x + 1)) :
    Returns {counter with entry := counter.functions.closure0} [.unique (counterCell x)]
      (.int .i64 (x + 1)) [.present (counterCell (x + 1))] := by
  unfold counterCell
  mir_vcg

theorem next_overflow (x : Int) (hx : IntTy.i64.inRange x) (full : ¬IntTy.i64.inRange (x + 1)) :
    Aborts {counter with entry := counter.functions.closure0} [.unique (counterCell x)]
      .arithmeticOverflow := by
  unfold counterCell
  mir_vcg

theorem counter_total (start : Int) (hs : IntTy.i64.inRange start) :
    Total counter [.int .i64 start] (checkedResult (start + 2)) := by
  mir_vcg using [next_correct, next_overflow]

-- A named function captures nothing. The other two implementations have
-- identical signatures and capture one integer each.
def adjustedValue (n bias : Int) (subtract enabled : Bool) : Int :=
  if !enabled then n else if subtract then n - bias - bias else n + bias + bias

theorem adjusted_total (n bias : Int) (subtract enabled : Bool)
    (hn : IntTy.i64.inRange n) (hb : IntTy.i64.inRange bias) :
    Total adjusted [.int .i64 n, .int .i64 bias, .bool subtract, .bool enabled]
      (checkedResult (adjustedValue n bias subtract enabled)) := by
  mir_vcg

end SomeLang.Examples.Closures
