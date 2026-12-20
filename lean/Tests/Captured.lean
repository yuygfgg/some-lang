import SomeLang.Compiler

/-! Check the values that closures retain between calls. -/

namespace CapturedTests
open Lean SomeLang

some_lang sample from "programs/captured.lang" function "main"
some_lang consumeBox from "programs/captured.lang" function "consume_box"
some_lang tickBox from "programs/captured.lang" function "tick_box"
some_lang growRows from "programs/captured.lang" function "grow_rows"
some_lang viewRow from "programs/captured.lang" function "view_row"
some_lang mixed from "programs/captured.lang" function "mixed"

#guard execute sample [] 10000 == .stopped (.returned .unit)

run_cmd do
  for (program, args, expected) in [
      (consumeBox, [(-17 : Int)], -17),
      (tickBox, [40], 42),
      (growRows, [12, 13], 28),
      (growRows, [-3, 2], 2),
      (viewRow, [17], 19),
      (mixed, [7, -3], 3)] do
    let result := execute program (args.map (Value.int .i64)) 10000
    unless result == .stopped (.returned (.int .i64 expected)) do
      throwError "expected {expected} for {args}, got {repr result}"
  -- The first call reaches the largest i64. The second sees that update.
  let failed := execute tickBox [.int .i64 (2^63 - 2)] 10000
  let .stopped (.failed point (.abort .arithmeticOverflow)) := failed
    | throwError "the second invocation did not overflow {repr failed}"
  if point.body == 0 then throwError "overflow was attributed to the caller"

end CapturedTests
