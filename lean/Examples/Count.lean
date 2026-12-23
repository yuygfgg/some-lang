import SomeLang.Compiler
import SomeLang.Proof

/-! Check loop and recursion examples from the actual runtime entry. -/

namespace SomeLang.Examples.Count

open Lean SomeLang.Proof

-- count.lang:1:1
-- fn count(n: i64) -> i64
some_lang count from "count.lang" function "count"

-- count.lang:9:1
-- fn count_twice(n: i64) -> i64
some_lang countTwice from "count.lang" function "count_twice"

-- count.lang:14:1
-- fn drain(n: i64) -> i64
some_lang drain from "count.lang" function "drain"

-- count.lang:22:1
-- fn recursive(n: i64) -> i64
some_lang recursive from "count.lang" function "recursive"

-- count.lang:27:1
-- fn nested(n: i64) -> i64
some_lang nested from "count.lang" function "nested"

-- The independent proof checks the loop assertion for every i64 input.
some_lang checkedCount from "../Tests/assertions/loop.lang" function "count"

-- The return value also supplies a bound for the termination proof.
@[some_contract] theorem count_correct (n : Int) (valid : IntTy.i64.inRange n) :
    Returns count [.int .i64 n] (.int .i64 (max n 0)) := by
  some_auto

-- The assertion requires every visit to succeed. It does not require
-- the entire execution to terminate.
@[some_contract] theorem Marked.all_inputs : Runtime.AssertionHolds checkedCount 0 := by
  some_auto

-- The body does not change a negative counter.
theorem drain_nonnegative (n : Int) (valid : IntTy.i64.inRange n) (nonnegative : 0 ≤ n) :
    Returns drain [.int .i64 n] (.int .i64 0) := by
  some_auto

theorem drain_zero : Returns drain [.int .i64 0] (.int .i64 0) := by
  mir_vcg

-- Check both the base case and a recursive call. A negative input to
-- drain still runs after the same number of steps.
run_cmd do
  for n in [-3, 0, 1, 2, (4 : Int)] do
    for p in [count, countTwice, recursive, nested] do
      let result := execute p [.int .i64 n] 1024
      unless result == .stopped (.returned (.int .i64 (max n 0))) do
        throwError "unexpected counter result {repr result}"
    let result := execute drain [.int .i64 n] 1024
    if n < 0 then
      unless result matches .running _ do throwError "negative counter stopped"
    else
      unless result == .stopped (.returned (.int .i64 0)) do throwError "counter failed"

end SomeLang.Examples.Count
