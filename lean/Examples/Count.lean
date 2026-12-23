import SomeLang.Compiler
import Examples.Checkpoint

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

-- Start with the layout of the zero-input run. Fill in the two locals
-- and compute the loop condition. The entry and iteration lemmas below
-- establish equality of the entire runtime state at this checkpoint.
private def checkpoint (p : Program) (setup limit cursor : Nat) (n i : Int) : Runtime.State := Id.run do
  let .running base := Runtime.execute p [.int .i64 0] setup | return default
  let s := Checkpoint.setInt (Checkpoint.setInt base limit .i64 n) cursor .i64 i
  let .running atBranch := Runtime.run 6 (.running s) | return default
  return atBranch

private def header (n i : Int) : Runtime.Status :=
  .running (checkpoint count 16 count.locals.n count.locals.i n i)

private theorem entry (n : Int) (valid : IntTy.i64.inRange n) :
    Runtime.execute count [.int .i64 n] 22 = header n 0 := by mir_step

private theorem advance (n i : Int) (valid : IntTy.i64.inRange n) (nonneg : 0 ≤ i) (more : i < n) :
    Runtime.run 16 (header n i) = header n (i + 1) := by mir_step

private theorem exit (n i : Int) (done : n ≤ i) :
    (Runtime.run 10 (header n i)).observe = .stopped (.returned (.int .i64 i)) := by mir_step

private theorem finish (n i : Int) (valid : IntTy.i64.inRange n)
    (nonneg : 0 ≤ i) (upper : i ≤ max n 0) :
    ∃ k, (Runtime.run k (header n i)).observe = .stopped (.returned (.int .i64 (max n 0))) := by
  by_cases more : i < n
  · obtain ⟨k, ih⟩ := finish n (i + 1) valid (by omega) (by omega)
    exact ⟨16 + k, by rw [Runtime.run_add, advance n i valid nonneg more, ih]⟩
  · have endAt : i = max n 0 := by omega
    exact ⟨10, by rw [exit n i (by omega), endAt]⟩
termination_by (n - i).toNat
decreasing_by omega

@[some_contract] theorem count_correct (n : Int) (valid : IntTy.i64.inRange n) :
    Returns count [.int .i64 n] (.int .i64 (max n 0)) := by
  obtain ⟨k, hk⟩ := finish n 0 valid (by omega) (by omega)
  have reached := entry n valid
  unfold Runtime.execute at reached
  exact ⟨22 + k, by rw [SomeLang.execute, Runtime.execute, Runtime.run_add, reached, hk]⟩

namespace Marked
open Runtime.Assertion

private def header (n i : Int) : Runtime.State :=
  checkpoint checkedCount 24 checkedCount.locals.n checkedCount.locals.i n i

private theorem entry (n : Int) (valid : IntTy.i64.inRange n) :
    fromEntry checkedCount 0 0 {} 30 [.int .i64 n] = some ([], header n 0) := by mir_step

private theorem advance (n i : Int) (valid : IntTy.i64.inRange n) (nonneg : 0 ≤ i) (more : i < n) :
    approach 0 0 35 [] (header n i) = some ([], header n (i + 1)) := by mir_step

private theorem exit (n i : Int) (done : n ≤ i) :
    scan 0 0 10 [] (.running (header n i)) = none := by mir_step

private theorem checks (n i : Int) (valid : IntTy.i64.inRange n) (nonneg : 0 ≤ i) :
    Continuation 0 0 [] (header n i) := by
  by_cases more : i < n
  · exact .ofApproach (advance n i valid nonneg more) (checks n (i + 1) valid (by omega))
  · exact .ofScan (exit n i (by omega))
termination_by (n - i).toNat
decreasing_by omega

@[some_contract] theorem all_inputs : Runtime.AssertionHolds checkedCount 0 := by
  refine ofInputs ?_ (by rfl)
  intro n valid
  exact Visits.fromEntry (entry n valid) (checks n 0 valid (by omega))

end Marked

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
