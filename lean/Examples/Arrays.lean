import SomeLang.Compiler
import SomeLang.Proof

/-!
Indexing uses the checked limits of the array or slice. The proofs cover
both valid positions and the first position past the end.
-/

namespace SomeLang.Examples.Arrays

open SomeLang.Proof

-- arrays.lang:1:1
-- fn write_pair(first: i64, second: i64, i: usize, value: i64) -> i64
some_lang writePair from "arrays.lang" function "write_pair"

-- arrays.lang:7:1
-- fn tail_or_first(first: i64, second: i64, third: i64, i: usize) -> i64
some_lang tailOrFirst from "arrays.lang" function "tail_or_first"

-- arrays.lang:13:1
-- fn increment(slot: &mut i64) -> void
some_lang increment from "arrays.lang" function "increment"

-- arrays.lang:17:1
-- fn increment_first(first: i64, second: i64) -> [i64; 2]
some_lang incrementFirst from "arrays.lang" function "increment_first"

-- arrays.lang:23:1
-- fn count_into(slot: &mut i64, n: i64) -> void
some_lang countInto from "arrays.lang" function "count_into"

-- arrays.lang:32:1
-- fn clear_middle(x: i64, y: i64, z: i64) -> [i64; 3]
some_lang clearMiddle from "arrays.lang" function "clear_middle"

theorem writePair_correct (x y i v : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hv : IntTy.i64.inRange v) (hi : 0 ≤ i ∧ i < 2) :
    Returns writePair [.int .i64 x, .int .i64 y, .int .usize i, .int .i64 v]
      (.int .i64 (if i = 0 then v else x)) := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> mir_vcg

theorem writePair_past_end (x y v : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hv : IntTy.i64.inRange v) :
    Aborts writePair [.int .i64 x, .int .i64 y, .int .usize 2, .int .i64 v] .boundsFailure := by
  mir_vcg

theorem tailOrFirst_correct (x y z i : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hz : IntTy.i64.inRange z) (hi : 0 ≤ i ∧ i ≤ 2) :
    Returns tailOrFirst [.int .i64 x, .int .i64 y, .int .i64 z, .int .usize i]
      (.int .i64 (if i = 0 then y else if i = 1 then z else x)) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> mir_vcg

-- The callee returns unit. Its exclusive argument carries the new value.
theorem increment_correct (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807)
    (layouts : List Layout := increment.layouts) :
    Returns {increment with layouts}
      [.unique (.int .i64 x)] .unit [.present (.int .i64 (x + 1))] := by
  mir_vcg

theorem increment_overflow (x : Int) (full : x = 9223372036854775807)
    (layouts : List Layout := increment.layouts) :
    Aborts {increment with layouts}
      [.unique (.int .i64 x)] .arithmeticOverflow := by
  mir_vcg

def updatedPair (x y : Int) : Value :=
  .aggregate incrementFirst.resultLayout none (.ofList [.int .i64 (x + 1), .int .i64 y])

-- The caller writes the update back to the borrowed cell alone.
theorem incrementFirst_correct (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y)
    (room : x < 9223372036854775807) :
    Returns incrementFirst [.int .i64 x, .int .i64 y] (updatedPair x y) := by
  mir_vcg

-- Account for every valid pair, including overflow in the callee.
def incrementResult (x y : Int) : Outcome → Prop
  | .returned value [] => x < 9223372036854775807 ∧ value = updatedPair x y
  | .failed _ (.abort .arithmeticOverflow) => x = 9223372036854775807
  | _ => False

theorem incrementFirst_total (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Total incrementFirst [.int .i64 x, .int .i64 y] (incrementResult x y) := by
  mir_vcg <;> simp [incrementResult, updatedPair, incrementFirst.resultLayout, Fields.ofList] <;> omega

theorem countInto_three :
    Returns countInto [.unique (.int .i64 21), .int .i64 3] .unit
      [.present (.int .i64 3)] := by mir_vcg

-- A callee sees just the borrowed portion. It must also handle an empty slice.
theorem clear_empty :
    Returns {clearMiddle with entry := clearMiddle.functions.clear_first}
      [.uniqueSlice (.int .i64) .nil] .unit [.present (.buffer (.int .i64) .nil)] := by
  mir_vcg

theorem clear_two (y z : Int) (hy : IntTy.i64.inRange y) (hz : IntTy.i64.inRange z) :
    Returns {clearMiddle with entry := clearMiddle.functions.clear_first}
      [.uniqueSlice (.int .i64) (.ofList [.int .i64 y, .int .i64 z])] .unit
      [.present (.buffer (.int .i64) (.ofList [.int .i64 0, .int .i64 z]))] := by
  mir_vcg

theorem clearMiddle_correct (x y z : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hz : IntTy.i64.inRange z) :
    Returns clearMiddle [.int .i64 x, .int .i64 y, .int .i64 z]
      (.aggregate clearMiddle.resultLayout none (.ofList [.int .i64 x, .int .i64 0, .int .i64 z])) := by
  mir_vcg

-- Test a large unsigned offset and both outcomes of the range loop.
open Lean in
run_cmd do
  let last := Value.int .usize (2^64 - 1)
  let write := (Runtime.execute writePair [.int .i64 3, .int .i64 5, last, .int .i64 9] 256).observe
  let .stopped (.failed _ (.abort .boundsFailure)) := write
    | throwError "a write at the largest offset did not abort"
  let read := (Runtime.execute tailOrFirst [.int .i64 3, .int .i64 5, .int .i64 7, last] 256).observe
  unless read == .stopped (.returned (.int .i64 3)) do
    throwError "the tail lookup did not select the fallback"
  for n in [(-1 : Int), 0, 7] do
    let args := [Value.unique (.int .i64 21), .int .i64 n]
    let actual := (Runtime.execute countInto args 256).observe
    unless actual == .stopped (.returned .unit [.present (.int .i64 (max n 0))]) do
      throwError "count_into failed for {n} with {repr actual}"

end SomeLang.Examples.Arrays
