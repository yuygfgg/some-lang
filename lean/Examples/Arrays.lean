import SomeLang.Compiler
import SomeLang.Proof

/-!
Indexing uses the checked limits of the array or slice. The two valid
offsets select different cells. The proofs also cover larger indices.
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
  mir_vcg

theorem writePair_outside (x y i v : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hv : IntTy.i64.inRange v)
    (hi : IntTy.usize.inRange i) (outside : 2 ≤ i) :
    Aborts writePair [.int .i64 x, .int .i64 y, .int .usize i, .int .i64 v] .boundsFailure := by
  mir_vcg

theorem tailOrFirst_correct (x y z i : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hz : IntTy.i64.inRange z) (hi : IntTy.usize.inRange i) :
    Returns tailOrFirst [.int .i64 x, .int .i64 y, .int .i64 z, .int .usize i]
      (.int .i64 (if i = 0 then y else if i = 1 then z else x)) := by
  mir_vcg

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
  mir_vcg using [increment_correct]

-- Account for every valid pair, including overflow in the callee.
def incrementResult (x y : Int) : Outcome → Prop
  | .returned value [] => x < 9223372036854775807 ∧ value = updatedPair x y
  | .failed _ (.abort .arithmeticOverflow) => x = 9223372036854775807
  | _ => False

theorem incrementFirst_total (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Total incrementFirst [.int .i64 x, .int .i64 y] (incrementResult x y) := by
  mir_vcg using [increment_correct, increment_overflow]

-- The borrowed cell always contains the range cursor at the loop header.
def countingInto (n : Int) : Plan Int :=
  Plan.range countInto countInto.loop0
    (fun i => [.unique (.int .i64 i), .int .i64 n])
    (fun i => (i, n))
    (fun i => 0 ≤ i ∧ i ≤ max n 0)

theorem countInto_correct (x n : Int) (hx : IntTy.i64.inRange x) (hn : IntTy.i64.inRange n) :
    Returns countInto [.unique (.int .i64 x), .int .i64 n] .unit
      [.present (.int .i64 (max n 0))] := by
  mir_vcg (countingInto n)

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
  mir_vcg using [clear_two]

end SomeLang.Examples.Arrays
