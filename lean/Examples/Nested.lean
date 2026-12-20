import SomeLang.Compiler
import SomeLang.Proof

/-! Nested allocations can move independently of the handle that owns them. -/

namespace SomeLang.Examples.Nested
open SomeLang.Proof

-- nested.lang:5:1
-- fn second_row(n: i64) -> i64
some_lang secondRow from "nested.lang" function "second_row"

-- nested.lang:14:1
-- fn deep_value(n: i64) -> i64
some_lang deepValue from "nested.lang" function "deep_value"

-- nested.lang:20:1
-- fn take_last(n: i64) -> i64
some_lang takeLast from "nested.lang" function "take_last"

-- nested.lang:29:1
-- fn grow_row(n: i64) -> i64
some_lang growRow from "nested.lang" function "grow_row"

-- nested.lang:35:1
-- fn clear_row(n: i64) -> i64
some_lang clearRow from "nested.lang" function "clear_row"

-- nested.lang:41:1
-- fn move_table(n: i64) -> i64
some_lang moveTable from "nested.lang" function "move_table"

-- nested.lang:50:1
-- fn boxed_batch(n: i64) -> i64
some_lang boxedBatch from "nested.lang" function "boxed_batch"

-- nested.lang:10:1
-- fn get(rows: &[Array<i64>], i: usize, j: usize) -> i64
some_lang get from "nested.lang" function "get"

theorem secondRow_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns secondRow [.int .i64 x] (.int .i64 x) := by
  mir_vcg

-- The generic call transfers two levels of boxes.
theorem deepValue_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns deepValue [.int .i64 x] (.int .i64 x) := by
  mir_vcg

-- Removing a prefix shifts the last box to the front of the array.
theorem takeLast_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns takeLast [.int .i64 x] (.int .i64 x) := by
  mir_vcg

theorem growRow_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns growRow [.int .i64 x] (.int .i64 x) := by
  mir_vcg

theorem clearRow_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns clearRow [.int .i64 x] (.int .i64 x) := by
  mir_vcg

-- A loan of an inner cell stays valid when the outer owner moves.
theorem moveTable_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns moveTable [.int .i64 x] (.int .i64 x) := by
  mir_vcg

theorem boxedBatch_correct (x : Int) (hx : IntTy.i64.inRange x) :
    Returns boxedBatch [.int .i64 x] (.int .i64 x) := by
  mir_vcg

def row (x : Int) : Value := .array (.int .i64) 1 (.ofList [.int .i64 x])

def rows (x y : Int) : Value := .frozenSlice (.array (.int .i64)) (.ofList [row x, row y])

theorem get_returns (x y i : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y)
    (hi : 0 ≤ i ∧ i < 2) :
    Returns get [rows x y, .int .usize i, .int .usize 0] (.int .i64 (if i = 0 then x else y)) := by
  unfold rows row
  mir_vcg

theorem get_outside (x y i j : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y)
    (hi : IntTy.usize.inRange i) (hj : IntTy.usize.inRange j) (bad : 2 ≤ i ∨ 1 ≤ j) :
    Aborts get [rows x y, .int .usize i, .int .usize j] .boundsFailure := by
  unfold rows row
  mir_vcg

end SomeLang.Examples.Nested
