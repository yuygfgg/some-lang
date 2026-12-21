import SomeLang.Compiler
import SomeLang.Proof

/-!
A reference to separately allocated storage can outlive a move of its
owner. These contracts check the value read through the new owner.
-/

namespace SomeLang.Examples.Owned

open SomeLang.Proof

-- owned.lang:29:1
-- fn unwrapped(n: i64) -> i64
some_lang unwrapped from "owned.lang" function "unwrapped"

-- owned.lang:44:1
-- fn move_box(n: i64) -> i64
some_lang moveBox from "owned.lang" function "move_box"

-- owned.lang:35:1
-- fn transfer(n: i64) -> i64
some_lang transfer from "owned.lang" function "transfer"

-- owned.lang:21:1
-- fn mutate(xs: &mut Array<i64>) -> i64
some_lang mutate from "owned.lang" function "mutate"

theorem unwrapped_correct (x : Int) (hx : IntTy.i64.inRange x)
    (room : IntTy.i64.inRange (x + 1)) :
    Returns unwrapped [.int .i64 x] (.int .i64 (x + 1)) := by
  mir_vcg

theorem unwrapped_overflow :
    Aborts unwrapped [.int .i64 9223372036854775807] .arithmeticOverflow := by
  mir_vcg

-- The borrow of the boxed integer survives the move of its enclosing record.
theorem moveBox_correct (x : Int) (hx : IntTy.i64.inRange x)
    (room : IntTy.i64.inRange (x + 2)) :
    Returns moveBox [.int .i64 x] (.int .i64 (x + 2)) := by
  mir_vcg

-- The same rule applies to the array backing storage. The slice writes 9
-- to the second element after the move.
theorem transfer_correct (x : Int) (hx : IntTy.i64.inRange x)
    (room : IntTy.i64.inRange (x + 9)) :
    Returns transfer [.int .i64 x] (.int .i64 (x + 9)) := by
  mir_vcg

def array (capacity : Nat) (items : List Value) : Value :=
  .array (.int .i64) capacity (.ofList items)

theorem mutate_empty :
    Returns mutate [.unique (array 0 [])] (.int .i64 2) [.present (array 1 [.int .i64 3])] := by
  mir_vcg

-- Test growth, removal and reuse after clearing. The first push doubles
-- the capacity only when both initial elements fill the array.
open Lean in
run_cmd do
  for capacity in [2, 3, 9] do
    for x in [(-9223372036854775808 : Int), 0, 9223372036854775806, 9223372036854775807] do
      let input := array capacity [.int .i64 x, .int .i64 42]
      let actual := (Runtime.execute mutate [.unique input] 256).observe
      if x = 9223372036854775807 then
        let .stopped (.failed _ (.abort .arithmeticOverflow)) := actual
          | throwError "mutate missed an overflow at capacity {capacity}"
      else
        let updated := array (if capacity = 2 then 4 else capacity) [.int .i64 (x + 1)]
        unless actual == .stopped (.returned (.int .i64 x) [.present updated]) do
          throwError "mutate failed at capacity {capacity} with {repr actual}"

end SomeLang.Examples.Owned
