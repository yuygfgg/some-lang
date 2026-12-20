import SomeLang.Compiler
import SomeLang.Proof

/-!
A vacant parameter can return a hole on Err. The caller must repair
the missing cell before using it. Other record fields keep their values.
-/

namespace SomeLang.Examples.Vacancy
open SomeLang.Proof

-- vacancy.lang:3:1
-- fn replace(vacant target: &mut i64, fail: bool) -> Result<i64, i64>
some_lang replaceCell from "vacancy.lang" function "replace"

-- vacancy.lang:10:1
-- fn repair(n: i64, fail: bool) -> i64
some_lang repair from "vacancy.lang" function "repair"

-- vacancy.lang:19:1
-- fn consume(vacant item: &mut Pair) -> Result<void, i64>
some_lang consume from "vacancy.lang" function "consume"

-- vacancy.lang:24:1
-- fn repair_field(n: i64, other: i64) -> i64
some_lang repairField from "vacancy.lang" function "repair_field"

-- On success the cell contains zero. On failure the old value is the
-- error payload and the cell stays vacant.
theorem replaceCell_correct (n : Int) (fail : Bool) (hn : IntTy.i64.inRange n) :
    Returns replaceCell [.unique (.int .i64 n), .bool fail]
      (.aggregate replaceCell.resultLayout
        (some (if fail then replaceCell.tags.Result.Err else replaceCell.tags.Result.Ok))
        (.present (.int .i64 n) .nil))
      [if fail then .vacant else .present (.int .i64 0)] := by
  cases fail <;> mir_vcg

theorem repair_correct (n : Int) (fail : Bool) (hn : IntTy.i64.inRange n) :
    Returns repair [.int .i64 n, .bool fail] (.int .i64 (if fail then n else 0)) := by
  cases fail <;> mir_vcg using [replaceCell_correct]

-- A moved field leaves a hole in the original record. Its sibling
-- remains at the same index with the same value.
theorem consume_correct (n other : Int) (hn : IntTy.i64.inRange n) (ho : IntTy.i64.inRange other) :
    Returns consume [.unique (.aggregate consume.locals.item.layout none
        (.ofList [.int .i64 n, .int .i64 other]))]
      (.aggregate consume.resultLayout (some consume.tags.Result.Err)
        (.present (.int .i64 n) .nil))
      [.present (.aggregate consume.locals.item.layout none
        (.vacant (.present (.int .i64 other) .nil)))] := by
  mir_vcg

theorem repairField_correct (n other : Int) (hn : IntTy.i64.inRange n) (ho : IntTy.i64.inRange other) :
    Returns repairField [.int .i64 n, .int .i64 other] (.int .i64 n) := by
  mir_vcg using [consume_correct]

end SomeLang.Examples.Vacancy
