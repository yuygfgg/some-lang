import SomeLang.Compiler
import SomeLang.Proof

/-! Use the same composite arguments in a proof and in the Rust comparison. -/

namespace SomeLang.Examples.Inputs
open SomeLang.Proof

-- inputs.lang:4:1
-- fn choose(item: Option<Item<i64>>, fallback: (i64, i64)) -> i64
some_lang chooseItem from "inputs.lang" function "choose"

-- inputs.lang:11:1
-- fn update(row: &mut Item<i64>, items: &[Item<i64>]) -> i64
some_lang update from "inputs.lang" function "update"

-- inputs.lang:16:1
-- fn sum(bundle: Bundle) -> i64
some_lang sum from "inputs.lang" function "sum"

-- inputs.lang:20:1
-- fn grow(items: &mut Array<Item<i64>>, item: Item<i64>) -> usize
some_lang grow from "inputs.lang" function "grow"

-- inputs.lang:25:1
-- fn parse_tag(text: &[u8]) -> Result<i64, ParseError>
some_lang parseTag from "inputs.lang" function "parse_tag"

def item (layout : Nat) (x : Int) : Value :=
  .aggregate layout none (.ofList [.int .i64 x])

def pair (a b : Int) : Value :=
  .aggregate chooseItem.locals.fallback.layout none (.ofList [.int .i64 a, .int .i64 b])

def selected (x : Int) : Value :=
  .aggregate chooseItem.layouts.Option (some chooseItem.tags.Option.Some)
    (.ofList [item chooseItem.layouts.Item x])

def absent : Value :=
  .aggregate chooseItem.layouts.Option (some chooseItem.tags.Option.None) .nil

theorem choose_selected (x a b : Int) (hx : IntTy.i64.inRange x)
    (ha : IntTy.i64.inRange a) (hb : IntTy.i64.inRange b) :
    Returns chooseItem [selected x, pair a b] (.int .i64 x) := by
  unfold selected pair item
  mir_vcg

theorem choose_absent (a b : Int) (ha : IntTy.i64.inRange a) (hb : IntTy.i64.inRange b) :
    Returns chooseItem [absent, pair a b] (.int .i64 b) := by
  unfold absent pair
  mir_vcg

theorem update_correct (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Returns update [.unique (item update.layouts.Item x),
      .frozenSlice (.aggregate update.layouts.Item) (.ofList [item update.layouts.Item y])]
      (.int .i64 y) [.present (item update.layouts.Item y)] := by
  unfold item
  mir_vcg

theorem update_empty (x : Int) (hx : IntTy.i64.inRange x) :
    Aborts update [.unique (item update.layouts.Item x),
      .frozenSlice (.aggregate update.layouts.Item) .nil] .boundsFailure := by
  unfold item
  mir_vcg

def bundle (x y : Int) (capacity : Nat) : Value :=
  .aggregate sum.layouts.Bundle none (.ofList [
    .array (.int .i64) capacity (.ofList [.int .i64 x]),
    .boxed (.int .i64) (.ofList [.int .i64 y])])

theorem sum_correct (x y : Int) (capacity : Nat) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (allowed : IntTy.i64.inRange (x + y))
    (fits : 1 ≤ capacity) (finite : capacity < 2^64) :
    Returns sum [bundle x y capacity] (.int .i64 (x + y)) := by
  have shape : (bundle x y capacity).matchesLayout sum.layouts false = true := by
    simp +decide [bundle, Fields.ofList, Fields.length, Value.matchesLayout, Fields.matchesLayout,
      Value.ty, sum, sum.layouts.Bundle, Layout.checkedMembers, Layout.members, fits, finite]
  unfold bundle at *
  mir_vcg

def array (capacity : Nat) (values : List Value) : Value :=
  .array (.aggregate grow.layouts.Item) capacity (.ofList values)

theorem parse_empty :
    Aborts parseTag [.bytes []] .boundsFailure := by
  mir_vcg

-- Test the complete update with a full array and with spare capacity.
open Lean in
run_cmd do
  let head := item grow.layouts.Item (-5)
  let tail := item grow.layouts.Item 17
  for capacity in [1, 2, 7, 2^64 - 1] do
    let args := [Value.unique (array capacity [head]), tail]
    let actual := (Runtime.execute grow args 256).observe
    let updated := array (max 2 capacity) [head, tail]
    unless actual == .stopped (.returned (.int .usize 2) [.present updated]) do
      throwError "grow failed at capacity {capacity} with {repr actual}"

end SomeLang.Examples.Inputs
