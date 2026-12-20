import Examples.Inputs
import Examples.Nested
import Examples.Vacancy

/-! Check calls on the argument values used in the proof examples. -/

open Lean SomeLang SomeLang.Examples.Inputs SomeLang.Examples.Vacancy
open SomeLang.Examples

namespace InputTests

some_lang tableValue from "../Examples/nested.lang" function "table_value"
some_lang takeBox from "../Examples/nested.lang" function "take_box"

run_cmd do
  let row := item update.layouts.Item
  for (program, args, expected) in [
      (chooseItem, [selected 27, pair 1 2], Outcome.returned (.int .i64 27)),
      (chooseItem, [absent, pair 1 2], .returned (.int .i64 2)),
      (update, [.unique (row 1), .frozenSlice (.aggregate update.layouts.Item) (.ofList [row 3])],
        .returned (.int .i64 3) [.present (row 3)]),
      (sum, [bundle 6 9 5], .returned (.int .i64 15)),
      (parseTag, [.bytes [0, 45, 51]], .returned (.aggregate parseTag.resultLayout
        (some parseTag.tags.Result.Ok) (.ofList [.int .i64 (-3)])))] do
    let result := execute program args 10000
    unless result == .stopped expected do throwError "unexpected result for {repr args}: {repr result}"
  -- The first case reallocates. The second retains the original backing.
  for (capacity, after) in [(1, 2), (5, 5)] do
    let first := item grow.layouts.Item 3
    let next := item grow.layouts.Item 4
    let result := execute grow
      [.unique (array capacity [first]), next] 10000
    let updated := array after [first, next]
    unless result == .stopped (.returned (.int .usize 2) [.present updated]) do
      throwError "incorrect capacity after growth: {repr result}"
  let record := Value.aggregate consume.locals.item.layout none
  let vacancy := execute consume
    [.unique (record (.ofList [.int .i64 4, .int .i64 8]))] 10000
  let remaining := record (.vacant (.present (.int .i64 8) .nil))
  let failure := Value.aggregate consume.resultLayout (some consume.tags.Result.Err)
    (.ofList [.int .i64 4])
  unless vacancy == .stopped (.returned failure [.present remaining]) do
    throwError "incorrect vacant update: {repr vacancy}"
  let table := Value.array (.array (.int .i64)) 4 (.ofList [Nested.row 11, Nested.row 12])
  let box := Value.boxed (.boxed (.int .i64)) (.ofList [
    .boxed (.int .i64) (.ofList [.int .i64 12])])
  for (program, args) in [
      (Nested.get, [Nested.rows 11 12, .int .usize 1, .int .usize 0]),
      (tableValue, [table]),
      (takeBox, [box])] do
    let result := execute program args 10000
    unless result == .stopped (.returned (.int .i64 12)) do
      throwError "incorrect nested input for {repr args}: {repr result}"
  for (i, j) in [(2, 0), (0, 1)] do
    let result := execute Nested.get [Nested.rows 11 12, .int .usize i, .int .usize j] 10000
    unless result matches .stopped (.failed _ (.abort .boundsFailure)) do
      throwError "expected bounds failure at {i}, {j}"

  -- Reject malformed inputs before the observer can visit any field.
  let capture : Compiler.Capture := ⟨chooseItem, chooseItem.sources, [], []⟩
  for v in [Value.aggregate chooseItem.layouts.Option (some chooseItem.tags.Option.Some) .nil,
      .aggregate chooseItem.layouts.Option (some 9999) .nil,
      .aggregate chooseItem.layouts.Option (some chooseItem.tags.Option.Some) (.vacant .nil),
      selected (2 ^ 63), pair 4 6] do
    let some e := (Compiler.Compare.start capture (.values [v, pair 1 2])).current.error
      | throwError "malformed argument was not rejected: {repr v}"
    unless e.contains "invalid call" do throwError "unexpected input error: {e}"

end InputTests
