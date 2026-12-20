import SomeLang.Compiler

/-! Check the observer's first mismatch and its input diagnostics.
The Rust host runs the differential corpus in `src/lean/compare/tests.rs`. -/

namespace CompareTests
open Lean SomeLang

some_lang choose from "programs/standalone.lang" function "choose"

run_cmd do
  let c : Compiler.Capture := ⟨choose, choose.sources, [], []⟩
  let cursor := Compiler.Compare.start c (.text ["true", "-2", "4"])
  let .running s := cursor.current.result | throwError "expected initialized entry"
  let wrong := { s with frame.locals := s.frame.locals.set choose.locals.flag (.present (.bool false)) }
  let diff := Compiler.Compare.observe cursor (.running wrong)
  let message := diff.current.error.getD ""
  unless message.contains "standalone.lang:" && message.contains "(flag)" do
    throwError "missing source and argument name in {message}"
  unless (Compiler.Compare.observe diff (.running s)).current.error == some message do
    throwError "the first mismatch must survive subsequent observations"
  for args in [["1", "2", "3"], ["true", "2"], ["true", "9223372036854775808", "3"]] do
    unless (Compiler.Compare.start c (.text args)).current.error.isSome do
      throwError "expected invalid input {args}"

end CompareTests
