import SomeLang.Compiler
import SomeLang.Compiler.Compare

/-! Check the observer's first mismatch and its input diagnostics.
The Rust host runs the differential corpus in `src/lean/compare/tests.rs`. -/

namespace CompareTests
open Lean SomeLang

some_lang choose from "programs/standalone.lang" function "choose"

run_cmd do
  let c : Compiler.Capture := ⟨choose, choose.sources, [], []⟩
  let cursor := Compiler.Compare.start c (.text ["true", "-2", "4"])
  let .ok (.running frames updates cells) := Compiler.Compare.snapshot cursor.current.result
    | throwError "expected initialized entry"
  let some flag := frames.head?.bind (·.locals[choose.locals.flag]?) | throwError "missing flag"
  let wrong := cells.set! flag (.scalar (.bool false))
  let diff := Compiler.Compare.observe cursor (.running frames updates wrong)
  let message := diff.current.error.getD ""
  unless message.contains "standalone.lang:" && message.contains "(flag)" do
    throwError "missing source and argument name in {message}"
  unless (Compiler.Compare.observe diff (.running frames updates cells)).current.error == some message do
    throwError "the first mismatch must survive subsequent observations"
  let matched := Compiler.Compare.observe cursor (.running frames updates cells)
  unless matched.current.error.isNone && matched.current.steps == 1 do
    throwError "one matching observation must advance one runtime step"
  for args in [["1", "2", "3"], ["true", "2"], ["true", "9223372036854775808", "3"]] do
    unless (Compiler.Compare.start c (.text args)).current.error.isSome do
      throwError "expected invalid input {args}"

end CompareTests
