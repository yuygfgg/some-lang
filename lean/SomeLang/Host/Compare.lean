import SomeLang.Compiler.Compare
import SomeLang.Runtime

/-!
Run the same checked call in the general machine after the Rust host has
compared every sequential state. Compare results only at the boundary.
The two Lean machines use different internal storage representations.
-/

namespace SomeLang.Host
open Compiler

private def actualResult : Runtime.Status → String
  | .running s => s!"running at {repr s.point}"
  | .stopped out =>
    match out.erase with
    | .ok result => reprStr result
    | .error e => s!"could not read the runtime result: {repr e}"

@[export sl_compare_runtime]
def compareRuntime (image : Image) (args : Compare.Arguments)
    (fuel : Nat) (comparison : Comparison) : IO String := do
  -- Report the original mismatch or invalid input before reading values.
  let message ← Compare.report comparison
  let inputs ← match args with
    | .values values => pure values
    | .text text => do
      let capture ← IO.ofExcept image.sequential
      IO.ofExcept (parseArgs capture.program text)
  let actual := Runtime.execute image.program inputs fuel
  match comparison.result, actual with
  | .running expected, .running s =>
    if expected.frame.point == s.point then return message
  | .stopped expected, .stopped out =>
    if let .ok result := out.erase then
      if result == expected then return message
  | _, _ => pure ()
  let expected := match comparison.result with
    | .running s => s!"running at {repr s.frame.point}"
    | .stopped out => reprStr out
  throw <| IO.userError s!"runtime mismatch after {comparison.steps} MIR steps\n\
    Sequential: {expected}\nRuntime: {actualResult actual}"

end SomeLang.Host
