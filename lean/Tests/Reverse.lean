import Examples.Reverse
import SomeLang.Runtime

/-! Check actual runtime updates for both parities and every window of a small slice. -/

open Lean SomeLang SomeLang.Examples.Contracts.Algorithm SomeLang.Examples.Reverse

run_cmd do
  for n in [0:33] do
    let xs := (List.range n).map fun i => UInt8.ofNat (57 * i + 127 * n)
    let result := (Runtime.execute reverseBytes [.uniqueSlice (.int .u8) (.bytes xs)] 10000).observe
    unless result == .stopped (.returned .unit [.present (.buffer (.int .u8) (.bytes xs.reverse))]) do
      throwError "unexpected reversal of {n} bytes"

  let xs : List UInt8 := [0, 128, 0, 255, 17]
  -- Include empty windows at both ends, reversed bounds and overruns.
  for start in [0:xs.length + 2] do
    for stop in [0:xs.length + 2] do
      let result := (Runtime.execute window
        [.uniqueSlice (.int .u8) (.bytes xs), .int .usize start, .int .usize stop] 10000).observe
      if start ≤ stop ∧ stop ≤ xs.length then
        let expected := Slot.present (.buffer (.int .u8) (.bytes (reverseWindow xs start stop)))
        unless result == .stopped (.returned .unit [expected]) do
          throwError "unexpected result for window [{start}, {stop})"
      else
        unless result matches .stopped (.failed _ (.abort .boundsFailure)) do
          throwError "expected a bounds failure for window [{start}, {stop})"
