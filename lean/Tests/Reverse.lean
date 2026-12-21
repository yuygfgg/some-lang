import Examples.Reverse
import SomeLang.Audit

/-! Check the contracts and compare updates on binary data of both parities. -/

open Lean SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Algorithm SomeLang.Examples.Reverse

#check_mir_proof reverseBytes_correct :
  ∀ xs : List UInt8, IntTy.usize.inRange xs.length → ∀ layouts : List Layout,
    Returns {reverseBytes with layouts} [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))]

#check_mir_proof window_correct :
  ∀ (xs : List UInt8) (start stop : Int), IntTy.usize.inRange xs.length →
    0 ≤ start ∧ start ≤ stop ∧ stop ≤ xs.length →
      Returns window [.uniqueSlice (.int .u8) (.bytes xs), .int .usize start, .int .usize stop]
        .unit [.present (.buffer (.int .u8) (.bytes (reverseWindow xs start.toNat stop.toNat)))]

run_cmd do
  for n in [0:33] do
    let xs := (List.range n).map fun i => UInt8.ofNat (57 * i + 127 * n)
    let result := execute reverseBytes [.uniqueSlice (.int .u8) (.bytes xs)] 10000
    unless result == .stopped (.returned .unit [.present (.buffer (.int .u8) (.bytes xs.reverse))]) do
      throwError "unexpected reversal of {n} bytes"

  let xs : List UInt8 := [0, 128, 0, 255, 17]
  -- Include empty windows at both ends, reversed bounds and overruns.
  for start in [0:xs.length + 2] do
    for stop in [0:xs.length + 2] do
      let result := execute window
        [.uniqueSlice (.int .u8) (.bytes xs), .int .usize start, .int .usize stop] 10000
      if start ≤ stop ∧ stop ≤ xs.length then
        let expected := Slot.present (.buffer (.int .u8) (.bytes (reverseWindow xs start stop)))
        unless result == .stopped (.returned .unit [expected]) do
          throwError "unexpected result for window [{start}, {stop})"
      else
        unless result matches .stopped (.failed _ (.abort .boundsFailure)) do
          throwError "expected a bounds failure for window [{start}, {stop})"
