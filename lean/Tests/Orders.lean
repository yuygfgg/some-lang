import SomeLang.Audit
import Examples.Contracts.Algorithm.BinarySearch
import Examples.Contracts.Algorithm.Sort.Base

/-! Check the first matching index and compare the sorting paths with Lean. -/

open Lean SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Algorithm.BinarySearch

#check_mir_proof locate_correct :
  ∀ (xs : List UInt8) (key : UInt8), xs.Pairwise (· ≤ ·) →
    IntTy.usize.inRange xs.length → Returns locate [.bytes xs, .int .u8 key.toNat] (answer xs key)

#guard lowerBound [0, 3, 3, 127, 255] 3 == 1
#guard lowerBound [0, 3, 3, 127, 255] 4 == 3
#guard lowerBound [0, 3, 3, 127] 255 == 4

run_cmd do
  let samples : List (List UInt8 × UInt8) := [
    ([], 0), ([0], 0), ([1, 3], 0), ([0, 3, 3, 127, 255], 3),
    ([0, 3, 3, 127, 255], 4), ([0, 3, 3, 127], 255), ([255, 255], 255)]
  for (xs, key) in samples do
    let result := execute locate [.bytes xs, .int .u8 key.toNat] 10000
    unless result == .stopped (.returned (answer xs key)) do
      throwError "binary search disagrees with lowerBound on {repr xs} for {key}"

  -- Include the insertion pass, both run directions and recursive partitioning.
  let ascending := (List.range 24).map UInt8.ofNat
  let mixed := (List.range 39).map fun i => UInt8.ofNat ((i * 137 + 23) % 19)
  for xs in [[], [0], [1, 0, 3, 0, 255], ascending, ascending.reverse, mixed] do
    let result := execute SomeLang.Examples.Contracts.Algorithm.Sort.order [.uniqueSlice (.int .u8) (.bytes xs)] 500000
    let sorted := xs.mergeSort (fun a b => decide (a ≤ b))
    let update := Slot.present (.buffer (.int .u8) (.bytes sorted))
    unless result == .stopped (.returned .unit [update]) do
      throwError "sort disagrees with mergeSort on {repr xs}"
