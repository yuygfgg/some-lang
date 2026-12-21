import Examples.Contracts.Algorithm.BinarySearch
import Examples.Contracts.Algorithm.Sorting
import SomeLang.Runtime

/-!
Check the captured runtime graphs against their list specifications.
The tests include the sort wrappers, both partition strategies, the heap
fallback, and both exclusive updates of the stable merge.
-/

open Lean SomeLang SomeLang.Examples.Contracts.Algorithm
open SomeLang.Examples.Contracts.Algorithm.BinarySearch

#guard lowerBound [0, 3, 3, 127, 255] 3 == 1
#guard lowerBound [0, 3, 3, 127, 255] 4 == 3
#guard lowerBound [0, 3, 3, 127] 255 == 4

-- The kernel must be able to compute the models used in certificates.
-- Both inputs exceed the insertion threshold of their specialization.
example : Sort.Model.ipnsort .lomuto ((List.range 34).map fun i => UInt8.ofNat (i * 11 % 17)) =
    (List.range 17).flatMap (fun i => [UInt8.ofNat i, UInt8.ofNat i]) := by decide +kernel

example : Sort.Model.ipnsort .hoare ((List.range 18).map fun i => UInt8.ofNat (i * 5 % 9)) =
    (List.range 9).flatMap (fun i => [UInt8.ofNat i, UInt8.ofNat i]) := by decide +kernel

-- A descending run ends before a tie. Reversing the pair would lose the
-- original order of two records in each of the first two groups.
example : StableSort.powerSort (fun record : Nat × Nat => record.1)
    [(3, 0), (2, 1), (2, 2), (1, 3), (1, 4), (3, 5)] =
    [(1, 3), (1, 4), (2, 1), (2, 2), (3, 0), (3, 5)] := by decide +kernel

-- A swap within a key class is legal only for an unstable sort.
#guard SomeLang.Std.Algorithm.checkOrder (fun x : Nat => x / 10) false [11, 12, 20] [12, 11, 20]
#guard !SomeLang.Std.Algorithm.checkOrder (fun x : Nat => x / 10) true [11, 12, 20] [12, 11, 20]
#guard !SomeLang.Std.Algorithm.checkOrder (fun x : Nat => x / 10) false [11, 12, 20] [11, 11, 20]
#guard !SomeLang.Std.Algorithm.checkOrder (fun x : Nat => x / 10) false [11, 12, 20] [20, 11, 12]

private def expect (name : String) (p : Runtime.Program) (args : List Value)
    (result : Value) (updates : List Slot := []) : IO Unit := do
  let actual := (Runtime.execute p args 500000).observe
  unless actual == .stopped (.returned result updates) do
    throw <| IO.userError s!"{name} returned {repr actual} for {repr args}"

private def input (xs : List UInt8) : Value := .uniqueSlice (.int .u8) (.bytes xs)
private def update (xs : List UInt8) : Slot := .present (.buffer (.int .u8) (.bytes xs))

run_cmd do
  let samples : List (List UInt8 × UInt8) := [
    ([], 0), ([0], 0), ([1, 3], 0), ([0, 3, 3, 127, 255], 3),
    ([0, 3, 3, 127, 255], 4), ([0, 3, 3, 127], 255), ([255, 255], 255)]
  for (xs, key) in samples do
    expect "binary search" locate [.bytes xs, .int .u8 key.toNat] (answer xs key)

  let ascending := (List.range 24).map UInt8.ofNat
  let mixed := (List.range 77).map fun i => UInt8.ofNat ((i * 137 + 23) % 19)
  for xs in [[], [0], [1, 0, 3, 0, 255], ascending, ascending.reverse, mixed] do
    unless Sort.checked_order xs 500000 do
      throwError "the runtime byte sort disagrees with ipnsort on {repr xs}"
  expect "sort_by" Sort.sortBy [input mixed, Sort.compareBytes] .unit [update (Sort.sorted mixed)]
  expect "heap fallback" Sort.heapSort [input mixed, Sort.compareBytes] Sort.compareBytes
    [update (Sort.sorted mixed)]

  let owners := (List.range 67).map fun i => UInt8.ofNat ((i * 23 + 17) % 7)
  unless Sort.Move.checked_order owners 500000 do
    throwError "the owner-moving sort disagrees with ipnsort"

  let tagged := (List.range 48).map fun i => UInt8.ofNat (16 * ((i * 7 + i / 5) % 4) + i % 16)
  for xs in [[], [4], [50, 17, 16, 49, 18, 48], ascending, ascending.reverse, tagged] do
    unless StableSort.checked_order xs 500000 do
      throwError "the runtime stable sort disagrees with Powersort on {repr xs}"
  let sorted := tagged.mergeSort (fun a b => decide (StableSort.key a ≤ StableSort.key b))
  expect "stable_sort_by" StableSort.stableSortBy [input tagged, StableSort.compareBytes] .unit
    [update sorted]

  -- The merge must put the left 0x21 before 0x22 and reset the table.
  let split : List UInt8 := [0x11, 0x21, 0x31, 0x12, 0x22, 0x23]
  let indices := List.range split.length
  expect "merge_runs" StableSort.mergeRuns
    [input split, .uniqueSlice (.int .usize) (.indices indices.reverse),
      .int .usize 3, StableSort.compareBytes]
    StableSort.compareBytes [update [0x11, 0x12, 0x21, 0x22, 0x23, 0x31],
      .present (.buffer (.int .usize) (.indices indices))]

  -- Both midpoint sums exceed usize in the last case.
  let n : Int := 2^64 - 1
  for (lo, mid, hi) in [(0, 1, 2), (0, n / 2, n), (n - 2, n - 1, n)] do
    expect "node_power" StableSort.nodePower
      [.int .usize lo, .int .usize mid, .int .usize hi, .int .usize n]
      (.int .usize (StableSort.firstDifference n (lo + mid) (mid + hi)))

  unless !(Sort.checked_order mixed 0) && !(StableSort.checked_order tagged 0) do
    throwError "a sort certificate accepted an unfinished execution"
