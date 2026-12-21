import Examples.Contracts.Algorithm.StableSort.Image
import SomeLang.Std.Algorithm.NodePower

/-! Exercise the same midpoint proof in Powersort and in a program
with no sort, comparator or layout table. -/

open SomeLang SomeLang.Runtime.Assertion SomeLang.Std.Algorithm
open SomeLang.Examples.Contracts.Algorithm.StableSort

-- Alternating runs of length two put the first boundary at power three.
private def firstBoundary : IO Runtime.State := do
  let xs := (List.range 16).map fun i => UInt8.ofNat (16 * (1 + i % 2))
  let mut status := Runtime.init order [.uniqueSlice (.int .u8) (.bytes xs)]
  for _ in [:4096] do
    let .running s := status | throw <| IO.userError "stopped before node_power"
    if let some (.call (.direct target) ..) := s.currentTerm? then
      if target == nodePower.entry then return s
    status := Runtime.step s
  throw <| IO.userError "did not reach node_power"

private def relocated : Runtime.Program :=
  { bodies := [nodePower.bodies[nodePower.entry]?.getD default], entry := 0, layouts := [] }

private def largest : Nat := 2^64 - 1

private def arguments (lo mid hi : Nat) :=
  [lo, mid, hi, largest].map fun (x : Nat) => Value.int .usize x

private def accelerated (args : List Value) : Option Int := do
  let .running header := Runtime.execute relocated args 70 | none
  let last ← nodePowerChunk.run header
  let .stopped (.returned (.int .usize value) []) := (Runtime.run 14 (.running last)).observe | none
  return value

-- Check kernel reduction when both midpoint sums exceed usize.
example : accelerated (arguments (largest - 2) (largest - 1) largest) = some 64 := by
  decide +kernel

run_cmd do
  let s ← firstBoundary
  let some (.call _ _ dst _) := s.currentTerm? | throwError "missing node_power call"
  let inspect := fun t : Runtime.State => (t.observeLocal dst).toOption
  let fast := Call.checkThenUsing nodePowerChunk order.entry 0 nodePower.entry 90 s inspect
  let short := Call.checkThen order.entry 0 nodePower.entry 90 s inspect
  let full := Call.checkThen order.entry 0 nodePower.entry 512 s inspect
  unless fast == some (.present (.int .usize 3)) && short.isNone && full == fast do
    throwError "node_power summary disagrees with replay {repr fast}, {repr short}, {repr full}"

  let n := largest
  for (lo, mid, hi, expected) in [(0, 1, 2, 64), (0, n / 2, n, 1), (n - 2, n - 1, n, 64)] do
    let args := arguments lo mid hi
    let result := (Runtime.execute relocated args 4096).observe
    unless accelerated args == some expected && result == .stopped (.returned (.int .usize expected)) do
      throwError "node_power failed at the usize limit {repr result}"

  -- An unvisited branch can contain a new assertion. Check the entire
  -- segment before using the precompiled proof.
  let .running header := Runtime.execute relocated (arguments 0 1 2) 70 | throwError "missing loop"
  let body := relocated.bodies.head!
  let some block := body.blocks[4]? | throwError "missing upper branch"
  let changed := { block with ops := block.ops.set 0 (.proofStart 0) }
  let altered := { body with blocks := body.blocks.set 4 changed }
  let program := { relocated with bodies := [altered] }
  unless (nodePowerChunk.run { header with program }).isNone do
    throwError "node_power summary accepted an assertion in the loop"
