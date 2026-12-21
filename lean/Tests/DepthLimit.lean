import Examples.Contracts.Algorithm.Sort.Image
import Examples.Contracts.Algorithm.Sort.Move.Image
import SomeLang.Std.Algorithm.DepthLimit
import SomeLang.Proof.Result

/-!
The same precompiled depth proof must apply to both actual sort callers.
A short replay can cover dispatch, initialization and return, but cannot
cover even a single pass through the loop.
-/

namespace DepthLimitTests

open SomeLang SomeLang.Examples.Contracts.Algorithm SomeLang.Runtime.Assertion
open SomeLang.Std.Algorithm

-- The first test takes 25 instructions. The last test and return take 10.
private def checkDepth (p : Runtime.Program) (n : Int) : Option Observation :=
  match Runtime.execute p [.int .usize n] 25 with
  | .running s => (depthLimitChunk.run s).map fun t => (Runtime.run 10 (.running t)).observe
  | .stopped _ => none

private theorem checked {p : Runtime.Program} {n d : Int}
    (ok : checkDepth p n = some (.stopped (.returned (.int .usize d)))) :
    Proof.Returns p [.int .usize n] (.int .usize d) := by
  unfold checkDepth at ok
  split at ok
  · rename_i s reached
    obtain ⟨t, jump, returned⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨k, steps⟩ := (depthLimitChunk.valid (body := p.entry) (site := 0) jump).1.exists_run
    unfold Runtime.execute at reached
    refine ⟨25 + (k + 10), ?_⟩
    rw [SomeLang.execute, Runtime.execute, Runtime.run_add, reached, Runtime.run_add, steps]
    exact returned
  · contradiction

-- Start at the helper entry in each graph. The largest usize requires
-- 63 iterations. Both graphs use the same precompiled loop proof.
theorem maximum : Proof.Returns Sort.depthLimit [.int .usize (2^64 - 1)] (.int .usize 126) :=
  checked (by decide +kernel)

theorem moving :
    Proof.Returns {Sort.Move.order with entry := Sort.Move.order.functions.depth_limit}
      [.int .usize 35] (.int .usize 10) :=
  checked (by decide +kernel)

-- Test the actual calls from the two sort specializations.
private def findCall (p : Runtime.Program) (args : List Value) (callee : Nat) :
    IO Runtime.State := do
  let mut status := Runtime.init p args
  for _ in [:1024] do
    let .running s := status | throw <| IO.userError "stopped before depth_limit"
    if let some (.call (.direct target) ..) := s.currentTerm? then
      if target == callee then return s
    status := Runtime.step s
  throw <| IO.userError "did not reach depth_limit"

private def check (p : Runtime.Program) (args : List Value) (callee : Nat) (expected : Nat) :
    IO Unit := do
  let s ← findCall p args callee
  let some (.call _ _ dst _) := s.currentTerm? | throw <| IO.userError "missing call"
  let inspect := fun t : Runtime.State => (t.observeLocal dst).toOption
  let fast := Call.checkThenUsing depthLimitChunk p.entry 0 callee 40 s inspect
  let short := Call.checkThen p.entry 0 callee 40 s inspect
  let full := Call.checkThen p.entry 0 callee 2048 s inspect
  unless fast == some (.present (.int .usize expected)) && short.isNone && full == fast do
    throw <| IO.userError s!"the depth proof did not recover {expected} in the caller"

  -- The call and its first loop test take 26 steps. Keep the true caller
  -- state and all of its loans. Reject a changed body or a competing task.
  let some header := quiet p.entry 0 26 s | throw <| IO.userError "missing loop checkpoint"
  let some body := p.bodies[callee]? | throw <| IO.userError "missing callee"
  let some block := body.blocks[2]? | throw <| IO.userError "missing loop body"
  let changed := { block with ops := block.ops.set 5 (.binary .add (.local 7) (.local 8) {base := 9}) }
  let altered := { body with blocks := body.blocks.set 2 changed }
  let program := { p with bodies := p.bodies.set callee altered }
  let competing := { header.extra with ready := header.extra.ready.enqueue 42 }
  let some frame := header.stack.head? | throw <| IO.userError "missing callee frame"
  let some size := frame.locals[0]? | throw <| IO.userError "missing size slot"
  let loan :: loans := header.loans | throw <| IO.userError "the caller should retain its slice loan"
  let alias := { loan with target := size :: loan.target } :: loans
  let unrelated := { p with destructors := [(.aggregate 0, 0)] }
  let localHook := { p with destructors := [(.int .usize, 0)] }
  unless (depthLimitChunk.run header).isSome &&
      (depthLimitChunk.run { header with program := unrelated }).isSome &&
      (depthLimitChunk.run { header with program := localHook }).isNone &&
      (depthLimitChunk.run { header with loans := alias }).isNone &&
      (depthLimitChunk.run { header with program }).isNone &&
      (depthLimitChunk.run { header with extra := competing }).isNone do
    throw <| IO.userError "the depth proof did not check the code, loans and scheduler"

run_cmd do
  let bytes := (List.range 67).map fun i => UInt8.ofNat (i * 11 % 17)
  check Sort.order [.uniqueSlice (.int .u8) (.bytes bytes)] Sort.order.functions.depth_limit 12
  let owners := (List.range 35).map fun i => UInt8.ofNat (i * 5 % 9)
  check Sort.Move.order [.array Sort.Move.recordTy owners.length (Sort.Move.records owners)]
    Sort.Move.order.functions.depth_limit 10

end DepthLimitTests
