import SomeLang.Runtime.Assertion.Suffix
import SomeLang.Proof.Tactic.Execute
import SomeLang.Compiler.Bridge

namespace SomeLang.Runtime.Assertion.SuffixTests

private def raw := Compiler.Bridge.ffiBody "probe" ⟨[], .int .i32⟩ [] [] (.int .i32)

private def assertion : List Op := [
  .proofStart 4, .binary .le (.constant (.int .i32 7)) (.constant (.int .i32 9)) 1,
  .proofAssert 4 (.local 1)]

private def caller (before after : Term) : Body where
  entry := 0
  returnLocal := 0
  locals := [⟨.unit, .returnValue⟩, ⟨.bool, .temporary⟩, ⟨.int .i32, .temporary⟩]
  blocks := [
    ⟨[.storageLive 0, .storageLive 1, .storageLive 2], before⟩,
    ⟨assertion, after⟩, ⟨[], .goto 2⟩]

private def callAt (next : Nat) := Term.call (.direct 1) [] 2 next

private def program (before : Term) : Program :=
  {entry := 0, layouts := [], bodies := [caller before (callAt 2), raw]}

private def shortcut := Suffix.rule (program (.goto 1)) 0 4

-- The next call may wait, fail or return any result. Its caller then loops.
example (bindings : FFI.Bindings) : AssertionHoldsWith (program (.goto 1)) 0 4 bindings := by
  intro oracle
  apply AssertionHoldsAt.ofScanWith shortcut 8
  mir_step

-- The first call returns to block 1. The foreign body uses its own block
-- 1. Neither edge jumps back into the checked suffix of the caller.
example : inspect (program (callAt 1)) 0 4 12 = some .exhausted := by decide +kernel
example : inspectWith shortcut (program (callAt 1)) 11 = none := by decide +kernel

-- The other branch reaches the loop without evaluating the assertion.
private def skipped := program (.branch (.constant (.bool false)) 1 2)

example : inspect skipped 0 4 5 = some .exhausted := by decide +kernel
example : inspectWith shortcut skipped 5 = none := by decide +kernel

-- No suffix rule can discharge a false result.
private def failing : Program :=
  let b := caller (.goto 1) (callAt 2)
  let failure : Block := ⟨[.proofStart 4, .proofAssert 4 (.constant (.bool false))], callAt 2⟩
  let bad := {b with blocks := b.blocks.set 1 failure}
  {entry := 0, layouts := [], bodies := [bad, raw]}

example : inspectWith shortcut failing 8 = some (.failed (.assertionFailed 4)) := by decide +kernel

private def passed : Frame := { id := 0, body := 0, block := 1, operation := 3, locals := #[] }

private def atCut (after : Term) : State :=
  {program := {entry := 0, layouts := [], bodies := [caller (callAt 1) after, raw]}, stack := [passed]}

private def accepts (s : State) (pending : List Nat := []) := (shortcut.apply pending s).isSome

example : accepts (atCut (callAt 2)) = true := by decide +kernel
example : accepts (atCut (callAt 2)) [0] = false := by decide +kernel
example : accepts (atCut (.goto 1)) = false := by decide +kernel
example : accepts (atCut (callAt 1)) = false := by decide +kernel
example : accepts (atCut (.branch (.constant (.bool true)) 2 0)) = false := by decide +kernel
example : accepts (atCut (.call (.direct 0) [] 2 2)) = false := by decide +kernel
example : accepts (atCut (.call (.callable 1 [1, 0]) [] 2 2)) = false := by decide +kernel
example : accepts (atCut (.call (.spawn [1]) [] 2 2)) = false := by decide +kernel

private def callback (target : Nat) : State :=
  let sig : FFI.Signature := ⟨[.callback [] .unit], .int .i32⟩
  let body := Compiler.Bridge.ffiBody "apply" sig [(0, [target])] [.aggregate 0] (.int .i32)
  {(atCut (callAt 2)) with program.bodies := [caller (.goto 1) (callAt 2), body]}

example : accepts (callback 1) = true := by decide +kernel
example : accepts (callback 0) = false := by decide +kernel

-- A saved return, pending cleanup or another runnable task can reintroduce
-- the selected markers.
private def plain := atCut (.goto 2)

example : accepts {plain with program.destructors := [(.unit, 0)]} = false := by decide +kernel
example : accepts {plain with extra.ready := {front := [1]}} = false := by decide +kernel
example : accepts {plain with stack := [passed, {passed with operation := 0}]} = false :=
  by decide +kernel
example : accepts {plain with stack := [passed, {passed with work := [.finishTask 1 0]}]} = false :=
  by decide +kernel

private def stored (next : Nat) : State :=
  {plain with stack := [passed, {passed with body := 1, resume := .caller 2 next}, passed]}

example : accepts (stored 2) = true := by decide +kernel
example : accepts (stored 1) = false := by decide +kernel

-- Do not skip a later copy of the selected marker.
private def repeated : State :=
  let b := caller (.goto 1) (.goto 3)
  let other := {b with blocks := b.blocks ++ [⟨[.proofStart 4], .ret⟩]}
  {plain with program.bodies := [other]}

example : accepts repeated = false := by decide +kernel

end SomeLang.Runtime.Assertion.SuffixTests
