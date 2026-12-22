import SomeLang.Proof.Assertion
import SomeLang.Compiler.Bridge

/-! A slice must cover the original execution even when the live sets
miss an effect or the result of an operation is never inspected. -/

namespace SomeLang.Runtime.Assertion.SliceTests
open SomeLang.Proof

private def i32 := Ty.int .i32
private def raw := Compiler.Bridge.ffiBody "read" ⟨[], .int .i32⟩ [] [] i32
private def one := Operand.constant (.int .i32 1)

private def program (input : Nat) (pending : Bool := false) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨i32, .binding⟩, ⟨i32, .temporary⟩, ⟨i32, .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 4
    blocks := [
      ⟨(List.range 5).map .storageLive ++ [.constant (.int .i32 1) 0] ++
        (if pending then [.proofStart 0] else []), .call (.direct 1) [] 1 1⟩,
      ⟨[.binary .div one (.local 1) 2] ++ (if pending then [] else [.proofStart 0]) ++
        [.binary .eq (.local input) one 3, .proofAssert 0 (.local 3)], .ret⟩]
  }, raw]

-- An arbitrary responder can stop or return zero. Division by zero
-- outside the expression ends the path. Every continuing path reads 1.
example (bindings : FFI.Bindings) : AssertionHoldsWith (program 0) 0 0 bindings := by mir_slice
example (bindings : FFI.Bindings) : AssertionHoldsWith (program 0) 0 0 bindings := by some_auto

-- The same instruction sequence cannot establish a claim about the
-- reply, the quotient or completion of the call inside an expression.
example : True := by
  fail_if_success
    have : AssertionHoldsWith (program 1) 0 0 [] := by mir_slice
  fail_if_success
    have : AssertionHoldsWith (program 2) 0 0 [] := by mir_slice
  fail_if_success
    have : AssertionHoldsWith (program 0 true) 0 0 [] := by mir_slice
  trivial

-- Keep a live reply from a partial shadow. A stop or wait cannot
-- reach this visit when no other task can run.
private def fixed : FFI.Bindings := [("read", ⟨fun _ _ => .ret (.int 1), false⟩)]
example : AssertionHoldsWith (program 1) 0 0 fixed := by mir_slice

-- A library may use a result type without a global Nonempty instance.
structure Reply where
  bits : Nat

@[some_contract "read"]
theorem anyReply :
    FrameSummary (fun _ _ _ s => ExternalFrame.ready s)
      (fun s r => ExternalFrame.returned s (Reply.bits r)) where
  inhabited := ⟨⟨0⟩⟩
  valid ok rest := ExternalFrame.visits ok fun n => rest ⟨n⟩

private theorem supplied (bindings : FFI.Bindings) : AssertionHoldsWith (program 0) 0 0 bindings := by
  some_auto using [anyReply]

-- These are the source names the compiler attaches to a program.
private def named := program 0
private def named.sources : List Compiler.BodyInfo :=
  [⟨"main", [], [], [], []⟩, ⟨"read", [], [], [], []⟩]

private theorem automatic (bindings : FFI.Bindings) : AssertionHoldsWith named 0 0 bindings := by
  some_auto

run_cmd Lean.Elab.Command.liftCoreM do
  for name in [``supplied, ``automatic] do
    let .thmInfo proof ← Lean.getConstInfo name | throwError "missing assertion proof"
    unless proof.value.getUsedConstants.contains ``anyReply do
      throwError "{name} did not use the frame rule"

-- The abstract continuation cannot rely on 1. Roll back the failed
-- attempt before checking the real response.
example : AssertionHoldsWith (program 1) 0 0 fixed := by some_auto using [anyReply]

private def symbolic : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨i32, .parameter⟩, ⟨i32, .temporary⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3], .call (.direct 1) [] 1 1⟩,
      ⟨[.proofStart 0, .binary .eq (.local 0) (.local 0) 2, .proofAssert 0 (.local 2)], .ret⟩]
  }, raw]

example (bindings : FFI.Bindings) : AssertionHoldsWith symbolic 0 0 bindings := by mir_slice

-- Both sites use a comparison. Only the second one is independent of
-- the external reply. Proving it cannot certify the first assertion.
private def twoSites : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨i32, .temporary⟩, ⟨.bool, .temporary⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 3
    blocks := [
      ⟨(List.range 4).map .storageLive, .call (.direct 1) [] 0 1⟩,
      ⟨[.proofStart 0, .binary .eq (.local 0) one 1, .proofAssert 0 (.local 1),
        .proofStart 1, .binary .eq one one 2, .proofAssert 1 (.local 2)], .ret⟩]
  }, raw]

example (bindings : FFI.Bindings) : AssertionHoldsWith twoSites 0 1 bindings := by some_auto

example : True := by
  fail_if_success
    have : AssertionHoldsWith twoSites 0 0 [] := by mir_slice
  trivial

-- An arithmetic failure can make a visit unreachable. The abstract
-- continuation has a spurious failure. Only the precise scan can close it.
private def unreachableSite : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨i32, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 0, .binary .div one (.constant (.int .i32 0)) 0,
      .proofStart 0, .proofAssert 0 (.constant (.bool false))], .ret⟩]
  }]

example : AssertionHolds unreachableSite 0 := by
  fail_if_success mir_slice
  some_auto

private def forward (callee : Nat) : Body where
  entry := 0
  returnLocal := 0
  locals := [⟨i32, .returnValue⟩]
  blocks := [⟨[.storageLive 0], .call (.direct callee) [] 0 1⟩, ⟨[], .ret⟩]

private def wrapped (i : Nat) : Program :=
  let p := program i
  {p with bodies := p.bodies.take 1 ++ [forward 2, forward 3, raw]}

-- The immediate caller forwards the reply, as does its caller.
example (bindings : FFI.Bindings) : AssertionHoldsWith (wrapped 0) 0 0 bindings := by mir_slice
example : AssertionHoldsWith (wrapped 1) 0 0 fixed := by mir_slice

-- The guard selects whether a visit occurs. Both paths reach a silent
-- loop. Only the branch that visits the site has to prove the comparison.
private def guarded (yes no : Nat) (x : Int := 1) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨i32, .binding⟩, ⟨i32, .temporary⟩, ⟨.bool, .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 4
    blocks := [
      ⟨(List.range 5).map .storageLive ++ [.constant (.int .i32 x) 0], .call (.direct 1) [] 1 1⟩,
      ⟨[.binary .le one (.local 1) 2], .branch (.local 2) yes no⟩,
      ⟨[.proofStart 0, .binary .eq (.local 0) one 3, .proofAssert 0 (.local 3)], .goto 3⟩,
      ⟨[], .goto 3⟩]
  }, raw]

example (bindings : FFI.Bindings) : AssertionHoldsWith (guarded 2 3) 0 0 bindings := by
  some_auto fuel 18
example (bindings : FFI.Bindings) : AssertionHoldsWith (guarded 3 2) 0 0 bindings := by
  mir_slice fuel 18
example : True := by
  fail_if_success
    have : AssertionHoldsWith (guarded 2 3 2) 0 0 [] := by mir_slice fuel 18
  trivial

-- A missing control-flow fact must not block the ordinary solver.
private def opaqueTail (b : Body) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.storageLive 0, .proofStart 0, .proofAssert 0 (.constant (.bool true))], .goto 1⟩,
      ⟨[], .ret⟩]
  }, b]

example (b : Body) : AssertionHolds (opaqueTail b) 0 := by some_auto

end SomeLang.Runtime.Assertion.SliceTests
