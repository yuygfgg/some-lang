import SomeLang.Compiler.Bridge
import SomeLang.Proof.Assertion

/-!
Time proofs on the same MIR without the compiler, formatter, or proof
cache. Each completed call returns one of two values. The assertion
checks a separate local after the last call.
-/

namespace SomeLang.Bench.Assertions
open SomeLang.Runtime SomeLang.Proof

private def caller (count : Nat) : Body where
  entry := 0
  locals := [⟨.int .i32, .binding⟩, ⟨.int .i32, .temporary⟩,
    ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
  returnLocal := 3
  blocks :=
    let start := (List.range 4).map Op.storageLive ++ [.constant (.int .i32 42) 0]
    let call := fun i => Block.mk (if i = 0 then start else [.drop 1 .lastUse])
      (.call (.direct 1) [] 1 (i + 1))
    (List.range count).map call ++ [⟨[.proofStart 0,
      .binary .eq (.local 0) (.constant (.int .i32 42)) 2, .proofAssert 0 (.local 2)], .ret⟩]

private def program (count : Nat) : Program where
  entry := 0
  layouts := []
  bodies := [caller count, Compiler.Bridge.ffiBody "read" ⟨[], .int .i32⟩ [] [] (.int .i32)]

private def bindings : FFI.Bindings :=
  [("read", ⟨fun _ sample => if sample.flag then .ret (.int 7) else .ret (.int 8), true⟩)]

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option trace.some_auto true

#time example : AssertionHoldsWith (program 5) 0 0 bindings := by mir_assert
#time example : AssertionHoldsWith (program 5) 0 0 bindings := by some_auto
#time example : AssertionHoldsWith (program 20) 0 0 bindings := by some_auto

end SomeLang.Bench.Assertions
