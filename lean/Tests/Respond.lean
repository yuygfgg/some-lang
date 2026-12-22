import SomeLang.Runtime.Assertion.Respond
import SomeLang.Runtime.Observe
import SomeLang.Compiler.Bridge
import SomeLang.Proof.Tactic.Execute

/-! The caller needs the exact effect of a partial shadow on the responding path. -/

namespace SomeLang.Runtime.Assertion.RespondTests
open Respond SomeLang.Proof

private def program : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩, ⟨.int .i32, .temporary⟩, ⟨.bool, .temporary⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.storageLive 0, .storageLive 1, .storageLive 2], .call (.direct 1) [] 1 1⟩,
      ⟨[.proofStart 0, .binary .eq (.local 1) (.constant (.int .i32 42)) 2,
        .proofAssert 0 (.local 2)], .ret⟩] },
    Compiler.Bridge.ffiBody "query" ⟨[], .int .i32⟩ [] [] (.int .i32)]

private def bindings : FFI.Bindings := [("query", ⟨fun _ _ => .ret (.int 42), false⟩)]

private def request (oracle : FFI.Oracle) : State :=
  ((fromEntry program 0 0 { bindings, oracle } 5).getD ([], default)).2

private def response (oracle : FFI.Oracle) : State :=
  match returned (request oracle) () with
  | .running t => t
  | .stopped _ => default

example : AssertionHoldsWith program 0 0 bindings := by
  intro oracle
  apply AssertionHoldsAt.ofApproach (fuel := 5) (pending := []) (s := request oracle) (by mir_step)
  refine ⟨visits (by mir_step) ?_, by simp⟩
  intro _
  have resumed : returned (request oracle) () = .running (response oracle) := by mir_step
  rw [resumed]
  exact Visits.ofScanWith (rule := .none 0 0) (fuel := 5) (by mir_step)

example (oracle : FFI.Oracle) :
    (response oracle).world =
      { bindings, oracle, history := [⟨"query", [], .int 42⟩], cursor := 1 } := by mir_step

example : ready { request default with extra.ready := { front := [1] } } = false := by mir_step

private def mark : Program where
  entry := 0
  layouts := []
  bodies := [Compiler.Bridge.ffiBody "mark" ⟨[.bytes true], .unit⟩ [] [.exclusiveSlice (.int .u8)] .unit]

private def buffer (oracle : FFI.Oracle) : State :=
  let writer : FFI.Implementation := ⟨fun _ s => .ret .unit [(0, [s.byte 0 0])], false⟩
  let w : FFI.World := { oracle, bindings := [("mark", writer)] }
  ((fromEntry mark 0 0 w 1 [.uniqueSlice (.int .u8) (.bytes [1, 2])]).getD ([], default)).2

example (oracle : FFI.Oracle) :
    (run 1 (returned (buffer oracle) ())).observe =
      .stopped (.returned .unit
        [.present (.buffer (.int .u8) (.bytes [(oracle.sample 0).byte 0 0, 2]))]) := by mir_step

end SomeLang.Runtime.Assertion.RespondTests
