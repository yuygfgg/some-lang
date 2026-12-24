import SomeLang.Runtime.Assertion.ExternalFrame
import SomeLang.Compiler.Bridge
import SomeLang.Proof.Tactic.Execute

/-! The caller reads one local after an arbitrary read-only foreign call. -/

namespace SomeLang.Runtime.Assertion.ExternalFrameTests
open ExternalFrame
open SomeLang.Proof

private def query : Foreign := ⟨"query", ⟨[.scalar (.int .u8)], .int .i32⟩, []⟩

private def program (decl : Foreign) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.unit, .returnValue⟩, ⟨.int .u8, .binding⟩, ⟨.int .i32, .temporary⟩,
      ⟨.bool, .temporary⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.storageLive 0, .storageLive 1, .storageLive 2, .storageLive 3,
        .constant (.int .u8 42) 1], .call (.direct 1) [.constant (.int .u8 7)] 2 1⟩,
      ⟨[.proofStart 0, .binary .eq (.local 1) (.constant (.int .u8 42)) 3,
        .proofAssert 0 (.local 3)], .ret⟩] },
    Compiler.Bridge.ffiBody decl.symbol decl.signature decl.callbacks [.int .u8] (.int .i32)]

private def request (w : FFI.World) (decl : Foreign := query) : State :=
  ((fromEntry (program decl) 0 0 w 7).getD ([], default)).2

private def response (w : FFI.World) (n : Nat) : State :=
  match returned (request w) n with
  | .running t => t
  | .stopped _ => default

-- No premise on the implementation, progress, past calls, or scalar.
example (w : FFI.World) : AssertionHoldsAt (program query) 0 0 w := by
  apply AssertionHoldsAt.ofApproach (fuel := 7) (pending := []) (s := request w) (by mir_step)
  refine ⟨visits (by mir_step) ?_, by simp⟩
  intro n
  have resumed : returned (request w) n = .running (response w n) := by mir_step
  rw [resumed]
  exact Visits.ofScanWith (rule := .none 0 0) (fuel := 5) (by mir_step)

-- The next shadow can inspect the previous result even if the caller
-- never reads its destination.
example (w : FFI.World) (n : Nat) :
    (response w n).world.cursor = w.cursor + 1 ∧
    (response w n).world.history =
      ⟨"query", [.int 7], .int (IntTy.i32.fromBits n)⟩ :: w.history := by
  constructor <;> mir_step

example : ready (request {} { query with signature.params := [.bytes true] }) = false := by mir_step
example : ready (request {} { query with signature.params := [.ref true (.int .i32)] }) = false := by mir_step
example : ready (request {} { query with signature.params := [.slice true .bool] }) = false := by mir_step
example : ready (request {} { query with signature.params := [.slice false .bool] }) = true := by mir_step
example : ready (request {} { query with signature.result := .record "P" [("x", .bool)] }) = false := by
  mir_step
example : ready (request {} { query with callbacks := [(0, [1])] }) = false := by mir_step
example : ready { request {} with extra.ready := { front := [1] } } = false := by mir_step

end SomeLang.Runtime.Assertion.ExternalFrameTests
