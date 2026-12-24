import SomeLang.Runtime.Assertion.Foreign
import SomeLang.Proof.Assertion
import SomeLang.Compiler.Bridge

/-!
The caller checks a bound on a two-byte write. The compiler creates
the foreign frame. The caller observes its reply after normal cleanup.
-/

namespace SomeLang.Runtime.Assertion.ForeignTests

private def signature : FFI.Signature :=
  ⟨[.scalar (.int .i32), .bytes false, .scalar (.int .u64)], .int .i64⟩

private def write : Foreign := ⟨"write", signature, []⟩

private def raw := Compiler.Bridge.ffiBody "write" signature []
  [.int .i32, .sharedSlice (.int .u8), .int .u64] (.int .i64)

private def caller : Body where
  entry := 0
  returnLocal := 3
  locals := raw.locals ++ [⟨.bool, .temporary⟩]
  blocks := [
    ⟨[.storageLive 3, .storageLive 4], .call (.direct 1) [.local 0, .local 1, .local 2] 3 1⟩,
    ⟨[.proofStart 0, .binary .le (.local 3) (.constant (.int .i64 2)) 4,
      .proofAssert 0 (.local 4)], .ret⟩]

private def program : Program := {entry := 0, layouts := [], bodies := [caller, raw]}
private def inputs := [Value.int .i32 1, .bytes [65, 66], .int .u64 0]

private def request (world : FFI.World) : State :=
  ((fromEntry program 0 0 world 4 inputs).getD ([], default)).2

private def writeRequest : IntRequest where
  decl := write
  frame := {
    id := 1, body := 1, block := 0, operation := 1, locals := #[8, 9, 10, 11],
    resume := .caller 3 1}
  callers := [{id := 0, body := 0, block := 0, operation := 2, locals := #[0, 1, 2, 3, 4]}]
  slots := [8, 9, 10]
  args := [.int 1, .bytes [65, 66], .int 0]
  result := .i64
  destination := 11
  allocation := 9

private theorem prepared (w : FFI.World) : writeRequest.Ready (request w) := by
  constructor <;> try mir_step
  case typed => exact .int (.bytes (.int .nil))
  case slot => exact ⟨raw, by mir_step, by rfl⟩

private def writer : FFI.Shadow signature.params signature.result where
  total := false
  run _ sample := .ret (.int (if sample.flag then 1 else 2))
  replies := some ⟨by
    intro _ sample _
    refine ⟨_, rfl, ?_⟩
    change IntTy.i64.inRange _
    cases sample.flag <;> decide +kernel⟩

private def world (oracle : FFI.Oracle) (history : List FFI.Record) : FFI.World :=
  {bindings := [("write", writer.erase)], oracle, history}

private theorem bounded (oracle : FFI.Oracle) (history : List FFI.Record) :
    Region 0 0 (request (world oracle history))
      (fun t => ∃ n, n ≤ 2 ∧ t = writeRequest.returned (request (world oracle history)) n) := by
  apply (prepared _).region
  refine ⟨if (oracle.sample 0).flag then 1 else 2, ?_, ?_, ?_⟩
  · change IntTy.i64.inRange _
    split <;> decide +kernel
  · split <;> decide +kernel
  · mir_step

-- A stop or a wait before the reply cannot reach this assertion.
-- Both short and full writes reach it after the foreign frame returns.
example (oracle : FFI.Oracle) (history : List FFI.Record) :
    ∃ s, init program inputs (world oracle history) = .running s ∧ Visits 0 0 s := by
  let w := world oracle history
  apply Visits.fromEntry (fuel := 4) (pending := []) (s := request w)
  · mir_step
  refine ⟨?_, by simp⟩
  apply (bounded oracle history).resume
  rintro _ ⟨n, h, rfl⟩
  exact (Continuation.ofScan (pending := []) (fuel := 5) (by mir_step)).1

-- Without a selected shadow the ABI permits every signed 64-bit result.
-- This read-only signature cannot request a callback or a write.
private theorem unknownReplies :
    FFI.ScalarReplies signature.params signature.result (FFI.unknown signature) := by
  rintro ⟨args, results, history⟩ sample typed
  cases typed with
  | int rest =>
    cases rest with
    | bytes rest =>
      cases rest with
      | int rest =>
        cases rest
        exact ⟨_, rfl, FFI.Scalar.draw_iff.mp ⟨fun _ => sample.nat, rfl⟩⟩

private def replied (w : FFI.World) (t : State) : Prop :=
  ∃ n, IntTy.i64.inRange n ∧ t = writeRequest.returned (request w) n

example (oracle : FFI.Oracle) : Region 0 0 (request {oracle}) (replied {oracle}) := by
  have selected : writeRequest.handler (request {oracle}) = ⟨FFI.unknown signature, false⟩ := by
    mir_step
  exact (prepared {oracle}).scalar (by rw [selected]; exact unknownReplies)

example (oracle : FFI.Oracle) (history : List FFI.Record) :
    Region 0 0 (request (world oracle history)) (replied (world oracle history)) :=
  (prepared _).ofShadow writer (by mir_step) (by rfl)

-- A different implementation can violate the bound. The ABI alone
-- does not imply that the caller's assertion succeeds.
example : (scan 0 0 6 [] (.running
    (request {bindings := [("write", ⟨fun _ _ => .ret (.int 3), true⟩)]}))).isSome = true := by
  mir_step

private def malformed : State :=
  request {bindings := [("write", ⟨fun _ _ => .invalid, false⟩)]}

-- The same real foreign step can interrupt a pending visit or end
-- a path that never reached the site.
example : scan 0 0 1 [] (.running malformed) = none := by mir_step
example : scan 0 0 1 [0] (.running malformed) = some (.failed .foreignContract) := by mir_step

-- A negative write reply is negated at i64, then converted to i32.
-- The two range tests share an operand, but can return different answers.
private def narrow : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .temporary⟩,
      ⟨.int .i32, .temporary⟩, ⟨.unit, .returnValue⟩, ⟨.bool, .temporary⟩]
    entry := 0
    returnLocal := 3
    blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
      .unary .neg (.local 0) 1, .convert (.local 1) (.int .i32) 2,
      .proofStart 0, .binary .le (.local 1) (.constant (.int .i64 2147483647)) 4,
      .proofAssert 0 (.local 4)], .ret⟩]
  }]

example : AssertionHolds narrow 0 := by some_auto

end SomeLang.Runtime.Assertion.ForeignTests
