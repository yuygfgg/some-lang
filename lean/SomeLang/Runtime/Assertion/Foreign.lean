import SomeLang.Runtime.Assertion.Region

/-!
An integer reply can advance an external frame without writing to the
caller's buffers or invoking a callback. The rule below uses the selected
implementation and the actual runtime argument reads. It accounts for
an abort or a wait before the reply.
-/

namespace SomeLang.Runtime.Assertion

/-- Identify one external frame, its arguments, and its return cell. -/
structure IntRequest where
  decl : Foreign
  frame : Frame
  callers : List Frame
  slots : List Nat
  args : List FFI.Data
  result : IntTy
  destination : Nat
  allocation : Nat

namespace IntRequest

variable {r : IntRequest} {s : State} {n : Int}

def handler (r : IntRequest) (s : State) : FFI.Implementation :=
  (s.world.bindings.lookup r.decl.symbol).getD ⟨FFI.unknown r.decl.signature, false⟩

def tick (s : State) : State := { s with world.cursor := s.world.cursor + 1 }

def resultCell (r : IntRequest) : Cell := { allocation := r.allocation, ty := .int r.result }

/-- Store the reply and record the completed interaction. The foreign
frame still has to execute its ordinary return block. -/
def returned (r : IntRequest) (s : State) (n : Int) : State :=
  let record : FFI.Record := ⟨r.decl.symbol, r.args, .int n⟩
  let value := Datum.scalar (.int r.result n)
  { tick s with
    cells := s.cells.insert r.destination {r.resultCell with value := some value}
    stack := {r.frame with block := 1, operation := 0, work := []} :: r.callers
    world.history := record :: s.world.history }

/-- A single runnable task has reached the external terminator.
Reading the arguments must succeed with the current loans and storage.
The runtime advances the sample cursor before it reads the arguments. -/
structure Ready (r : IntRequest) (s : State) : Prop where
  stack : s.stack = r.frame :: r.callers
  work : r.frame.work = []
  op : s.currentOp? = none
  term : s.currentTerm? = some (.external r.decl)
  running : s.result = none
  alone : s.extra.ready.toList.isEmpty = true
  active : (s.extra.tasks.get? s.extra.current).any (·.status == .runnable) = true
  signature : r.decl.signature.result = .int r.result
  typed : FFI.Arguments r.decl.signature.params r.args
  params : parameters r.frame (tick s) = .ok (r.slots, tick s)
  values : ((r.decl.signature.params.zip r.slots).mapM fun p => Foreign.input p.1 p.2)
    (tick s) = .ok (r.args, tick s)
  slot : ∃ b, s.program.bodies[r.frame.body]? = some b ∧
    r.frame.locals[b.returnLocal]? = some r.destination
  vacant : s.cells.get? r.destination = some r.resultCell

private theorem Ready.failed (h : r.Ready s) {fault : Fault}
    (failure : Foreign.execute r.decl s = .error fault) :
    step s = .stopped (.failed s.point fault) := by
  simp [step, transition, terminator, top, get, getThe, MonadStateOf.get, bind, StateT.bind,
    StateT.get, pure, Except.pure, Except.bind, StateT.pure, h.stack, h.work, h.op, h.term,
    failure]

private theorem Ready.completed (h : r.Ready s)
    (success : Foreign.execute r.decl s = .ok ((), r.returned s n)) :
    step s = .running (r.returned s n) := by
  simp [step, transition, terminator, top, get, getThe, MonadStateOf.get, bind, StateT.bind,
    StateT.get, pure, Except.pure, Except.bind, StateT.pure, h.stack, h.work, h.op, h.term,
    success, returned, tick, h.running, Extensions.hooks, Extensions.schedule,
    liftFault, s.extra.dispatch_alone _ h.alone h.active]
  rfl

private theorem Ready.responded (h : r.Ready s) (range : r.result.inRange n)
    (respond : (r.handler s).total = true ∨ s.world.oracle.progress s.world.cursor = .respond)
    (answer : (r.handler s).run ⟨r.args, r.frame.replies, s.world.history⟩
      (s.world.oracle.sample s.world.cursor) = .ret (.int n)) :
    Foreign.execute r.decl s = .ok ((), r.returned s n) := by
  obtain ⟨b, body, slot⟩ := h.slot
  unfold handler at respond answer
  simp only [Foreign.execute, Foreign.respond, top, get, getThe, MonadStateOf.get, bind, StateT.bind, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.get, pure, Except.pure,
    Except.bind, StateT.pure, h.stack, List.head?_cons]
  have params := h.params
  have values := h.values
  simp only [tick, h.stack] at params values
  split
  case' isFalse blocked => rw [respond.resolve_left blocked]
  all_goals
    simp only [StateT.bind, bind, Except.bind, params, values, answer]
    simp only [Foreign.updateBuffers_nil, h.signature, FFI.Scalar.aggregate, Bool.false_eq_true,
      ↓reduceIte, bodyAt, localCell, top, cell, get, getThe,
      MonadStateOf.get, bind, StateT.bind, StateT.get, pure, Except.pure, Except.bind,
      StateT.pure, body, List.head?_cons, slot, h.vacant, Foreign.outputScalar, resultCell,
      range]
    simp [put, updateCell, cell, get, getThe, MonadStateOf.get, bind, StateT.bind, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.get, pure, Except.pure,
      Except.bind, StateT.pure, h.vacant, resultCell, Numeric.adapt, Program.resource?,
      jump, updateTop, top, h.work, returned, tick, h.stack]

/-- An accepted scalar reply determines the exact result of the real
runtime step. Only a partial implementation can stop or wait first. -/
theorem Ready.step (h : r.Ready s) (range : r.result.inRange n)
    (answer : (r.handler s).run ⟨r.args, r.frame.replies, s.world.history⟩
      (s.world.oracle.sample s.world.cursor) = .ret (.int n)) :
    Runtime.step s =
      match (if (r.handler s).total then FFI.Progress.respond else
          s.world.oracle.progress s.world.cursor) with
      | .respond => .running (r.returned s n)
      | .stop => .stopped (.failed s.point (.abort .sourceAbort))
      | .wait => .stopped (.failed s.point .stalled) := by
  cases total : (r.handler s).total with
  | true => exact h.completed (h.responded range (.inl total) answer)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases progress : s.world.oracle.progress s.world.cursor with
    | respond => exact h.completed (h.responded range (.inr progress) answer)
    | stop | wait =>
      apply h.failed
      unfold handler at total
      simp [Foreign.execute, top, get, getThe, MonadStateOf.get, bind, StateT.bind, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.get, pure, Except.pure,
        Except.bind, StateT.pure, h.stack, total, progress, List.isEmpty_iff.mp h.alone]
      rfl

/-- Transfer a property of the reply to every normal exit. A stop
has no return state. The caller must discharge all remaining visits. -/
theorem Ready.region (h : r.Ready s) {body site : Nat} {P : Int → Prop}
    (answer : ∃ n, r.result.inRange n ∧ P n ∧
      (r.handler s).run ⟨r.args, r.frame.replies, s.world.history⟩
        (s.world.oracle.sample s.world.cursor) = .ret (.int n)) :
    Region body site s (fun t => ∃ n, P n ∧ t = r.returned s n) := by
  obtain ⟨n, range, ok, reply⟩ := answer
  apply Region.ofStep
  apply RegionStep.sole h.alone
  · simp [event, observe, h.stack, h.op]
  · intro t moved
    rw [h.step range reply] at moved
    split at moved
    · cases moved
      exact ⟨n, ok, rfl⟩
    · contradiction
    · contradiction

theorem Ready.scalar (h : r.Ready s) {body site : Nat}
    (replies : FFI.ScalarReplies r.decl.signature.params r.decl.signature.result
      (r.handler s).run) :
    Region body site s (fun t => ∃ n, r.result.inRange n ∧ t = r.returned s n) := by
  rw [h.signature] at replies
  obtain ⟨v, answer, accepted⟩ := replies ⟨_, r.frame.replies, s.world.history⟩
    (s.world.oracle.sample s.world.cursor) h.typed
  cases v <;> try contradiction
  rename_i n
  exact h.region ⟨n, accepted, accepted, answer⟩

/-- Use a reply certificate only after matching the actual binding.
A caller override must supply its own proof. -/
theorem Ready.ofShadow (h : r.Ready s) {body site : Nat}
    (shadow : FFI.Shadow r.decl.signature.params r.decl.signature.result)
    (selected : r.handler s = shadow.erase) (checked : shadow.replies.isSome = true) :
    Region body site s (fun t => ∃ n, r.result.inRange n ∧ t = r.returned s n) := by
  apply h.scalar
  rw [selected]
  exact (shadow.replies.get checked).down

end IntRequest
end SomeLang.Runtime.Assertion
