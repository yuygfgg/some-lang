import SomeLang.Runtime.Assertion

/-!
A prefix can enter a call while an assertion is pending. Carry every
activation to the next checked state. A silent segment has finite length
and reaches the same state under every legal dispatch.
-/

namespace SomeLang.Runtime
namespace Assertion

variable {body site fuel : Nat} {pending owed : List Nat} {s t u : State}

/-- The suffix uses the ordinary scan, including all scheduling choices. -/
theorem Continuation.ofScan (valid : scan body site fuel pending (.running s) = none) :
    Continuation body site pending s :=
  Visits.andPending_of_scan valid

theorem Continuation.ofStep (go : ∀ choice, LegalChoice s choice →
    ∃ next t, track site pending (event body site s choice) = .ok next ∧
      step s choice = .running t ∧ Continuation body site next t) :
    Continuation body site pending s := by
  have tracked (c) (legal : LegalChoice s c) : Tracks body site pending s c := by
    obtain ⟨next, t, seen, moved, rest⟩ := go c legal
    exact ⟨next, seen, fun id active => ⟨t, moved, rest.2 id active⟩⟩
  refine ⟨Visits.ofStep ?_, fun _ active => .ofTrack active tracked⟩
  intro c legal
  obtain ⟨next, t, _, moved, rest⟩ := go c legal
  refine ⟨(tracked c legal).accepted, ?_⟩
  intro u move
  cases moved.symm.trans move
  exact rest.1

-- An explicit dispatch of the current task is also legal. The cover
-- theorem identifies it with the default dispatch for both observations.
theorem soleChoice {choice : Option Nat} (alone : s.extra.ready.toList.isEmpty = true)
    (legal : LegalChoice s choice) :
    step s choice = step s none ∧ event body site s choice = event body site s none := by
  obtain ⟨c, mem, moved, seen⟩ := cover body site legal
  have : c = none := by simpa [choices, List.isEmpty_iff.mp alone] using mem
  subst c
  exact ⟨moved, seen⟩

/-- Execute a prefix without losing the activation IDs at its endpoint. -/
def approach (body site : Nat) : Nat → List Nat → State → Option (List Nat × State)
  | 0, pending, s => some (pending, s)
  | n + 1, pending, s =>
    if s.extra.ready.toList.isEmpty then
      match track site pending (event body site s none) with
      | .error _ => none
      | .ok next =>
        match step s with
        | .running t => approach body site n next t
        | .stopped _ => none
    else none

theorem approach_step {choice : Option Nat} {cut : List Nat × State}
    (reached : approach body site (fuel + 1) pending s = some cut) (legal : LegalChoice s choice) :
    ∃ next u, track site pending (event body site s choice) = .ok next ∧
      step s choice = .running u ∧ approach body site fuel next u = some cut := by
  rw [approach] at reached
  split at reached
  · rename_i alone
    obtain ⟨moved, seen⟩ := soleChoice (body := body) (site := site) alone legal
    rw [moved, seen]
    split at reached
    · contradiction
    rename_i next active
    split at reached
    · rename_i u go
      exact ⟨next, u, active, go, reached⟩
    · contradiction
  · contradiction

theorem Continuation.ofApproach
    (reached : approach body site fuel pending s = some (owed, t))
    (rest : Continuation body site owed t) : Continuation body site pending s := by
  induction fuel generalizing s pending with
  | zero =>
    simp only [approach, Option.some.injEq, Prod.mk.injEq] at reached
    exact reached.1.symm ▸ reached.2.symm ▸ rest
  | succ n ih =>
    apply Continuation.ofStep
    intro c legal
    obtain ⟨next, u, seen, moved, remaining⟩ := approach_step reached legal
    exact ⟨next, u, seen, moved, ih remaining⟩

/-- A closed prefix can certify success without comparing two stores. -/
theorem Continuation.ofApproachSome
    (reached : (approach body site fuel pending s).isSome = true)
    (rest : let cut := (approach body site fuel pending s).get reached
            Continuation body site cut.1 cut.2) : Continuation body site pending s := by
  exact .ofApproach (Option.some_get reached).symm rest

def SilentStep (body site : Nat) (s t : State) : Prop :=
  ∀ choice, LegalChoice s choice → event body site s choice = .other ∧ step s choice = .running t

/-- Every intermediate step must run, agree across choices, and skip
both the start and the successful completion of the selected site. -/
inductive Silent (body site : Nat) : State → State → Prop
  | refl (s : State) : Silent body site s s
  | next {s t u : State}
      (go : SilentStep body site s t)
      (rest : Silent body site t u) : Silent body site s u

theorem Silent.trans (first : Silent body site s t) (last : Silent body site t u) :
    Silent body site s u := by
  induction first with
  | refl => exact last
  | next go _ ih => exact .next go (ih last)

/-- The default runtime traverses the entire segment in finitely many steps. -/
theorem Silent.exists_run (segment : Silent body site s t) :
    ∃ steps, Runtime.run steps (.running s) = .running t := by
  induction segment with
  | refl => exact ⟨0, rfl⟩
  | next go _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, by rw [Runtime.run, (go none trivial).2, rest]⟩

theorem Silent.resume (segment : Silent body site s t)
    (rest : Continuation body site pending t) : Continuation body site pending s := by
  induction segment with
  | refl => exact rest
  | next go _ ih =>
    apply Continuation.ofStep
    intro c legal
    obtain ⟨seen, moved⟩ := go c legal
    exact ⟨pending, _, by rw [seen]; rfl, moved, ih rest⟩

/-- A concrete quiet step leaves no work for an alternate scheduler. -/
private def quietStep (body site : Nat) (s : State) : Option State :=
  if s.extra.ready.toList.isEmpty then
    match event body site s none with
    | .other =>
      match step s with
      | .running t => some t
      | .stopped _ => none
    | _ => none
  else none

private theorem SilentStep.ofQuietStep (h : quietStep body site s = some t) :
    SilentStep body site s t := by
  unfold quietStep at h
  split at h
  · rename_i alone
    split at h
    · rename_i seen
      split at h
      · rename_i u moved
        cases h
        intro c legal
        obtain ⟨sameStep, sameEvent⟩ := soleChoice (body := body) (site := site) alone legal
        exact ⟨sameEvent.trans seen, sameStep.trans moved⟩
      · contradiction
    · contradiction
  · contradiction

/-- A closed segment needs only the step count. Obtain the exact state
from the runtime instead of constructing a second copy of the heap. -/
def quiet (body site : Nat) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match quietStep body site s with
    | some t => quiet body site n t
    | none => none

theorem Silent.ofQuiet (valid : quiet body site fuel s = some t) : Silent body site s t := by
  induction fuel generalizing s with
  | zero =>
    rw [quiet] at valid
    cases valid
    exact .refl _
  | succ n ih =>
    rw [quiet] at valid
    split at valid
    · rename_i u go
      exact .next (.ofQuietStep go) (ih valid)
    · contradiction

theorem Silent.ofQuietSome (valid : (quiet body site fuel s).isSome = true) :
    Silent body site s ((quiet body site fuel s).get valid) :=
  .ofQuiet (Option.some_get valid).symm

namespace Call

/-- The destination is checked against the new frame's return address.
The caller's task and activation distinguish recursive and concurrent calls. -/
structure ReturnPoint where
  task : Nat
  caller : Nat
  body : Nat
  block : Nat

/-- The runtime has actually pushed the requested body. For an indirect
call the new frame identifies the selected closure implementation. -/
def entered (callee : Nat) (s u : State) : Option ReturnPoint := do
  let caller :: _ := s.stack | none
  let .call target _ dst next ← s.currentTerm? | none
  let frame :: waiting :: _ := u.stack | none
  let .caller dest block := frame.resume | none
  match target with
  | .direct id => guard (id == callee)
  | .callable _ targets => guard (targets.contains callee)
  | _ => none
  guard (u.extra.current == s.extra.current && waiting.id == caller.id &&
    waiting.body == caller.body && frame.id != caller.id &&
    frame.body == callee && dest == dst && block == next)
  return ⟨s.extra.current, caller.id, caller.body, next⟩

def ReturnPoint.resumed (ret : ReturnPoint) (s : State) : Bool :=
  s.extra.current == ret.task && s.stack.head?.any fun f =>
    f.id == ret.caller && f.body == ret.body && f.block == ret.block &&
      f.operation == 0 && f.work.isEmpty

def ReturnPoint.suspended (ret : ReturnPoint) (s : State) : Bool :=
  s.extra.current == ret.task && s.stack.head?.any (·.id != ret.caller) &&
    s.stack.tail.any (fun f => f.id == ret.caller && f.body == ret.body)

/-- The first step back in the caller belongs to the continuation. -/
inductive UntilReturn (body site : Nat) (ret : ReturnPoint) : State → State → Prop
  | here {s : State} (back : ret.resumed s = true) : UntilReturn body site ret s s
  | next {s t u : State} (waiting : ret.suspended s = true)
      (go : SilentStep body site s t)
      (rest : UntilReturn body site ret t u) : UntilReturn body site ret s u

theorem UntilReturn.silent {ret : ReturnPoint} (run : UntilReturn body site ret s t) :
    Silent body site s t := by
  induction run with
  | here => exact .refl _
  | next _ go _ ih => exact .next go ih

theorem UntilReturn.resumed {ret : ReturnPoint} (run : UntilReturn body site ret s t) :
    ret.resumed t = true := by
  induction run with
  | here back => exact back
  | next _ _ _ ih => exact ih

end Call

/-- An actual runtime call through its first return to the caller.
The complete caller context, store and external world are part of the states. -/
def Call (body site callee : Nat) (s t : State) : Prop :=
  ∃ u ret, SilentStep body site s u ∧ Call.entered callee s u = some ret ∧
    Call.UntilReturn body site ret u t

variable {callee : Nat}

namespace Call

theorem silent (call : Call body site callee s t) : Silent body site s t := by
  obtain ⟨_, _, go, _, run⟩ := call
  exact .next go run.silent

theorem resume (call : Call body site callee s t) (rest : Continuation body site pending t) :
    Continuation body site pending s :=
  call.silent.resume rest

end Call

/-- A certified segment inside a call. The second condition prevents a
segment from running past the first return to an enclosing caller. -/
structure Chunk where
  run : State → Option State
  valid : ∀ {body site s t}, run s = some t →
    Silent body site s t ∧ ∀ (ret : Call.ReturnPoint) {u}, ret.suspended s = true →
      Call.UntilReturn body site ret t u → Call.UntilReturn body site ret s u

namespace Chunk

def empty : Chunk where
  run _ := none
  valid := by intro _ _ _ _ h; contradiction

private def advance (chunk : Chunk) (body site : Nat) (s : State) : Option State :=
  match chunk.run s with
  | some t => some t
  | none => quietStep body site s

private theorem advance_valid {chunk : Chunk} {ret : Call.ReturnPoint}
    (waiting : ret.suspended s = true) (go : chunk.advance body site s = some t)
    (rest : Call.UntilReturn body site ret t u) : Call.UntilReturn body site ret s u := by
  unfold advance at go
  split at go
  · rename_i _ found
    cases go
    exact (chunk.valid found).2 ret waiting rest
  · exact .next waiting (.ofQuietStep go) rest

end Chunk

namespace Call

private def runToReturn (chunk : Chunk) (body site : Nat) (ret : ReturnPoint)
    (finish : State → Option α) : Nat → State → Option α
  | 0, s => if ret.resumed s then finish s else none
  | n + 1, s =>
    if ret.suspended s then
      match chunk.advance body site s with
      | some t => runToReturn chunk body site ret finish n t
      | none => none
    else if ret.resumed s then finish s else none

variable {chunk : Chunk} {finish : State → Option α} {out : α}

private theorem checkedReturn {ret : ReturnPoint}
    (h : runToReturn chunk body site ret finish fuel s = some out) :
    ∃ t, UntilReturn body site ret s t ∧ finish t = some out := by
  induction fuel generalizing s with
  | zero =>
    rw [runToReturn] at h
    split at h
    · exact ⟨_, .here (by assumption), h⟩
    · contradiction
  | succ n ih =>
    rw [runToReturn] at h
    split at h
    · rename_i waiting
      split at h
      · rename_i next go
        obtain ⟨t, rest, result⟩ := ih h
        exact ⟨t, Chunk.advance_valid waiting go rest, result⟩
      · contradiction
    · split at h
      · exact ⟨_, .here (by assumption), h⟩
      · contradiction

/-- Run the check at the first return. Keeping the continuation inside
the loop avoids forcing a blocked call again to inspect its outcome. -/
def checkThenUsing (chunk : Chunk) (body site callee fuel : Nat) (s : State)
    (finish : State → Option α) : Option α :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match quietStep body site s with
    | none => none
    | some u =>
      match entered callee s u with
      | none => none
      | some ret => runToReturn chunk body site ret finish n u

theorem ofCheckThenUsing (h : checkThenUsing chunk body site callee fuel s finish = some out) :
    ∃ t, Call body site callee s t ∧ finish t = some out := by
  cases fuel with
  | zero => contradiction
  | succ n =>
    simp only [checkThenUsing] at h
    split at h
    · contradiction
    rename_i u go
    split at h
    · contradiction
    rename_i ret entered
    obtain ⟨t, rest, result⟩ := checkedReturn h
    exact ⟨t, ⟨u, ret, .ofQuietStep go, entered, rest⟩, result⟩

def checkThen (body site callee fuel : Nat) (s : State) (finish : State → Option α) : Option α :=
  checkThenUsing .empty body site callee fuel s finish

theorem ofCheckThen (h : checkThen body site callee fuel s finish = some out) :
    ∃ t, Call body site callee s t ∧ finish t = some out :=
  ofCheckThenUsing (chunk := .empty) h

/-- The budget includes call dispatch. Stop at the first return, even
when the caller immediately invokes the same function again. -/
def check (body site callee fuel : Nat) (s : State) : Option State :=
  checkThen body site callee fuel s some

theorem ofCheck (h : check body site callee fuel s = some t) :
    Call body site callee s t := by
  obtain ⟨_, call, same⟩ := ofCheckThen h
  cases same
  exact call

theorem ofCheckSome (h : (check body site callee fuel s).isSome = true) :
    Call body site callee s ((check body site callee fuel s).get h) :=
  .ofCheck (Option.some_get h).symm

end Call

/-- Preconditions and postconditions can refer to the entire runtime.
The caller need only use the facts supplied by the postcondition. -/
def Contract (body site callee : Nat) (pre : State → Prop) (post : State → State → Prop) : Prop :=
  ∀ s, pre s → ∃ t, Call body site callee s t ∧ post s t

theorem Continuation.ofCall {post : State → Prop}
    (call : ∃ t, Call body site callee s t ∧ post t)
    (rest : ∀ t, post t → Continuation body site pending t) :
    Continuation body site pending s := by
  obtain ⟨t, segment, valid⟩ := call
  exact segment.resume (rest t valid)

theorem Contract.resume {pre : State → Prop} {post : State → State → Prop}
    (contract : Contract body site callee pre post) (requires : pre s)
    (rest : ∀ t, post s t → Continuation body site pending t) :
    Continuation body site pending s :=
  .ofCall (contract s requires) rest

def fromEntry (p : Program) (body site : Nat) (world : FFI.World) (fuel : Nat)
    (args : List Value := []) : Option (List Nat × State) :=
  match init p args world with
  | .running s => approach body site fuel [] s
  | .stopped _ => none

theorem Visits.fromEntry {p : Program} {world : FFI.World} {args : List Value}
    (reached : Assertion.fromEntry p body site world fuel args = some (pending, s))
    (rest : Continuation body site pending s) :
    ∃ first, init p args world = .running first ∧ Visits body site first := by
  unfold Assertion.fromEntry at reached
  cases start : init p args world <;> rw [start] at reached
  · exact ⟨_, rfl, (Continuation.ofApproach reached rest).1⟩
  · contradiction

end Assertion

open Assertion

theorem AssertionHoldsAt.ofApproach {p : Program} {body site fuel : Nat} {world : FFI.World}
    {pending : List Nat} {s : State}
    (reached : fromEntry p body site world fuel = some (pending, s))
    (rest : Continuation body site pending s)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world := by
  obtain ⟨_, start, visits⟩ := Visits.fromEntry reached rest
  exact .noArgs start visits empty present

theorem AssertionHoldsAt.ofApproachSome {p : Program} {body site fuel : Nat} {world : FFI.World}
    (reached : (fromEntry p body site world fuel).isSome = true)
    (rest : let cut := (fromEntry p body site world fuel).get reached
            Continuation body site cut.1 cut.2)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world :=
  .ofApproach (Option.some_get reached).symm rest empty present

end SomeLang.Runtime
