import SomeLang.Proof.Assertion
import SomeLang.Runtime.Safety

/-! A certified region may stop only outside a pending visit. -/

namespace SomeLang.Runtime.Assertion.RegionTests

-- The precondition reads a terminator. It never executes the callee.
private def abortHere : CheckRegion := fun _ _ callee s =>
  match s.stack, s.currentOp?, s.currentTerm? with
  | f :: _, none, some .abort => f.body == callee && f.work.isEmpty && s.extra.ready.toList.isEmpty
  | _, _, _ => false

private theorem abortHere_sound : TerminalSummary abortHere := by
  constructor
  intro body site callee s ok
  unfold abortHere at ok
  split at ok
  · rename_i f fs stack op term
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
    have stop : step s = .stopped (.failed s.point (.abort .sourceAbort)) := by
      simp [step, transition, terminator, top, get, getThe, MonadStateOf.get, bind, StateT.bind,
        StateT.get, pure, Except.pure, Except.bind, StateT.pure, stack, ok.1.2, op, term]
      rfl
    apply Region.ofStep
    apply RegionStep.sole (List.isEmpty_iff.mpr ok.2)
    · simp [event, observe, stack, op]
    · intro t move; rw [stop] at move; contradiction
  · contradiction

private def stop : Body :=
  ⟨[⟨.unit, .returnValue⟩], 0, 0, [⟨[], .abort⟩]⟩

private def caller (ops : List Op) (callee : Nat) : Body :=
  ⟨[⟨.unit, .returnValue⟩], 0, 0, [⟨.storageLive 0 :: ops, .call (.direct callee) [] 0 1⟩, ⟨[], .ret⟩]⟩

private def passed := [Op.proofStart 0, .proofAssert 0 (.constant (.bool true))]
private def first : Program := { entry := 0, bodies := [caller passed 1, stop], layouts := [] }
private def second : Program := { entry := 1, bodies := [stop, caller (passed ++ passed) 0], layouts := [] }

-- Different caller graphs share a terminal theorem. The last unit of
-- fuel pays for the theorem, including its check of the callee.
private def check (p : Program) (callee fuel : Nat) :=
  inspectWith (calls [Rule.ofTerminal abortHere_sound (some callee)] p.entry 0) p fuel

private theorem fromFirst : AssertionHoldsAt first 0 0 := by
  some_auto fuel 5 using [abortHere_sound]

private theorem fromSecond : AssertionHoldsAt second 1 0 := by
  some_auto fuel 7 using [abortHere_sound]

example : check first 1 4 = some .exhausted := by decide +kernel
private def dispatched := ((fromEntry first 0 0 {} 4).getD ([], default)).2
example : ((Rule.ofTerminal abortHere_sound (some 0) 0 0).apply [] dispatched).isNone :=
  by decide +kernel
example : ((Rule.ofTerminal abortHere_sound (some 1) 0 0).apply [] dispatched).isSome :=
  by decide +kernel

run_cmd Lean.Elab.Command.liftCoreM do
  for name in [``fromFirst, ``fromSecond] do
    let .thmInfo proof ← Lean.getConstInfo name | throwError "missing assertion proof"
    unless proof.value.getUsedConstants.contains ``abortHere_sound do
      throwError "expected the same terminal theorem in both callers"

-- The identical abort inside a pending evaluation cannot close the goal.
private def interrupted : Program :=
  { first with bodies := [caller [.proofStart 0] 1, stop] }

example : check interrupted 1 10 = some (.failed (.abort .sourceAbort)) := by decide +kernel
example : inspect interrupted 0 0 10 = some (.failed (.abort .sourceAbort)) := by decide +kernel

-- A silent loop needs no termination argument when no visit is pending.
private def loop : State :=
  { program := { entry := 0, layouts := [], bodies := [{ stop with blocks := [⟨[], .goto 0⟩] }] }
    stack := [{ id := 0, body := 0, block := 0, locals := #[] }] }

example : Visits 0 0 loop := by
  apply Region.close
  apply Region.ofInvariant (· = loop) rfl
  rintro _ rfl
  apply RegionStep.sole rfl rfl
  intro t move
  have same : step loop = .running loop := rfl
  rw [same] at move
  exact .inl (Status.running.inj move).symm

-- A second runnable task can reach the target, even if the current
-- task would silently loop forever in isolation.
private def competing : State :=
  let child : Frame := {id := 1, body := 1, block := 0, locals := #[]}
  let marked : Body := {stop with blocks := [⟨passed, .abort⟩]}
  { loop with
    program.bodies := loop.program.bodies ++ [marked]
    extra.tasks := loop.extra.tasks.insert 1 {stack := [child]}
    extra.ready := {front := [1]} }

example : ¬ Region 1 0 competing (fun _ => False) := by
  intro h
  have legal : LegalChoice competing (some 1) := by
    show 1 ∈ competing.extra.runnable
    decide +kernel
  have seen : event 1 0 competing (some 1) = .start 1 := rfl
  have silent := (h.step _ legal).1
  rw [seen] at silent
  contradiction

private def reply (short : Bool) := FFI.Data.int (if short then 1 else 2)

private def request (progress : FFI.Progress) (short : Bool) : State :=
  let p : Program := {
    entry := 0, layouts := []
    bodies := [⟨[⟨.int .i64, .returnValue⟩], 0, 0, [
      ⟨[.storageLive 0], .external ⟨"write", ⟨[], .int .i64⟩, []⟩⟩,
      ⟨[], .abort⟩]⟩] }
  let world : FFI.World := {
    bindings := [("write", ⟨fun _ _ => .ret (reply short), false⟩)]
    oracle := { progress := fun _ => progress, sample := default } }
  ((fromEntry p 0 0 world 1).getD ([], default)).2

-- Check stop, wait, and both successful transfer lengths. Each normal
-- exit must expose the new history and the actual continuation.
private theorem replies (progress : FFI.Progress) (short : Bool) :
    Region 0 0 (request progress short) (fun t =>
      t.world.cursor = 1 ∧ t.world.history = [⟨"write", [], reply short⟩] ∧
      abortHere 0 0 0 t = true) := by
  apply Region.ofStep
  apply RegionStep.sole rfl rfl
  intro t move
  cases progress <;> cases short <;> first | contradiction | cases move; exact ⟨rfl, rfl, rfl⟩

example (progress : FFI.Progress) (short : Bool) : Visits 0 0 (request progress short) :=
  ((replies progress short).bind fun _ out => abortHere_sound.valid out.2.2).close

private def malformed : State :=
  let s := request .respond false
  { s with world.bindings := [("write", ⟨fun _ _ => .invalid, false⟩)] }

-- Even a malformed reply outside the expression ends this path.
private theorem terminal : Region 0 0 malformed (fun _ => False) := by
  apply Region.ofStep
  apply RegionStep.sole rfl rfl
  intro t move
  have failed : step malformed = .stopped (.failed malformed.point .foreignContract) := rfl
  rw [failed] at move
  contradiction

example : Visits 0 0 malformed ∧ ¬ValidExecution malformed := by
  refine ⟨terminal.close, ?_⟩
  intro safe
  have stepOk := safe _ .refl none trivial
  have failed : step malformed = .stopped (.failed malformed.point .foreignContract) := rfl
  rw [failed] at stepOk
  contradiction

end SomeLang.Runtime.Assertion.RegionTests
