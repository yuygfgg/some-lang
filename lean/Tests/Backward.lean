import SomeLang.Runtime.Assertion.Branch
import SomeLang.Runtime.Assertion.ScalarFrame

/-! Test the two fixed points and the effects of abstracting results and guards. -/

namespace SomeLang.Runtime.Assertion.BackwardTests
open Backward

example (out : Outcome) (Q : State → Prop) :
    wlp Q (.stopped out) ∧ ¬wp Q (.stopped out) := ⟨trivial, id⟩

private def loop : State where
  program := { entry := 0, layouts := [], bodies := [
    { locals := [], entry := 0, returnLocal := 0, blocks := [⟨[], .goto 0⟩] }] }
  stack := [{id := 0, body := 0, block := 0, locals := #[]}]

-- No visit can start in this loop. A pending visit cannot finish there.
example : Visits 0 0 loop ∧ ¬MustFinish 0 0 0 loop := by
  constructor
  · apply visits_iff_invariant.mpr
    refine ⟨(· = loop), rfl, ?_⟩
    rintro _ rfl
    exact Back.silent rfl rfl rfl
  · intro h
    let σ : Schedule := fun _ => none
    have done := evaluatesTo_iff.mp h σ (fun _ _ _ => trivial) (.inr ⟨0, fun _ _ => rfl⟩)
    let I := fun s τ => τ = σ → s ≠ loop
    have closed : ∀ s τ, Progress 0 0 0 true I s τ → I s τ := by
      rintro s τ (hit | ⟨_, post⟩) rfl rfl
      · contradiction
      · exact post rfl rfl
    exact finish_iff_induction.mp done I closed rfl rfl

-- A frame rule transfers only the facts about preserved storage.
example (s : State) (r : Status) (i : Nat) (same : ∀ t, r = .running t →
    t.cells.get? i = s.cells.get? i) (live : (s.cells.get? i).any Cell.live) :
    wlp (fun t => (t.cells.get? i).any Cell.live = true) r :=
  wlp_frame (fun t => t.cells.get? i) (P := fun c => c.any Cell.live = true) same live

private def before (i : Nat) : State :=
  let p : Program := { entry := 0, layouts := [], bodies := [{
    locals := [⟨.bool, .binding⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 2
    blocks := [⟨[.storageLive 0, .storageLive 1, .constant (.bool true) 0,
      .unary .not (.local 0) 1, .proofStart 0, .proofAssert 0 (.local i)], .abort⟩] }] }
  ((fromEntry p 0 0 {} 3).getD ([], default)).2

-- Both possible results leave the source intact. Reading the destination
-- exposes the false case and prevents the caller from ignoring the result.
private def check (i : Nat) (b : Bool) :=
  scan 0 0 3 [] (ScalarFrame.returned (before i) (.bool b))

#guard ScalarFrame.ready (before 0)
#guard (check 0 false).isNone
#guard (check 0 true).isNone
#guard check 1 false == some (.failed (.assertionFailed 0))
#guard (check 1 true).isNone

-- A different assertion may fail before reaching the selected site.
-- Its abstract successor still reads the operand and advances on success.
private def marker (i : Nat) : State :=
  ((fromEntry (before i).program 0 1 {} 5).getD ([], default)).2

#guard !ScalarFrame.other 0 0 (marker 1)
#guard ScalarFrame.other 0 1 (marker 1)
#guard ScalarFrame.other 1 0 (marker 1)
#guard match ScalarFrame.returned (marker 1) .unit with
  | .running t => t.point.operation == 6
  | _ => false
#guard match ScalarFrame.returned (marker 3) .unit with
  | .stopped (.failed _ .unknownLocal) => true
  | _ => false

-- The actual guard selects the abort. Abstracting it also exposes the
-- false assertion on the other arm, so the rule must check both arms.
private def fork (arg : Operand) : State :=
  { loop with program := { entry := 0, layouts := [], bodies := [{
      locals := [], entry := 0, returnLocal := 0
      blocks := [⟨[], .branch arg 1 2⟩,
        ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool false))], .abort⟩, ⟨[], .abort⟩] }] } }

private def branch := fork (.constant (.bool false))

#guard Branch.ready branch
#guard !Branch.ready loop
#guard (scan 0 0 3 [] (step branch)).isNone
#guard (scan 0 0 3 [] (Branch.returned branch false)).isNone
#guard scan 0 0 3 [] (Branch.returned branch true) == some (.failed (.assertionFailed 0))
#guard match Branch.returned (fork (.local 0)) true with
  | .stopped (.failed _ .unknownLocal) => true
  | _ => false

end SomeLang.Runtime.Assertion.BackwardTests
