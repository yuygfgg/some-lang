import SomeLang.Runtime.Assertion.Segment
import Lean.Elab.Tactic

/-! A bounded scan can certify a nonterminating execution when it finds
a repeated machine state. All legal choices must agree at every step.
No unfinished evaluation may cross the cut. -/

namespace SomeLang.Runtime.Assertion

/-- A segment ends at a running state with no pending evaluations. -/
def segment (body site n : Nat) (pending : List Nat) (s : State) : Option State :=
  match approach body site n pending s with
  | some ([], t) => some t
  | _ => none

variable {body site n : Nat} {pending : List Nat} {s cut : State} {choice : Option Nat}

private theorem segment_iff :
    segment body site n pending s = some cut ↔
      approach body site n pending s = some ([], cut) := by
  unfold segment
  cases approach body site n pending s with
  | none => simp
  | some pair =>
    rcases pair with ⟨_ | _, t⟩ <;> simp

private theorem segment_step (h : segment body site (n + 1) pending s = some cut)
    (legal : LegalChoice s choice) :
    ∃ next t, track site pending (event body site s choice) = .ok next ∧
      step s choice = .running t ∧ segment body site n next t = some cut := by
  obtain ⟨next, u, seen, moved, remaining⟩ := approach_step (segment_iff.mp h) legal
  exact ⟨next, u, seen, moved, segment_iff.mpr remaining⟩

private theorem pending_finishes {id : Nat} (h : segment body site n pending s = some cut)
    (active : id ∈ pending) : MustFinish body site id s := by
  induction n generalizing pending s id with
  | zero =>
    rw [segment_iff, approach] at h
    cases h
    contradiction
  | succ n ih =>
    apply MustFinish.ofTrack active
    intro choice legal
    obtain ⟨next, t, record, move, rest⟩ := segment_step h legal
    exact ⟨next, record, fun _ owed => ⟨t, move, ih rest owed⟩⟩

/-- A loop header can lead to a verified exit or another header. Each
back edge must take at least one step and finish every pending check. -/
theorem Visits.ofLoop (header : State → Prop) (start : header s)
    (advance : ∀ u, header u → Visits body site u ∨
      ∃ k t, approach body site (k + 1) [] u = some ([], t) ∧ header t) :
    Visits body site s := by
  let inv (u : State) := Visits body site u ∨
    ∃ k active t, segment body site (k + 1) active u = some t ∧ header t
  have enter {u} (h : header u) : inv u := by
    rcases advance u h with done | ⟨k, t, step, next⟩
    · exact .inl done
    · exact .inr ⟨k, [], t, segment_iff.mpr step, next⟩
  apply Visits.ofInvariant inv (enter start)
  · rintro u choice v (done | ⟨k, active, t, path, next⟩) legal moved
    · exact .inl fun w reached => done w (Reachable.trans (.next .refl legal moved) reached)
    obtain ⟨pending, w, _, move, rest⟩ := segment_step path legal
    rw [move] at moved
    cases moved
    cases k with
    | zero =>
      rw [segment_iff, approach] at rest
      cases rest
      exact enter next
    | succ k => exact .inr ⟨k, pending, t, rest, next⟩
  · rintro u choice (done | ⟨_, _, _, h, _⟩) legal
    · exact done u .refl choice legal
    obtain ⟨_, t, record, move, rest⟩ := segment_step h legal
    exact Tracks.accepted ⟨_, record, fun _ owed => ⟨t, move, pending_finishes rest owed⟩⟩

/-- A repeated state is a loop with one possible header. -/
theorem Visits.ofCycle {period : Nat} (beforeCut : segment body site n [] s = some cut)
    (cycle : segment body site (period + 1) [] cut = some cut) : Visits body site s := by
  have visits : Visits body site cut := by
    apply Visits.ofLoop (· = cut) rfl
    intro u same
    subst u
    exact .inr ⟨period, cut, segment_iff.mp cycle, rfl⟩
  exact (Continuation.ofApproach (segment_iff.mp beforeCut)
    ⟨visits, by simp⟩).1

def cutAfter (p : Program) (body site : Nat) (world : FFI.World) (steps : Nat) : Option State :=
  match init p [] world with
  | .running s => segment body site steps [] s
  | .stopped _ => none

/-- A cycle takes one step and `more` additional steps. Heap cells, caller
frames, suspended tasks and the external world all return to their exact
values at the cut. -/
theorem ofCycle {p : Program} {body site : Nat} {world : FFI.World} (before more : Nat)
    (reached : (cutAfter p body site world before).isSome = true)
    (loop : (cutAfter p body site world before).bind (segment body site (more + 1) []) =
      cutAfter p body site world before)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world := by
  unfold cutAfter at reached loop
  cases start : init p [] world <;> simp only [start] at reached loop
  · rename_i initial
    cases h : segment body site before [] initial <;> rw [h] at reached loop
    · contradiction
    exact .noArgs start (.ofCycle h loop) empty present
  · contradiction

-- A repeated MIR point suggests a cut. The proof still checks every step
-- of both segments and compares their complete final states.
private def suggest (p : Program) (body site : Nat) (world : FFI.World) (fuel : Nat) :
    Option (Nat × Nat) := Id.run do
  let .running first := init p [] world | return none
  let mut s := first
  let mut pending := []
  let mut seen : List (Point × Nat) := []
  let mut candidate := none
  for i in [:fuel + 1] do
    if pending.isEmpty && s.point.operation == 0 then
      if let some previous := seen.lookup s.point then
        candidate := some (previous, i - previous - 1)
      seen := (s.point, i) :: seen
    if i == fuel then break
    let some (next, t) := approach body site 1 pending s | return none
    pending := next
    s := t
  return candidate

open Lean Elab Tactic Meta

/-- Ask the kernel to check a candidate found within the scan bound. -/
def tryCycle (program body site world : Expr) (fuel : Nat) : TacticM Bool := do
  let env ← getEnv
  let ctx ← getLCtx
  let result := mkApp5 (mkConst ``suggest) program body site world (mkRawNatLit fuel)
  let .ok value := Kernel.whnf env ctx result | return false
  let_expr Option.some _ pair := value | return false
  let .ok pair := Kernel.whnf env ctx pair | return false
  let_expr Prod.mk _ _ start count := pair | return false
  let .ok start := Kernel.whnf env ctx start | return false
  let .ok count := Kernel.whnf env ctx count | return false
  let some before := start.rawNatLit? | return false
  let some more := count.rawNatLit? | return false
  let cut := mkApp5 (mkConst ``cutAfter) program body site world (mkRawNatLit before)
  let rule := mkApp6 (mkConst ``ofCycle) program body site world (mkRawNatLit before) (mkRawNatLit more)
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let empty ← mkEqRefl (← mkListLit (mkConst ``Ty) [])
  let proof := mkApp4 rule yes (← mkEqRefl cut) empty yes
  let .ok type := Kernel.check env ctx proof | return false
  let .ok true := Kernel.isDefEq env ctx type (← getMainTarget) | return false
  (← getMainGoal).assign proof
  replaceMainGoal []
  return true

end SomeLang.Runtime.Assertion
