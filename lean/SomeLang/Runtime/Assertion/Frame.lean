import SomeLang.Runtime.Assertion.Backward
import SomeLang.Runtime.Assertion.Summary

/-!
A frame rule can leave the result of a computation unknown. The caller
must establish its postcondition for every possible result. The rule
never discharges an evaluation that has already started.
-/

namespace SomeLang.Runtime.Assertion
open Backward

/-- The check and the postcondition refer to the original runtime state.
The proof must cover any visits inside the summarized code as well. -/
structure FrameSummary {α : Type} (check : CheckRegion) (after : State → α → Status) : Prop where
  valid : ∀ {body site callee s}, check body site callee s = true →
    (∀ x, wlp (Visits body site) (after s x)) → Visits body site s
  inhabited : Nonempty α := by infer_instance

variable {α : Type} {body site : Nat}

-- Encode a universal premise as a single symbolic successor. If any
-- result violates the postcondition, the chosen result does so too.
private noncomputable def witness [Nonempty α] (body site : Nat) (out : α → Status) : α :=
  Classical.epsilon fun x => ¬ wlp (Visits body site) (out x)

private theorem allResults [Nonempty α] {out : α → Status}
    (ok : wlp (Visits body site) (out (witness body site out))) :
    ∀ x, wlp (Visits body site) (out x) := by
  intro x
  apply Classical.byContradiction
  intro bad
  have counterexample : ∃ y, ¬ wlp (Visits body site) (out y) := ⟨x, bad⟩
  exact Classical.epsilon_spec counterexample ok

private def successor : Status → Next
  | .running s => .resume s
  | .stopped _ => .done

private theorem successor_valid {st : Status}
    (ok : (successor st).requires body site []) : wlp (Visits body site) st := by
  cases st with
  | running => exact ok.1
  | stopped => trivial

-- A liberal precondition can discharge only a path with no unfinished visit.
private def ofWlp (run : Nat → Nat → State → Option Status)
    (sound : ∀ {body site s r}, run body site s = some r →
      wlp (Visits body site) r → Visits body site s) : Rule :=
  fun body site => {
    apply := fun pending s =>
      if pending.isEmpty then (run body site s).map successor else none
    resume := by
      intro s result pending found rest
      split at found
      · rename_i clear
        obtain ⟨r, ok, rfl⟩ := Option.map_eq_some_iff.mp found
        cases List.isEmpty_iff.mp clear
        exact ⟨sound ok (successor_valid rest), by simp⟩
      · contradiction }

/-- Use the current body as the dispatch key. The summary checks the
actual instruction. A failed check leaves the ordinary step available. -/
noncomputable def Rule.ofFrame {check : CheckRegion} {after : State → α → Status}
    (h : FrameSummary check after) (callee : Option Nat) : Rule :=
  letI := h.inhabited
  ofWlp (fun body site s =>
    let id := s.point.body
    if callee.all (· == id) && check body site id s then
      some (after s (witness body site (after s)))
    else none) (by
      intro body site s r found rest
      dsimp only at found
      split at found <;> try contradiction
      rename_i ok
      cases found
      exact h.valid (Bool.and_eq_true_iff.mp ok).2 (allResults rest))

private def closed (rule : Shortcut body site) : Status → Bool
  | .stopped _ => true
  | .running t =>
    match rule.apply [] t with
    | some .done => true
    | _ => false

private theorem closed_valid {rule : Shortcut body site} {r : Status}
    (ok : closed rule r = true) : wlp (Visits body site) r := by
  cases r with
  | stopped => trivial
  | running t =>
    simp only [closed] at ok
    split at ok <;> try contradiction
    rename_i found
    exact (rule.resume found trivial).1

/-- Discharge one successor with a terminal rule. Continue from the
other one without assuming that the guard selects either side. -/
def Rule.ofBranch {check : CheckRegion} {after : State → Bool → Status}
    (h : FrameSummary check after) (terminal : Rule) : Rule :=
  ofWlp (fun body site s =>
    if check body site s.point.body s then
      if closed (terminal body site) (after s true) then some (after s false)
      else if closed (terminal body site) (after s false) then some (after s true)
      else none
    else none) (by
      intro body site s r found rest
      split at found <;> try contradiction
      rename_i ok
      apply h.valid ok
      split at found
      · rename_i done
        cases found
        intro b
        cases b
        · exact rest
        · exact closed_valid done
      split at found <;> try contradiction
      rename_i done
      cases found
      intro b
      cases b
      · exact closed_valid done
      · exact rest)

end SomeLang.Runtime.Assertion
