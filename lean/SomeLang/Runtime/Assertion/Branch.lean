import SomeLang.Runtime.Assertion.Backward

/-!
Outside a pending evaluation, check both branch targets without computing
the guard. Keep the operand read and all effects of a successful jump.
-/

namespace SomeLang.Runtime.Assertion.Branch
open Backward
open SomeLang.Runtime.Assertion.Local (bind_eval pure_eval)

def ready (s : State) : Bool :=
  match s.stack, s.currentOp?, s.currentTerm? with
  | f :: _, none, some (.branch ..) => s.extra.ready.toList.isEmpty && f.work.isEmpty
  | _, _, _ => false

private def choose (arg : Operand) (yes no : Nat) (b : Bool) : Eval Unit := do
  let _ ← scalar arg
  if b then jump yes else jump no

def returned (s : State) (b : Bool) : Status :=
  match s.stack, s.currentTerm? with
  | f :: _, some (.branch arg yes no) => after s f (choose arg yes no b)
  | _, _ => .stopped (.failed s.point .invalidPoint)

private theorem chosen {arg : Operand} {yes no : Nat} {s t : State}
    (move : terminator Extensions.hooks (.branch arg yes no) s = .ok ((), t)) :
    ∃ b, choose arg yes no b s = .ok ((), t) := by
  simp only [terminator, condition, bind_eval] at move
  cases read : scalar arg s with
  | error => rw [read] at move; contradiction
  | ok pair =>
    obtain ⟨v, u⟩ := pair
    rw [read] at move
    cases v <;> try contradiction
    rename_i b
    exact ⟨b, by simpa [choose, bind_eval, read, pure_eval] using move⟩

theorem back {body site : Nat} {s : State} {post : State → Prop} (h : ready s = true)
    (rest : ∀ b, wlp post (returned s b)) : Back body site post s := by
  unfold ready at h
  split at h <;> try contradiction
  rename_i f fs arg yes no stack op here
  obtain ⟨alone, clear⟩ := Bool.and_eq_true_iff.mp h
  apply Back.silent alone
  · simp [event, observe, stack, op]
  apply wlp_iff.mpr
  intro t move
  rw [step_eq_after_term (f := f) (by simp [stack]) (List.isEmpty_iff.mp clear) op here] at move
  obtain ⟨_, actual, replace⟩ := after_running move
  obtain ⟨b, jump⟩ := chosen actual
  exact wlp_iff.mp (rest b) t (by simpa [returned, stack, here] using replace _ jump)

theorem visits {body site : Nat} {s : State} (h : ready s = true)
    (rest : ∀ b, wlp (Visits body site) (returned s b)) : Visits body site s :=
  visits_iff.mpr (back h rest)

end SomeLang.Runtime.Assertion.Branch
