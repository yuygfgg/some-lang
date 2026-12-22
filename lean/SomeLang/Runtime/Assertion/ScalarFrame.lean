import SomeLang.Runtime.Assertion.Backward

/-!
Outside a pending evaluation an arithmetic fault or a failed assertion
ends the path. Keep the operand reads, destination effects and scheduling
of each successful step. The caller must prove the continuation for
every scalar that could replace a computed result.
-/

namespace SomeLang.Runtime.Assertion.ScalarFrame

open SomeLang.Runtime.Assertion.Local (bind_eval)
open Backward

private def arithmetic : Op → Bool
  | .unary .. | .binary .. | .convert .. => true
  | _ => false

def ready (s : State) : Bool :=
  match s.stack, s.currentOp? with
  | f :: _, some op => s.extra.ready.toList.isEmpty && f.work.isEmpty && arithmetic op
  | _, _ => false

def other (body site : Nat) (s : State) : Bool :=
  match s.stack, s.currentOp? with
  | f :: _, some (.proofAssert id _) =>
    s.extra.ready.toList.isEmpty && f.work.isEmpty && (f.body != body || id != site)
  | _, _ => false

private def supply (op : Op) (v : Value) : Eval Unit := do
  if let some p := destination? op then
    if p.projections.isEmpty then
      if ← prepareDestination (← resolve p) then
        unless ← flush Extensions.hooks do return
  match op with
  | .unary _ a p | .convert a _ p =>
    let _ ← scalar a
    install (← resolve p) (.scalar v)
  | .binary _ a b p =>
    let _ ← scalar a
    let _ ← scalar b
    install (← resolve p) (.scalar v)
  | .proofAssert _ a => let _ ← scalar a
  | _ => throw .invalidPoint
  if (← top).work.isEmpty then advance
  else updateTop fun f => { f with work := f.work ++ [.advance] }

-- Only a successful execution needs a witness. The same witness must
-- reproduce the complete post-instruction state, including queued work.
private def Covers (action : Eval Unit) (choices : Value → Eval Unit) : Prop :=
  ∀ ⦃s t : State⦄, action s = .ok ((), t) → ∃ v, choices v s = .ok ((), t)

private theorem Covers.bind {α : Type} (action : Eval α) (k : α → Eval Unit)
    (choices : α → Value → Eval Unit) (next : ∀ a, Covers (k a) (choices a)) :
    Covers (action >>= k) (fun v => action >>= fun a => choices a v) := by
  intro s t move
  simp only [bind_eval] at move ⊢
  split at move <;> try contradiction
  rename_i a u done
  exact next a move

private theorem Covers.branch (p : Prop) [Decidable p] (a b : Eval Unit) (x y : Value → Eval Unit)
    (yes : Covers a x) (no : Covers b y) :
    Covers (if p then a else b) (fun v => if p then x v else y v) := by
  by_cases h : p <;> simp [h, yes, no]

private theorem Covers.same (action : Eval Unit) : Covers action (fun _ => action) :=
  fun _ _ move => ⟨.unit, move⟩

private theorem Covers.numeric (r : Except Fault Value) (k : Value → Eval Unit) :
    Covers (liftFault r >>= k) k := by
  intro s t move
  cases r with
  | error => contradiction
  | ok v => exact ⟨v, move⟩

private theorem supplied {op : Op} (ok : arithmetic op) :
    Covers (operation Extensions.hooks op) (supply op) := by
  -- Both actions share all effects except the pure numeric calculation.
  cases op <;> try contradiction
  all_goals
    change Covers _ (fun v => supply _ v)
    simp only [operation, supply, destination?]
    repeat' first | apply Covers.numeric | apply Covers.same | apply Covers.branch |
      apply Covers.bind | intro

private theorem checked (id : Nat) (a : Operand) :
    Covers (operation Extensions.hooks (.proofAssert id a)) (supply (.proofAssert id a)) := by
  intro s t move
  refine ⟨.unit, ?_⟩
  simp only [operation, supply, destination?, condition, bind_eval] at move ⊢
  cases read : scalar a s with
  | error => rw [read] at move; contradiction
  | ok pair =>
    obtain ⟨v, u⟩ := pair
    rw [read] at move
    cases v <;> try contradiction
    rename_i b
    cases b <;> first | contradiction | simpa [Local.pure_eval, bind_eval] using move

def returned (s : State) (v : Value) : Status :=
  match s.stack, s.currentOp? with
  | f :: _, some op => after s f (supply op v)
  | _, _ => .stopped (.failed s.point .invalidPoint)

private theorem resume {s : State} {post : State → Prop} {f : Frame} {fs : List Frame} {op : Op}
    (stack : s.stack = f :: fs) (here : s.currentOp? = some op) (clear : f.work.isEmpty)
    (covered : Covers (operation Extensions.hooks op) (supply op))
    (rest : ∀ v, wlp post (returned s v)) : wlp post (step s) := by
  apply wlp_iff.mpr
  intro t move
  rw [step_eq_after_op (f := f) (by simp [stack]) (List.isEmpty_iff.mp clear) here] at move
  obtain ⟨_, actual, replace⟩ := after_running move
  obtain ⟨v, matchOp⟩ := covered actual
  exact wlp_iff.mp (rest v) t (by simpa [returned, stack, here] using replace _ matchOp)

theorem back {body site : Nat} {s : State} {post : State → Prop} (ok : ready s = true)
    (rest : ∀ v, wlp post (returned s v)) : Back body site post s := by
  unfold ready at ok
  split at ok <;> try contradiction
  rename_i f fs op stack here
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨alone, clear⟩, supported⟩ := ok
  apply Back.silent alone _ (resume stack here clear (supplied supported) rest)
  cases op <;> first | contradiction | simp [event, observe, stack, here]

theorem visits {body site : Nat} {s : State} (ok : ready s = true)
    (rest : ∀ v, wlp (Visits body site) (returned s v)) : Visits body site s :=
  visits_iff.mpr (back ok rest)

theorem other_visits {body site : Nat} {s : State} (h : other body site s = true)
    (rest : ∀ v, wlp (Visits body site) (returned s v)) : Visits body site s := by
  unfold other at h
  split at h <;> try contradiction
  rename_i f fs id a stack here
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨alone, clear⟩, different⟩ := h
  apply visits_iff.mpr
  apply Back.silent alone _ (resume stack here clear (checked id a) rest)
  rcases different with diff | diff <;> simp [event, observe, stack, here, diff]

end SomeLang.Runtime.Assertion.ScalarFrame
