import SomeLang.Runtime.Assertion.Local.Access

/-!
Predicate transformers for the heap runtime. Outside a visit, a stopped
path has no more obligations. After a start, the first matching event
must be a result. Evaluate progress on each legal, fair schedule separately.
-/

namespace SomeLang.Runtime.Assertion.Backward

/-- A continuing path must satisfy the postcondition. -/
def wlp (post : State → Prop) : Status → Prop
  | .running t => post t
  | .stopped _ => True

/-- An unfinished expression needs a successor as well as its postcondition. -/
def wp (post : State → Prop) : Status → Prop
  | .running t => post t
  | .stopped _ => False

variable {body site activation : Nat} {s t : State} {σ : Schedule}
  {Q : State → Prop} {r : Status} {value : Bool}

theorem wlp_iff : wlp Q r ↔ ∀ t, r = .running t → Q t := by
  cases r <;> simp [wlp]

theorem wp_iff : wp Q r ↔ ∃ t, r = .running t ∧ Q t := by
  cases r <;> simp [wp]

theorem wlp_true (r : Status) : wlp (fun _ => True) r :=
  wlp_iff.mpr fun _ _ => trivial

/-- Preserve a predicate on the part of the state the caller observes.
Only running successors need to retain that observation. -/
theorem wlp_frame {α : Type} (read : State → α) {P : α → Prop}
    (same : ∀ t, r = .running t → read t = read s) (holds : P (read s)) :
    wlp (fun t => P (read t)) r :=
  wlp_iff.mpr fun t moved => (same t moved).symm ▸ holds

/-- Check new starts and propagate the requirements of all later visits. -/
def Back (body site : Nat) (post : State → Prop) (s : State) : Prop :=
  ∀ c, LegalChoice s c → Accepted body site s c ∧ wlp post (step s c)

theorem Back.sole (alone : s.extra.ready.toList.isEmpty = true)
    (accepted : Accepted body site s none) (post : wlp Q (step s)) :
    Back body site Q s := by
  intro c legal
  obtain ⟨move, seen⟩ := soleChoice (body := body) (site := site) alone legal
  simpa only [Accepted, move, seen] using And.intro accepted post

theorem Back.silent (alone : s.extra.ready.toList.isEmpty = true)
    (noEvent : event body site s none = .other) (post : wlp Q (step s)) :
    Back body site Q s :=
  .sole alone (by simp [Accepted, noEvent]) post

theorem visits_iff : Visits body site s ↔ Back body site (Visits body site) s := by
  constructor
  · intro visits c legal
    refine ⟨visits s .refl c legal, wlp_iff.mpr ?_⟩
    intro t move u reached
    exact visits u (Reachable.trans (.next .refl legal move) reached)
  · intro back
    exact Visits.ofStep fun c legal => ⟨(back c legal).1, wlp_iff.mp (back c legal).2⟩

/-- Visits is the greatest fixed point of Back. An invariant may
include an infinite run that never reaches another start. -/
theorem visits_iff_invariant : Visits body site s ↔
    ∃ I : State → Prop, I s ∧ ∀ u, I u → Back body site I u := by
  constructor
  · exact fun h => ⟨Visits body site, h, fun _ => visits_iff.mp⟩
  · rintro ⟨I, start, keep⟩
    exact Visits.ofInvariant I start
      (fun u c t inside legal => wlp_iff.mp (keep u inside c legal).2 t)
      (fun u c inside legal => (keep u inside c legal).1)

/-- The least fixed point for a single schedule. A finite derivation
ends at the matching result and cannot cross another matching event. -/
inductive Finish (body site activation : Nat) (value : Bool) : State → Schedule → Prop
  | hit {s : State} {σ : Schedule} (result : event body site s (σ 0) = .result activation value) :
      Finish body site activation value s σ
  | next {s t : State} {σ : Schedule} (fresh : (event body site s (σ 0)).activation? ≠ some activation)
      (move : step s (σ 0) = .running t) (rest : Finish body site activation value t σ.tail) :
      Finish body site activation value s σ

def Progress (body site activation : Nat) (value : Bool) (post : State → Schedule → Prop)
    (s : State) (σ : Schedule) : Prop :=
  event body site s (σ 0) = .result activation value ∨
    (event body site s (σ 0)).activation? ≠ some activation ∧
    wp (fun t => post t σ.tail) (step s (σ 0))

theorem finish_iff : Finish body site activation value s σ ↔
    Progress body site activation value (Finish body site activation value) s σ := by
  rw [Progress, wp_iff]
  constructor
  · rintro (hit | ⟨fresh, move, rest⟩)
    · exact .inl hit
    · exact .inr ⟨fresh, _, move, rest⟩
  · rintro (hit | ⟨fresh, _, move, rest⟩)
    · exact .hit hit
    · exact .next fresh move rest

theorem finish_iff_induction : Finish body site activation value s σ ↔
    ∀ I : State → Schedule → Prop, (∀ t τ, Progress body site activation value I t τ → I t τ) →
      I s σ := by
  constructor
  · intro h I closed
    induction h with
    | hit result => exact closed _ _ (.inl result)
    | next fresh move _ ih =>
      exact closed _ _ (.inr ⟨fresh, wp_iff.mpr ⟨_, move, ih⟩⟩)
  · exact fun h => h (Finish body site activation value) (fun _ _ => finish_iff.mpr)

private theorem atTime_tail (move : step s (σ 0) = .running t) (n : Nat) :
    atTime body site s σ (n + 1) = atTime body site t σ.tail n := by
  unfold atTime
  rw [trace_tail move]
  rfl

theorem finish_iff_trace : Finish body site activation value s σ ↔
    ∃ k, atTime body site s σ k = .result activation value ∧
      ∀ j < k, (atTime body site s σ j).activation? ≠ some activation := by
  constructor
  · intro done
    induction done with
    | hit result => exact ⟨0, result, by simp⟩
    | next fresh move _ ih =>
      obtain ⟨k, hit, first⟩ := ih
      refine ⟨k + 1, (atTime_tail move k).trans hit, ?_⟩
      rintro (_ | j) hj
      · exact fresh
      rw [atTime_tail move]
      exact first j (Nat.lt_of_succ_lt_succ hj)
  · rintro ⟨k, hit, first⟩
    induction k generalizing s σ with
    | zero => exact .hit hit
    | succ n ih =>
      cases move : step s (σ 0) with
      | running t =>
        refine .next (first 0 (Nat.zero_lt_succ _)) move (ih ?_ ?_)
        · rwa [← atTime_tail move]
        · intro j hj
          rw [← atTime_tail move]
          exact first _ (Nat.succ_lt_succ hj)
      | stopped out =>
        have stuck (j : Nat) : trace s σ (j + 1) = .stopped out := by
          induction j with
          | zero => exact move
          | succ j h => rw [trace, h]
        simp [atTime, stuck] at hit

/-- Fairness restricts schedules before the finite progress proof.
Different schedules can require different numbers of steps. -/
theorem evaluatesTo_iff : EvaluatesTo body site activation s value ↔
    ∀ σ, Legal s σ → Fair s σ → Finish body site activation value s σ := by
  simp only [EvaluatesTo, finish_iff_trace]

theorem accepted_iff {c : Option Nat} : Accepted body site s c ↔
    ∀ id, event body site s c = .start id →
      wp (fun t => ∀ σ, Legal t σ → Fair t σ → Finish body site id true t σ) (step s c) := by
  simp only [Accepted, MustFinish, wp_iff, evaluatesTo_iff]

/-- The same entry conditions suffice in both directions. One invariant
can cover all arguments. Only the progress obligation at a start uses
the least fixed point. -/
theorem assertion_iff {p : Program} {world : FFI.World} :
    AssertionHoldsAt p body site world ↔
      existsStart p body site = true ∧
      (∀ t ∈ parameterTypes p, Independent p t) ∧
      (∃ args, Arguments p args) ∧
      ∃ I : State → Prop,
        (∀ args, Arguments p args → wp I (init p args world)) ∧
        ∀ u, I u → ∀ c, LegalChoice u c →
          (∀ id, event body site u c = .start id →
            wp (fun t => ∀ σ, Legal t σ → Fair t σ → Finish body site id true t σ) (step u c)) ∧
          wlp I (step u c) := by
  simp only [← accepted_iff]
  constructor
  · intro h
    exact ⟨h.present, h.independent, h.inhabited, Visits body site,
      fun args valid => wp_iff.mpr (h.check args valid), fun _ ok => visits_iff.mp ok⟩
  · rintro ⟨present, independent, inhabited, I, start, keep⟩
    refine ⟨present, independent, inhabited, ?_⟩
    intro args valid
    obtain ⟨s, initOk, inside⟩ := wp_iff.mp (start args valid)
    exact ⟨s, initOk, visits_iff_invariant.mpr ⟨I, inside, keep⟩⟩

open SomeLang.Runtime.Assertion.Local (bind_eval pure_eval get_eval)

/-- Put an instruction summary in the runtime's cleanup and dispatch context. -/
def after (s : State) (f : Frame) (op : Eval Unit) : Status :=
  let action : Eval Unit := do
    op
    if (← get).stack.head?.any (fun g => g.id == f.id && !g.work.isEmpty) then
      let _ ← flush Extensions.hooks
  match action s with
  | .error error => .stopped (.failed s.point error)
  | .ok (_, u) =>
    match u.result with
    | some v => .stopped (.returned v u)
    | none =>
      match Extensions.hooks.schedule none u with
      | .ok (_, next) => .running next
      | .error error => .stopped (.failed s.point error)

variable {f : Frame}

theorem step_eq_after_term {term : Term}
    (st : s.stack.head? = some f) (clear : f.work = [])
    (op : s.currentOp? = none) (here : s.currentTerm? = some term) :
    step s = after s f (terminator Extensions.hooks term) := by
  simp only [step, transition, after, top, bind_eval, get_eval, pure_eval, st, clear, op, here,
    List.isEmpty_nil, ↓reduceIte]
  rfl

theorem step_eq_after_op {op : Op}
    (st : s.stack.head? = some f) (clear : f.work = []) (here : s.currentOp? = some op) :
    step s = after s f (operation Extensions.hooks op) := by
  simp only [step, transition, after, top, bind_eval, get_eval, pure_eval, st, clear, here,
    List.isEmpty_nil, ↓reduceIte]
  rfl

theorem after_running {op : Eval Unit} (move : after s f op = .running t) :
    ∃ u, op s = .ok ((), u) ∧
      ∀ op' : Eval Unit, op' s = .ok ((), u) → after s f op' = .running t := by
  simp only [after, bind_eval] at move
  cases actual : op s with
  | error => rw [actual] at move; contradiction
  | ok pair =>
    obtain ⟨_, u⟩ := pair
    refine ⟨u, rfl, ?_⟩
    intro op' replacement
    rw [actual] at move
    simpa only [after, bind_eval, replacement] using move

end SomeLang.Runtime.Assertion.Backward
