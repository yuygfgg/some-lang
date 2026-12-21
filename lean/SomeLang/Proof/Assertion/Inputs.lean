import SomeLang.Proof.Assertion.External

/-! Introduce symbolic scalar arguments at the selected runtime entry.
The scan observes the whole execution starting from those arguments. -/

namespace SomeLang.Runtime.Assertion

private def scalar (t : Ty) (post : Value → Prop) : Prop :=
  match t with
  | .int ty => ∀ x, ty.inRange x → post (.int ty x)
  | .bool => ∀ b, post (.bool b)
  | _ => False

def inputs : List Ty → (List Value → Prop) → Prop
  | [], post => post []
  | t :: ts, post => scalar t fun v => inputs ts fun vs => post (v :: vs)

private def Acceptable (p : Program) (t : Ty) (v : Value) : Prop :=
  v.ty = t ∧ v.valid ∧ v.matchesLayout p.layouts false = true

private theorem scalar_domain (p : Program) {t : Ty} {post : Value → Prop} (h : scalar t post) :
    Independent p t ∧ (∃ v, Acceptable p t v) ∧ ∀ v, Acceptable p t v → post v := by
  cases t <;> try contradiction
  case int ty =>
    refine ⟨.int ty, ⟨.int ty 0, rfl, ?_, rfl⟩, ?_⟩
    · show ty.inRange 0
      cases ty <;> decide +kernel
    · rintro v ⟨eq, valid, _⟩
      cases v <;> try contradiction
      case int =>
        cases Ty.int.inj eq
        exact h _ valid
  case bool =>
    refine ⟨.bool, ⟨.bool false, rfl, trivial, rfl⟩, ?_⟩
    rintro v ⟨eq, _, _⟩
    cases v <;> try contradiction
    exact h _

private def Fits (p : Program) (ts : List Ty) (args : List Value) : Prop :=
  args.map Value.ty = ts ∧ ∀ v ∈ args, v.valid ∧ v.matchesLayout p.layouts false = true

private theorem inputs_domain (p : Program) {ts : List Ty} {post : List Value → Prop}
    (h : inputs ts post) :
    (∀ t ∈ ts, Independent p t) ∧ (∃ args, Fits p ts args) ∧
      ∀ args, Fits p ts args → post args := by
  induction ts generalizing post with
  | nil =>
    refine ⟨by simp, ⟨[], by simp [Fits]⟩, ?_⟩
    rintro args ⟨eq, _⟩
    cases List.map_eq_nil_iff.mp eq
    exact h
  | cons t ts ih =>
    rw [inputs] at h
    obtain ⟨independent, ⟨v, ok⟩, every⟩ := scalar_domain p h
    obtain ⟨rest, ⟨args, types, valid⟩, _⟩ := ih (every v ok)
    refine ⟨?_, ⟨v :: args, ?_⟩, ?_⟩
    · intro ty mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact independent
      · exact rest _ tail
    · refine ⟨by rw [List.map_cons, ok.1, types], ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ok.2
      · exact valid _ tail
    · rintro (_ | ⟨x, xs⟩) ⟨eq, good⟩
      · contradiction
      obtain ⟨head, tail⟩ := List.cons.inj eq
      exact (ih (every x ⟨head, good x (.head _)⟩)).2.2 xs
        ⟨tail, fun y mem => good y (List.mem_cons_of_mem _ mem)⟩

/-- Supply a separate proof of initialization and visits for each scalar
input. There is no common execution bound on these proofs. -/
theorem ofInputs {p : Program} {body site : Nat} {world : FFI.World}
    (proof : inputs (parameterTypes p) fun args =>
      ∃ s, init p args world = .running s ∧ Visits body site s)
    (present : existsStart p body site = true := by rfl) : AssertionHoldsAt p body site world := by
  obtain ⟨independent, inhabited, checked⟩ := inputs_domain p proof
  exact ⟨present, independent, inhabited, checked⟩

theorem ofInputScans {p : Program} {body site : Nat} {world : FFI.World}
    (rule : Shortcut body site) (fuel : Nat)
    (checked : inputs (parameterTypes p) (fun args => inspectWith rule p fuel world args = none))
    (present : existsStart p body site = true) : AssertionHoldsAt p body site world := by
  obtain ⟨independent, inhabited, all⟩ := inputs_domain p checked
  refine ⟨present, independent, inhabited, ?_⟩
  intro args valid
  have verified := all args valid
  change inspectWith rule p fuel world args = none at verified
  unfold inspectWith at verified
  cases start : init p args world <;> rw [start] at verified
  · exact ⟨_, rfl, Visits.ofScanWith verified⟩
  · contradiction

end SomeLang.Runtime.Assertion

namespace SomeLang.Proof.Inputs
open Lean Elab Meta Tactic Runtime.Assertion

private partial def introduce (goal : MVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← goal.getType)
  if type.isForall then return ← introduce (← goal.intro1P).2
  unless type.isAppOf ``Eq do throwError "expected integer or Boolean entry parameters"
  goal.change type

/-- Enter one universally quantified argument at a time. A parameterless
entry keeps the concrete scan and its cycle detection. -/
def introduceInputs (shortcut : Expr) (fuel : Nat) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let_expr Runtime.AssertionHoldsAt p body site world := (← instantiateMVars (← whnf (← goal.getType)))
    | throwError "expected a runtime assertion"
  let types ← External.reduce (mkApp (mkConst ``parameterTypes) p)
  if types.isAppOf ``List.nil then return false
  let [all, present] ← goal.apply (mkApp6 (mkConst ``ofInputScans) p body site world shortcut (toExpr fuel))
    | throwError "expected a symbolic input proof"
  let [] ← evalTacticAt (← `(tactic| rfl)) present
    | throwError "the selected assertion has no start in this body"
  replaceMainGoal [← introduce all]
  return true

end SomeLang.Proof.Inputs
