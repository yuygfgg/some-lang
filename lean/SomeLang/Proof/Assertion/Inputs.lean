import SomeLang.Proof.Assertion.External
import SomeLang.Proof.Selection

/-! Introduce symbolic scalars and fixed callable arguments at the runtime entry.
The scan observes the whole execution starting from those arguments. -/

namespace SomeLang.Runtime.Assertion

private def scalar : Ty → Bool
  | .int _ | .float _ | .bool | .unit => true
  | _ => false

-- The selected adapter must be stateless. Other variants of its layout
-- can carry scalar captures. Stateful inputs need a separate input proof.
private def fixed (p : Program) (id : Nat) (tag : Option Nat) : Bool :=
  match p.resources.lookup id, p.layouts[id]? with
  | none, some (.callable envs) =>
    match tag with
    | none => decide (envs = [[]])
    | some i => decide (envs[i]? = some []) && envs.flatten.all scalar
  | _, _ => false

private def argument (p : Program) (tag : Option Nat) (t : Ty) (post : Value → Prop) : Prop :=
  match t, tag with
  | .int ty, none => ∀ x, ty.inRange x → post (.int ty x)
  | .bool, none => ∀ b, post (.bool b)
  | .aggregate id, _ =>
    if fixed p id tag then post (.aggregate id (some (tag.getD 0)) .nil) else False
  | _, _ => False

def selectedInputs (p : Program) : Selection.Tags → List Ty → (List Value → Prop) → Prop
  | tags, [], post => if tags.isEmpty then post [] else False
  | tags, t :: ts, post => argument p tags.head?.join t fun v =>
      selectedInputs p tags.tail ts fun vs => post (v :: vs)

def inputs (p : Program) := selectedInputs p []

private def Acceptable (p : Program) (t : Ty) (tag : Option Nat) (v : Value) : Prop :=
  v.ty = t ∧ v.valid ∧ v.matchesLayout p.layouts false = true ∧ Selection.acceptsValue tag v

private theorem argument_domain (p : Program) {t : Ty} {tag : Option Nat} {post : Value → Prop}
    (h : argument p tag t post) :
    Independent p t ∧ (∃ v, Acceptable p t tag v) ∧ ∀ v, Acceptable p t tag v → post v := by
  cases t <;> try (cases tag <;> contradiction)
  case aggregate id =>
    change (if fixed p id tag then _ else False) at h
    split at h
    · rename_i known
      simp only [fixed] at known
      split at known <;> try contradiction
      rename_i envs plain found
      have empty : envs[tag.getD 0]? = some [] := by
        cases tag with
        | none => simp only [decide_eq_true_eq] at known; subst envs; rfl
        | some i => exact of_decide_eq_true (Bool.and_eq_true_iff.mp known).1
      have fields : ∀ t ∈ envs.flatten, Independent p t := by
        cases tag with
        | none => simp only [decide_eq_true_eq] at known; simp [known]
        | some i =>
          intro ty mem
          have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp known).2 _ mem
          cases ty <;> first | contradiction | constructor
      refine ⟨.aggregate plain found fields, ?_, ?_⟩
      · refine ⟨.aggregate id (some (tag.getD 0)) .nil, rfl, ?_, ?_, ?_⟩
        · simp [Value.valid, Fields.valid]
        · simp [Value.matchesLayout, found, Layout.checkedMembers, Layout.members, Fields.matchesLayout, empty]
        · cases tag <;> simp [Selection.acceptsValue]
      · rintro v ⟨eq, _valid, ok, selected⟩
        cases v <;> try contradiction
        case aggregate _ actual fields =>
          cases Ty.aggregate.inj eq
          have hit : actual = some (tag.getD 0) := by
            cases tag with
            | some i => exact selected
            | none =>
              simp only [decide_eq_true_eq] at known
              cases actual with
              | none => simp [Value.matchesLayout, found, Layout.checkedMembers, Layout.members] at ok
              | some i =>
                cases i with
                | zero => rfl
                | succ j => simp [Value.matchesLayout, found, known, Layout.checkedMembers, Layout.members] at ok
          subst actual
          cases fields <;> simp [Value.matchesLayout, found, Layout.checkedMembers, Layout.members,
            Fields.matchesLayout, empty] at ok
          exact h
    · contradiction
  case int ty =>
    cases tag <;> try contradiction
    refine ⟨.int ty, ⟨.int ty 0, rfl, ?_, rfl, trivial⟩, ?_⟩
    · show ty.inRange 0
      cases ty <;> decide +kernel
    · rintro v ⟨eq, valid, _⟩
      cases v <;> try contradiction
      case int =>
        cases Ty.int.inj eq
        exact h _ valid
  case bool =>
    cases tag <;> try contradiction
    refine ⟨.bool, ⟨.bool false, rfl, trivial, rfl, trivial⟩, ?_⟩
    rintro v ⟨eq, _, _⟩
    cases v <;> try contradiction
    exact h _

private def Fits (p : Program) (ts : List Ty) (args : List Value) : Prop :=
  args.map Value.ty = ts ∧ ∀ v ∈ args, v.valid ∧ v.matchesLayout p.layouts false = true

private theorem selectedInputs_domain (p : Program) {tags : Selection.Tags} {ts : List Ty}
    {post : List Value → Prop} (h : selectedInputs p tags ts post) :
    (∀ t ∈ ts, Independent p t) ∧ (∃ args, Fits p ts args ∧ Selection.accepts tags args) ∧
      ∀ args, Fits p ts args → Selection.accepts tags args → post args := by
  induction ts generalizing post tags with
  | nil =>
    cases tags <;> try contradiction
    refine ⟨by simp, ⟨[], by simp [Fits], trivial⟩, ?_⟩
    rintro args ⟨eq, _⟩ _
    cases List.map_eq_nil_iff.mp eq
    exact h
  | cons t ts ih =>
    rw [selectedInputs] at h
    obtain ⟨independent, ⟨v, ok⟩, every⟩ := argument_domain p h
    obtain ⟨rest, ⟨args, ⟨types, valid⟩, selected⟩, _⟩ := ih (every v ok)
    refine ⟨?_, ⟨v :: args, ?_, (Selection.accepts_cons ..).mpr ⟨ok.2.2.2, selected⟩⟩, ?_⟩
    · intro ty mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact independent
      · exact rest _ tail
    · refine ⟨by rw [List.map_cons, ok.1, types], ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨ok.2.1, ok.2.2.1⟩
      · exact valid _ tail
    · rintro (_ | ⟨x, xs⟩) ⟨eq, good⟩ filter
      · contradiction
      obtain ⟨head, tail⟩ := List.cons.inj eq
      obtain ⟨xok, restok⟩ := (Selection.accepts_cons ..).mp filter
      have hx := good x (.head _)
      exact (ih (every x ⟨head, hx.1, hx.2, xok⟩)).2.2 xs
        ⟨tail, fun y mem => good y (List.mem_cons_of_mem _ mem)⟩ restok

private theorem inputs_domain (p : Program) {ts : List Ty} {post : List Value → Prop}
    (h : inputs p ts post) :
    (∀ t ∈ ts, Independent p t) ∧ (∃ args, Fits p ts args) ∧
      ∀ args, Fits p ts args → post args := by
  obtain ⟨independent, ⟨args, valid, _⟩, all⟩ := selectedInputs_domain p h
  exact ⟨independent, ⟨args, valid⟩, fun xs ok => all xs ok trivial⟩

/-- Supply a separate proof of initialization and visits for each scalar
input. There is no common execution bound on these proofs. -/
theorem ofInputs {p : Program} {body site : Nat} {world : FFI.World}
    (proof : inputs p (parameterTypes p) fun args =>
      ∃ s, init p args world = .running s ∧ Visits body site s)
    (present : existsStart p body site = true := by rfl) : AssertionHoldsAt p body site world := by
  obtain ⟨independent, inhabited, checked⟩ := inputs_domain p proof
  exact ⟨present, independent, inhabited, checked⟩

theorem ofInputScans {p : Program} {body site : Nat} {world : FFI.World}
    (rule : Shortcut body site) (fuel : Nat)
    (checked : inputs p (parameterTypes p) (fun args => inspectWith rule p fuel world args = none))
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

namespace SomeLang.Runtime
open Assertion

theorem SelectedHoldsAt.ofInputScans {p : Program} {body site : Nat} {tags : Selection.Tags}
    {kind : Selection.Kind} {world : FFI.World} (rule : Shortcut body site) (fuel : Nat)
    (checked : selectedInputs p tags (parameterTypes p) fun args =>
      kind.inspect p rule fuel world args = none)
    (present : existsStart p body site = true) : SelectedHoldsAt p body site tags kind world := by
  obtain ⟨independent, inhabited, all⟩ := selectedInputs_domain p checked
  exact ⟨present, independent, inhabited, fun args ok sel => Selection.Kind.ofScan (all args ok sel)⟩

/-- Prove a precondition at every visit from an independent scalar entry.
Only the initial activation can use a false precondition to exclude an input. -/
theorem RequireHoldsAt.ofInputScans {p : Program} {body site : Nat} {world : FFI.World}
    (rule : Shortcut body site) (fuel : Nat)
    (checked : inputs p (parameterTypes p) (fun args => inspectRequire rule p fuel world args = none))
    (present : existsStart p body site = true := by rfl) : RequireHoldsAt p body site world := by
  obtain ⟨independent, inhabited, all⟩ := inputs_domain p checked
  exact .ofChecks rule fuel independent inhabited all present

/-- Prove that all scalar inputs reach the marker or exit through a
permitted root precondition. The execution bound belongs to this proof. -/
theorem ReachHoldsAt.ofInputScans {p : Program} {body site : Nat}
    {root : Option (List Nat)} {world : FFI.World} (fuel : Nat)
    (checked : inputs p (parameterTypes p) (fun args => inspectReach p body site root fuel world args = none))
    (present : existsStart p body site = true := by rfl) : ReachHoldsAt p body site root world := by
  obtain ⟨independent, inhabited, all⟩ := inputs_domain p checked
  exact .ofChecks fuel independent inhabited all present

end SomeLang.Runtime

namespace SomeLang.Proof.Inputs
open Lean Elab Meta Tactic Runtime.Assertion

private partial def introduce (goal : MVarId) (result : Name) : MetaM MVarId := goal.withContext do
  -- The kernel shares the instantiated body table while selecting the
  -- first parameter. Meta.whnf can exhaust its budget on a large family.
  let type ← External.reduce (← instantiateMVars (← goal.getType))
  if type.isForall then return ← introduce (← goal.intro1P).2 result
  unless type.isAppOf result do throwError "expected integer, Boolean or fixed callable entry parameters"
  goal.change type

def enter (goal : MVarId) (rule : Expr) (result : Name) : TacticM MVarId := do
  let [all, present] ← goal.apply rule
    | throwError "expected a symbolic input proof"
  -- Check that the input domain is supported before reducing a possibly
  -- large program to find the start of the requested assertion.
  let scan ← introduce all result
  let [] ← evalTacticAt (← `(tactic| rfl)) present
    | throwError "the selected proof site has no start in this body"
  return scan

def enterScan (goal : MVarId) (rule : Expr) : TacticM Unit := do
  replaceMainGoal [← enter goal rule ``Eq]

/-- Resume an input scan after a handwritten proof has split the input
domain or established arithmetic facts for the current branch. -/
def resumeScan (target : Expr) : TacticM Bool := do
  unless target.isAppOf ``inputs || target.isAppOf ``selectedInputs || target.isAppOf ``Eq do
    return false
  let type ← whnf target
  let_expr Eq _ lhs rhs := type | return false
  unless rhs.isAppOf ``Option.none do return false
  let (program, world) ← match_expr lhs with
    | Runtime.Selection.Kind.inspect _ p _ _ _ _ w _ => pure (p, w)
    | inspectWith _ _ _ p _ w _ => pure (p, w)
    | inspectRequire _ _ _ p _ w _ => pure (p, w)
    | inspectReach p _ _ _ _ w _ => pure (p, w)
    | _ => return false
  replaceMainGoal [← (← getMainGoal).change type]
  External.verifyScan program world false true
  return true

/-- Enter one universally quantified argument at a time. A parameterless
entry keeps the concrete scan and its cycle detection. -/
def introduceInputs (shortcut : Expr) (fuel : Nat) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let_expr Runtime.AssertionHoldsAt p body site world := (← instantiateMVars (← whnf (← goal.getType)))
    | throwError "expected a runtime assertion"
  let types ← External.reduce (mkApp (mkConst ``parameterTypes) p)
  if types.isAppOf ``List.nil then return false
  enterScan goal (mkApp6 (mkConst ``ofInputScans) p body site world shortcut (toExpr fuel))
  return true

end SomeLang.Proof.Inputs
