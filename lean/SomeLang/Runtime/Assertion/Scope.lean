import SomeLang.Runtime.Assertion

/-!
Each independent check starts at `init` in the selected function's program.
The initial frame identifies the only activation allowed to reject an input.
Calls made by this activation, including recursive calls, must satisfy their
preconditions. A local reach point belongs to the initial activation as well.
Both kinds of check observe the ordinary scheduler and heap.
-/

namespace SomeLang.Runtime
namespace Assertion

/-- A precondition must produce its own Boolean result on each fair continuation.
The root may reject an input. Every other activation must return true. -/
def RequirementFinish (body site root activation : Nat) (s : State) : Prop :=
  ∀ σ, Legal s σ → Fair s σ →
    ∃ k value, atTime body site s σ k = .result activation value ∧
      (activation = root ∨ value = true) ∧
      ∀ j < k, (atTime body site s σ j).activation? ≠ some activation

/-- The executable checks the header in source order. A false condition stops
the path, so later conditions do not run for that input. -/
def Requirements (body site root : Nat) (initial : State) : Prop :=
  ∀ s, Reachable initial s → ∀ c, LegalChoice s c →
    ∀ id, event body site s c = .start id →
      ∃ t, step s c = .running t ∧ RequirementFinish body site root id t

inductive ReachEvent where
  | visit
  | excluded (guard : Nat)
  deriving Repr, DecidableEq

/-- A program marker can run in any activation. A local marker must run
in the initial activation. A false result at one of that activation's
header checks excludes this path. An abort or divergence does not. -/
def reachEvent (body site initial : Nat) (root : Option (List Nat)) (s : State)
    (c : Option Nat) : Option ReachEvent :=
  match event body site s c with
  | .start id => if root.isNone || id == initial then some .visit else none
  | _ => root.bind fun guards =>
    guards.findSome? fun guard =>
      match event body guard s c with
      | .result id false => if id == initial then some (.excluded guard) else none
      | .result _ true | .other | .start _ => none

/-- Every legal, fair execution must discharge the obligation at a finite
dispatch. No common bound on the number of steps is required. -/
def Reaches (body site initial : Nat) (root : Option (List Nat)) (s : State) : Prop :=
  ∀ σ, Legal s σ → Fair s σ →
    ∃ n t result, trace s σ n = .running t ∧ reachEvent body site initial root t (σ n) = some result

variable {body site initial : Nat} {root : Option (List Nat)} {s t : State}

/-- An ordinary assertion proof also proves a precondition in any activation. -/
theorem Requirements.ofVisits (visits : Visits body site s) :
    Requirements body site initial s := by
  intro t reached c legal id start
  obtain ⟨u, move, finish⟩ := visits t reached c legal id start
  refine ⟨u, move, ?_⟩
  intro σ allowed fair
  obtain ⟨k, found, first⟩ := finish σ allowed fair
  exact ⟨k, true, found, Or.inr rfl, first⟩

theorem RequirementFinish.mustFinish {id : Nat}
    (h : RequirementFinish body site initial id s) (called : id ≠ initial) :
    MustFinish body site id s := by
  intro σ legal fair
  obtain ⟨k, b, hit, valid, first⟩ := h σ legal fair
  obtain rfl := valid.resolve_left called
  exact ⟨k, hit, first⟩

theorem RequirementFinish.default {id : Nat} (h : RequirementFinish body site initial id s) :
    ∃ k value, atTime body site s (fun _ => none) k = .result id value ∧
      (id = initial ∨ value = true) ∧
      ∀ j < k, (atTime body site s (fun _ => none) j).activation? ≠ some id :=
  h _ (fun _ _ _ => trivial) (.inr ⟨0, fun _ _ => rfl⟩)

theorem Reaches.default (h : Reaches body site initial root s) :
    ∃ n t result, run n (.running s) = .running t ∧ reachEvent body site initial root t none = some result := by
  obtain ⟨n, t, result, live, hit⟩ :=
    h (fun _ => none) (fun _ _ _ => trivial) (.inr ⟨0, fun _ _ => rfl⟩)
  exact ⟨n, t, result, (trace_default _ _).symm.trans live, hit⟩

theorem Requirements.ofStep (go : ∀ c, LegalChoice s c →
    (∀ id, event body site s c = .start id →
      ∃ t, step s c = .running t ∧ RequirementFinish body site initial id t) ∧
    ∀ t, step s c = .running t → Requirements body site initial t) :
    Requirements body site initial s := by
  intro t reached
  have inv : t = s ∨ Requirements body site initial t := by
    induction reached with
    | refl => exact .inl rfl
    | next _ legal move ih =>
      rcases ih with rfl | rest
      · exact .inr ((go _ legal).2 _ move)
      · exact .inr fun u h => rest _ (Reachable.trans (.next .refl legal move) h)
  rcases inv with rfl | rest
  · exact fun c legal => (go c legal).1
  · exact rest _ .refl

theorem Reaches.ofStep (go : ∀ c, LegalChoice s c →
    (∃ result, reachEvent body site initial root s c = some result) ∨
      ∃ t, step s c = .running t ∧ Reaches body site initial root t) :
    Reaches body site initial root s := by
  intro σ legal fair
  rcases go (σ 0) (legal 0 s rfl) with ⟨result, hit⟩ | ⟨t, move, rest⟩
  · exact ⟨0, s, result, rfl, hit⟩
  obtain ⟨k, u, result, atStep, hit⟩ := rest σ.tail (legal.tail move) (fair.tail move)
  exact ⟨k + 1, u, result, (trace_tail move k).trans atStep, hit⟩

/-- A bounded reachability proof can stop at the marker. Later execution
does not affect the result. -/
def scanReach (body site initial : Nat) (root : Option (List Nat)) : Nat → Status → Option Issue
  | _, .stopped o => some (.interrupted o)
  | 0, .running _ => some .exhausted
  | n + 1, .running s =>
    searchChoices s fun c =>
      match reachEvent body site initial root s c with
      | some _ => none
      | none => scanReach body site initial root n (step s c)

theorem Reaches.ofScan {fuel : Nat}
    (ok : scanReach body site initial root fuel (.running s) = none) :
    Reaches body site initial root s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [scanReach] at ok
    apply Reaches.ofStep
    intro c legal
    obtain ⟨d, move, seen, checked⟩ := searchChoices.cover ok legal
    have eq : reachEvent body site initial root s c = reachEvent body site initial root s d := by
      simp only [reachEvent, seen]
    rw [eq, move]
    split at checked
    · exact .inl ⟨_, by assumption⟩
    right
    cases h : step s d with
    | stopped => rw [h, scanReach] at checked; contradiction
    | running t => exact ⟨t, rfl, ih (h ▸ checked)⟩

-- Treat a false result as a completed check only in the root activation.
-- The runtime step itself is unchanged and stops the execution on false.
private def report (initial : Nat) : Event → Event
  | .result id false => .result id (id == initial)
  | .result id true => .result id true
  | .start id => .start id
  | .other => .other

private def complete {body site : Nat} (rule : Shortcut body site) (s : State) : Bool :=
  match rule.apply [] s with
  | some .done => true
  | _ => false

/-- Track pending evaluations separately by activation. A terminal shortcut
can discharge future visits only after all pending checks have completed. -/
def scanRequire {body site : Nat} (rule : Shortcut body site) (initial : Nat) :
    Nat → List Nat → Status → Option Issue
  | _, pending, .stopped o =>
    if pending.isEmpty then none else some (.interrupted o)
  | 0, _, .running _ => some .exhausted
  | n + 1, pending, .running s =>
    if pending.isEmpty && complete rule s then none else
    searchChoices s fun c =>
      match track site pending (report initial (event body site s c)) with
      | .error issue => some issue
      | .ok owed => scanRequire rule initial n owed (step s c)

private def Checked (body site initial : Nat) (pending : List Nat) : Status → Prop
  | .stopped _ => pending = []
  | .running s =>
    Requirements body site initial s ∧
      ∀ id ∈ pending, RequirementFinish body site initial id s

private theorem follow {status : Status} {pending : List Nat} {id : Nat}
    (checked : Checked body site initial pending status) (active : id ∈ pending) :
    ∃ t, status = .running t ∧ RequirementFinish body site initial id t := by
  cases status with
  | stopped => simp [show pending = [] from checked] at active
  | running => exact ⟨_, rfl, checked.2 id active⟩

private theorem progress {id : Nat} {pending owed : List Nat} {e : Event} (active : id ∈ pending)
    (ok : track site pending (report initial e) = .ok owed) :
    (∃ b, e = .result id b ∧ (id = initial ∨ b = true)) ∨
    (e.activation? ≠ some id ∧ id ∈ owed) := by
  rcases track.progress active ok with hit | rest
  · left
    cases e with
    | result other b =>
      cases b
      · simp [report] at hit
        obtain ⟨rfl, rfl⟩ := hit
        exact ⟨false, rfl, .inl rfl⟩
      · cases hit
        exact ⟨true, rfl, .inr rfl⟩
    | _ => contradiction
  · have same : (report initial e).activation? = e.activation? := by
      cases e <;> try rfl
      rename_i value
      cases value <;> rfl
    exact .inr ⟨same ▸ rest.1, rest.2⟩

private theorem checked {fuel : Nat} {pending : List Nat} {rule : Shortcut body site}
    {status : Status} (ok : scanRequire rule initial fuel pending status = none) :
    Checked body site initial pending status := by
  induction fuel generalizing pending status with
  | zero =>
    cases status with
    | stopped => simpa [scanRequire, Checked] using ok
    | running => contradiction
  | succ n ih =>
    cases status with
    | stopped => simpa [scanRequire, Checked] using ok
    | running s =>
      rw [scanRequire] at ok
      split at ok
      · rename_i done
        have clear := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp done).1
        have terminal : rule.apply [] s = some .done := by
          have matchRule := (Bool.and_eq_true_iff.mp done).2
          unfold complete at matchRule
          split at matchRule <;> simp_all
        exact ⟨.ofVisits (rule.resume terminal trivial).1, by simp [clear]⟩
      have next (c) (legal : LegalChoice s c) :
          ∃ owed, track site pending (report initial (event body site s c)) = .ok owed ∧
            Checked body site initial owed (step s c) := by
        obtain ⟨d, move, seen, enough⟩ := searchChoices.cover ok legal
        rw [move, seen]
        cases record : track site pending (report initial (event body site s d)) with
        | error => simp [record] at enough
        | ok owed => exact ⟨_, rfl, ih (by simpa [record] using enough)⟩
      constructor
      · apply Requirements.ofStep
        intro c legal
        obtain ⟨owed, record, rest⟩ := next c legal
        constructor
        · intro id start
          rw [start, report, track] at record
          split at record <;> try contradiction
          cases record
          exact follow rest (.head _)
        · intro t move
          rw [move] at rest
          exact rest.1
      · intro id active σ legal fair
        obtain ⟨owed, record, rest⟩ := next _ (legal 0 s rfl)
        rcases progress active record with ⟨b, hit, valid⟩ | ⟨fresh, keep⟩
        · exact ⟨0, b, hit, valid, by simp⟩
        obtain ⟨t, move, finish⟩ := follow rest keep
        obtain ⟨k, b, hit, valid, first⟩ := finish σ.tail (legal.tail move) (fair.tail move)
        have shift (j : Nat) : atTime body site s σ (j + 1) = atTime body site t σ.tail j := by
          unfold atTime
          rw [trace_tail move]
          rfl
        refine ⟨k + 1, b, (shift k).trans hit, valid, ?_⟩
        rintro (_ | j) hj
        · exact fresh
        rw [shift]
        exact first j (by omega)

theorem Requirements.ofScan {fuel : Nat} {rule : Shortcut body site}
    (ok : scanRequire rule initial fuel [] (.running s) = none) :
    Requirements body site initial s :=
  (checked ok).1

private def inspectEntry (p : Program) (world : FFI.World) (args : List Value)
    (run : Nat → State → Option Issue) : Option Issue :=
  match init p args world with
  | .running s =>
    match s.stack with
    | f :: _ => run f.id s
    | [] => some .initialization
  | .stopped _ => some .initialization

private theorem inspected {p : Program} {world : FFI.World} {args : List Value}
    {run : Nat → State → Option Issue} (ok : inspectEntry p world args run = none) :
    ∃ s f, init p args world = .running s ∧ s.stack.head? = some f ∧ run f.id s = none := by
  unfold inspectEntry at ok
  cases start : init p args world <;> rw [start] at ok
  · rename_i s
    dsimp only at ok
    cases stack : s.stack <;> rw [stack] at ok
    · contradiction
    rename_i f fs
    exact ⟨s, f, rfl, by rw [stack]; rfl, ok⟩
  · contradiction

def inspectRequire {body site : Nat} (rule : Shortcut body site)
    (p : Program) (fuel : Nat) (world : FFI.World) (args : List Value) : Option Issue :=
  inspectEntry p world args fun id s => scanRequire rule id fuel [] (.running s)

def inspectReach (p : Program) (body site : Nat) (root : Option (List Nat))
    (fuel : Nat) (world : FFI.World) (args : List Value) : Option Issue :=
  inspectEntry p world args fun id s => scanReach body site id root fuel (.running s)

end Assertion

open Assertion

/-- The entry must have a usable input domain. A valid input that fails to
install cannot silently disappear from the domain. -/
structure RequireHoldsAt (p : Program) (body site : Nat) (world : FFI.World := {}) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args
  check : ∀ args, Arguments p args → ∃ s f, init p args world = .running s ∧
    s.stack.head? = some f ∧ Requirements body site f.id s

/-- `none` starts in the executable, `some guards` in an independent function.
Only the latter restricts the marker and its guards to the initial frame. -/
structure ReachHoldsAt (p : Program) (body site : Nat) (root : Option (List Nat))
    (world : FFI.World := {}) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args
  check : ∀ args, Arguments p args → ∃ s f, init p args world = .running s ∧
    s.stack.head? = some f ∧ Reaches body site f.id root s

def RequireHoldsWith (p : Program) (body site : Nat) (bindings : FFI.Bindings) : Prop :=
  ∀ oracle : FFI.Oracle, RequireHoldsAt p body site { bindings, oracle }

def ReachHoldsWith (p : Program) (body site : Nat) (root : Option (List Nat))
    (bindings : FFI.Bindings) : Prop :=
  ∀ oracle : FFI.Oracle, ReachHoldsAt p body site root { bindings, oracle }

variable {p : Program} {world : FFI.World} {body site : Nat} {root : Option (List Nat)}

theorem RequireHoldsAt.ofChecks (rule : Shortcut body site) (fuel : Nat)
    (independent : ∀ t ∈ parameterTypes p, Independent p t)
    (inhabited : ∃ args, Arguments p args)
    (checked : ∀ args, Arguments p args → inspectRequire rule p fuel world args = none)
    (present : existsStart p body site = true := by rfl) :
    RequireHoldsAt p body site world := by
  refine ⟨present, independent, inhabited, ?_⟩
  intro args valid
  have ok := checked args valid
  unfold inspectRequire at ok
  obtain ⟨s, f, start, frame, scan⟩ := Assertion.inspected ok
  exact ⟨s, f, start, frame, .ofScan scan⟩

theorem ReachHoldsAt.ofChecks (fuel : Nat)
    (independent : ∀ t ∈ parameterTypes p, Independent p t)
    (inhabited : ∃ args, Arguments p args)
    (checked : ∀ args, Arguments p args → inspectReach p body site root fuel world args = none)
    (present : existsStart p body site = true := by rfl) :
    ReachHoldsAt p body site root world := by
  refine ⟨present, independent, inhabited, ?_⟩
  intro args valid
  have ok := checked args valid
  unfold inspectReach at ok
  obtain ⟨s, f, start, frame, scan⟩ := Assertion.inspected ok
  exact ⟨s, f, start, frame, .ofScan scan⟩

end SomeLang.Runtime
