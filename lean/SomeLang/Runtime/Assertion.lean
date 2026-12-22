import SomeLang.Runtime
import SomeLang.Runtime.Trace

/-!
An assertion belongs to a MIR body. The program entry can be a different
body. In that case the interpreter constructs the whole calling context,
including the heap, owner frames, callbacks and other tasks.

Every finite sequence of legal dispatches can reach an obligation. Each
such obligation must finish under every weakly fair continuation. A finite
prefix followed by the default scheduler is always checked as well.
-/

namespace SomeLang.Runtime
namespace Assertion

def existsStart (p : Program) (body site : Nat) : Bool :=
  p.bodies[body]?.any fun b => b.blocks.any fun block =>
    block.ops.any fun
      | .proofStart id => id == site
      | _ => false

def parameterTypes (p : Program) : List Ty :=
  let decls := (p.bodies[p.entry]?.map Body.locals).getD []
  decls.filterMap fun d => if d.role.isParameter then some d.ty else none

/-- Independent inputs can use fresh backing storage. Resource handles
require a real owner and must come from the calling program. A nominal
resource layout must never be interpreted as an ordinary empty record. -/
inductive Independent (p : Program) : Ty → Prop
  | int (t) : Independent p (.int t)
  | float (t) : Independent p (.float t)
  | bool : Independent p .bool
  | unit : Independent p .unit
  | array {t} : Independent p t → Independent p (.array t)
  | boxed {t} : Independent p t → Independent p (.boxed t)
  | shared {t} : Independent p t → Independent p (.shared t)
  | exclusive {t} : Independent p t → Independent p (.exclusive t)
  | sharedSlice {t} : Independent p t → Independent p (.sharedSlice t)
  | exclusiveSlice {t} : Independent p t → Independent p (.exclusiveSlice t)
  | aggregate {id layout} (plain : p.resources.lookup id = none)
      (found : p.layouts[id]? = some layout)
      (fields : ∀ t ∈ layout.fieldTypes, Independent p t) : Independent p (.aggregate id)

/-- Check the input shape separately from installation. If installation
fails, the corresponding proof obligation still exists. -/
def Arguments (p : Program) (args : List Value) : Prop :=
  args.map Value.ty = parameterTypes p ∧
    ∀ v ∈ args, v.valid ∧ v.matchesLayout p.layouts false = true

inductive Event where
  | start (activation : Nat)
  | result (activation : Nat) (value : Bool)
  | other
  deriving DecidableEq, Repr

/-- Observe the operand after the actual evaluation in the selected task.
The activation identifier distinguishes recursion and concurrent calls. -/
def observe (body site : Nat) (s : State) : Event :=
  match s.stack with
  | [] => .other
  | f :: _ =>
    if f.body != body then .other else
    match s.currentOp? with
    | some (.proofStart id) => if id == site then .start f.id else .other
    | some (.proofAssert id arg) =>
      if id != site then .other else
      match s.condition arg with
      | .ok value => .result f.id value
      | .error _ => .other
    | _ => .other

def event (body site : Nat) (s : State) : Option Nat → Event
  | none => observe body site s
  | some id =>
    match selectTask s id with
    | .ok selected => observe body site selected
    | .error _ => .other

def atTime (body site : Nat) (s : State) (σ : Schedule) (n : Nat) : Event :=
  match trace s σ n with
  | .running t => event body site t (σ n)
  | .stopped _ => .other

def Event.activation? : Event → Option Nat
  | .start id | .result id _ => some id
  | .other => none

/-- The first matching event after a start must be a result. A second
start in that activation cannot supply the result of the first visit. -/
def EvaluatesTo (body site activation : Nat) (s : State) (value : Bool) : Prop :=
  ∀ σ, Legal s σ → Fair s σ →
    ∃ k, atTime body site s σ k = .result activation value ∧
      ∀ j < k, (atTime body site s σ j).activation? ≠ some activation

abbrev MustFinish (body site activation : Nat) (s : State) : Prop :=
  EvaluatesTo body site activation s true

/-- Only a dispatch that starts this expression creates an obligation.
The matching result must be true in the same activation. -/
def Accepted (body site : Nat) (s : State) (choice : Option Nat) : Prop :=
  ∀ activation, event body site s choice = .start activation →
    ∃ t, step s choice = .running t ∧ MustFinish body site activation t

def Visits (body site : Nat) (initial : State) : Prop :=
  ∀ s, Reachable initial s → ∀ choice, LegalChoice s choice → Accepted body site s choice

variable {body site activation : Nat} {s t : State} {σ : Schedule}

theorem EvaluatesTo.default {value : Bool} (h : EvaluatesTo body site activation s value) :
    ∃ k, atTime body site s (fun _ => none) k = .result activation value ∧
      ∀ j < k, (atTime body site s (fun _ => none) j).activation? ≠ some activation :=
  h _ (fun _ _ _ => trivial) (.inr ⟨0, fun _ _ => rfl⟩)

theorem EvaluatesTo.unique {x y : Bool} (left : EvaluatesTo body site activation s x)
    (right : EvaluatesTo body site activation s y) : x = y := by
  obtain ⟨i, ix, first⟩ := left.default
  obtain ⟨j, jy, second⟩ := right.default
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (second i lt (by rw [ix]; rfl))
  · subst j
    exact (Event.result.inj (ix.symm.trans jy)).2
  · exact False.elim (first j gt (by rw [jy]; rfl))

theorem EvaluatesTo.ofStep {value : Bool}
    (go : ∀ choice, LegalChoice s choice →
      event body site s choice = .result activation value ∨
      ((event body site s choice).activation? ≠ some activation ∧
        ∃ u, step s choice = .running u ∧ EvaluatesTo body site activation u value)) :
    EvaluatesTo body site activation s value := by
  intro σ legal fair
  rcases go (σ 0) (legal 0 s rfl) with hit | ⟨fresh, u, move, rest⟩
  · exact ⟨0, hit, by simp⟩
  obtain ⟨k, hit, first⟩ := rest σ.tail (legal.tail move) (fair.tail move)
  have shifted (n : Nat) : atTime body site s σ (n + 1) = atTime body site u σ.tail n := by
    unfold atTime
    rw [trace_tail move]
    rfl
  refine ⟨k + 1, (shifted k).trans hit, ?_⟩
  rintro (_ | j) hj
  · exact fresh
  rw [shifted]
  exact first j (by omega)

/-- The surrounding program need not terminate. Use a separate progress
proof for the evaluation that starts at each reachable marker. -/
theorem Visits.ofInvariant (inv : State → Prop) (start : inv s)
    (keep : ∀ u choice v, inv u → LegalChoice u choice → step u choice = .running v → inv v)
    (check : ∀ u choice, inv u → LegalChoice u choice → Accepted body site u choice) :
    Visits body site s := by
  intro t reached choice legal
  apply check t choice _ legal
  clear legal
  induction reached with
  | refl => exact start
  | next _ allowed moved ih => exact keep _ _ _ ih allowed moved

theorem Visits.ofStep (go : ∀ choice, LegalChoice s choice →
    Accepted body site s choice ∧ ∀ u, step s choice = .running u → Visits body site u) :
    Visits body site s := by
  apply Visits.ofInvariant (fun u => u = s ∨ Visits body site u) (.inl rfl)
  · rintro u choice v (rfl | visits) legal move
    · exact .inr ((go _ legal).2 _ move)
    · exact .inr fun w h => visits _ (Reachable.trans (.next .refl legal move) h)
  · rintro u choice (rfl | visits) legal
    · exact (go _ legal).1
    · exact visits u .refl choice legal

-- Selecting the running task is equivalent to the default action. Check
-- that case just once, even for a long sequence of single-task states.
private theorem select_current {task : TaskInfo} (found : s.extra.tasks.get? s.extra.current = some task)
    (ready : (task.status == .runnable) = true) : selectTask s s.extra.current = .ok s := by
  have dispatch : s.extra.dispatch s.stack (some s.extra.current) = .ok (s.extra, s.stack) := by
    rw [Extra.dispatch, found]
    simp [ready]
    rfl
  simp only [selectTask, Extensions.hooks, Extensions.selectTask, Extensions.schedule, liftFault,
    bind, StateT.bind, get, getThe, MonadStateOf.get, Except.bind, StateT.get, dispatch,
    pure, Except.pure]
  split <;> rfl

def choices (s : State) : List (Option Nat) := none :: s.extra.ready.toList.map some

-- The same representative must agree on all sites. A reachability
-- obligation can observe a marker and several preconditions at once.
private theorem coverAll {choice : Option Nat} (legal : LegalChoice s choice) :
    ∃ c ∈ choices s, step s choice = step s c ∧
      ∀ body site, event body site s choice = event body site s c := by
  cases choice with
  | none => exact ⟨none, by simp [choices], rfl, fun _ _ => rfl⟩
  | some id =>
    have queued (h : id ∈ s.extra.ready.toList) : some id ∈ choices s := by simp [choices, h]
    simp only [LegalChoice, Extra.runnable] at legal
    split at legal
    · rename_i current
      rcases List.mem_cons.mp legal with rfl | pending
      · cases found : s.extra.tasks.get? s.extra.current <;> rw [found] at current
        · contradiction
        simp only [Option.any_some] at current
        refine ⟨none, by simp [choices], ?_, ?_⟩
        · simp [step, select_current found current]
        · intro body site
          simp [event, select_current found current]
      exact ⟨some id, queued pending, rfl, fun _ _ => rfl⟩
    exact ⟨some id, queued legal, rfl, fun _ _ => rfl⟩

theorem cover (body site : Nat) {choice : Option Nat} (legal : LegalChoice s choice) :
    ∃ c ∈ choices s, step s choice = step s c ∧ event body site s choice = event body site s c := by
  obtain ⟨c, mem, move, seen⟩ := coverAll legal
  exact ⟨c, mem, move, seen body site⟩

inductive Issue where
  | initialization
  | exhausted
  | reentry
  | earlyReturn
  | failed (reason : Fault)
  deriving DecidableEq, Repr

def track (site : Nat) (pending : List Nat) : Event → Except Issue (List Nat)
  | .start id => if id ∈ pending then .error .reentry else .ok (id :: pending)
  | .result id true => .ok (pending.erase id)
  | .result id false =>
    if id ∈ pending then .error (.failed (.assertionFailed site)) else .ok pending
  | .other => .ok pending

/-- The current event advances the pending checks. Every check still
pending after this step has a finite completion in its own activation. -/
def Tracks (body site : Nat) (pending : List Nat) (s : State) (choice : Option Nat) : Prop :=
  ∃ owed, track site pending (event body site s choice) = .ok owed ∧
    ∀ id ∈ owed, ∃ t, step s choice = .running t ∧ MustFinish body site id t

theorem Tracks.accepted {pending : List Nat} {choice : Option Nat}
    (h : Tracks body site pending s choice) :
    Accepted body site s choice := by
  obtain ⟨_, record, finish⟩ := h
  intro id start
  rw [start, track] at record
  split at record <;> try contradiction
  cases record
  exact finish id (by simp)

/-- A tracked evaluation either completes in this activation or remains
pending until the next event for that activation. -/
theorem track.progress {pending owed : List Nat} {e : Event}
    (active : activation ∈ pending) (record : track site pending e = .ok owed) :
    e = .result activation true ∨ (e.activation? ≠ some activation ∧ activation ∈ owed) := by
  cases e with
  | start other =>
    rw [track] at record
    split at record <;> try contradiction
    rename_i fresh
    cases record
    exact .inr ⟨fun eq => fresh ((Option.some.inj eq).symm ▸ active),
      List.mem_cons_of_mem _ active⟩
  | result other value =>
    by_cases eq : activation = other
    · subst other
      cases value
      · simp [track, active] at record
      · exact .inl rfl
    refine .inr ⟨by simp [Event.activation?, Ne.symm eq], ?_⟩
    cases value
    · rw [track] at record
      split at record <;> try contradiction
      cases record
      exact active
    · cases record
      exact (List.mem_erase_of_ne eq).mpr active
  | other =>
    cases record
    exact .inr ⟨by simp [Event.activation?], active⟩

theorem MustFinish.ofTrack {pending : List Nat} (active : activation ∈ pending)
    (next : ∀ choice, LegalChoice s choice → Tracks body site pending s choice) :
    MustFinish body site activation s := by
  apply EvaluatesTo.ofStep
  intro choice legal
  obtain ⟨_, record, finish⟩ := next choice legal
  rcases track.progress active record with hit | ⟨fresh, keep⟩
  · exact .inl hit
  · exact .inr ⟨fresh, finish _ keep⟩

def Issue.interrupted : Outcome → Issue
  | .returned .. => .earlyReturn
  | .failed _ f => .failed f

-- A single runnable task needs no continuation to search for a second
-- choice. Keep that path tail recursive when the next step is symbolic.
def searchChoices (s : State) (visit : Option Nat → Option Issue) : Option Issue :=
  match s.extra.ready.toList with
  | [] => visit none
  | _ :: _ => (choices s).findSome? visit

private theorem searchChoices_eq (s : State) (visit : Option Nat → Option Issue) :
    searchChoices s visit = (choices s).findSome? visit := by
  unfold searchChoices
  split
  · rename_i empty
    cases h : visit none <;> simp [choices, empty, h]
  · rfl

/-- A successful search covers each legal dispatch, including an explicit
choice of the current task represented by the default dispatch. -/
theorem searchChoices.cover {visit : Option Nat → Option Issue} {choice : Option Nat}
    (ok : searchChoices s visit = none) (legal : LegalChoice s choice) :
    ∃ c, step s choice = step s c ∧ (∀ body site, event body site s choice = event body site s c) ∧
      visit c = none := by
  obtain ⟨c, mem, move, seen⟩ := coverAll legal
  rw [searchChoices_eq] at ok
  exact ⟨c, move, seen, List.findSome?_eq_none_iff.mp ok c mem⟩

/-- All later visits and all unfinished evaluations are obligations. -/
def Continuation (body site : Nat) (pending : List Nat) (s : State) : Prop :=
  Visits body site s ∧ ∀ id ∈ pending, MustFinish body site id s

/-- A call can resume execution. A terminal region discharges all
remaining visits without assuming that the region returns. -/
inductive Next where
  | resume (state : State)
  | done

def Next.requires (body site : Nat) (pending : List Nat) : Next → Prop
  | .resume t => Continuation body site pending t
  | .done => True

/-- Each shortcut must preserve all future visits and all unfinished
evaluations. Failure to match resumes the ordinary scan. -/
structure Shortcut (body site : Nat) where
  apply : List Nat → State → Option Next
  resume : ∀ {s result pending}, apply pending s = some result →
    result.requires body site pending → Continuation body site pending s

def Shortcut.none (body site : Nat) : Shortcut body site :=
  ⟨fun _ _ => Option.none, by intro _ _ _ h; contradiction⟩

/-- Explore each possible next dispatch. The bound must cover every path
to a stop. A timeout, a duplicate visit, or an unfinished evaluation fails
the check. The general assertion does not require this bound. -/
def scanWith {body site : Nat} (rule : Shortcut body site) : Nat → List Nat → Status → Option Issue
  | _, pending, .stopped o =>
    if pending.isEmpty then none else some (.interrupted o)
  | 0, _, .running _ => some .exhausted
  | n + 1, pending, .running u =>
    match rule.apply pending u with
    | some .done => none
    | some (.resume t) => scanWith rule n pending (.running t)
    | none =>
      searchChoices u fun choice =>
        match track site pending (event body site u choice) with
        | .error issue => some issue
        | .ok next => scanWith rule n next (step u choice)

abbrev scan (body site : Nat) := scanWith (.none body site)

def inspectWith {body site : Nat} (rule : Shortcut body site)
    (p : Program) (fuel : Nat) (world : FFI.World := {}) (args : List Value := []) :
    Option Issue :=
  match init p args world with
  | .running s => scanWith rule fuel [] (.running s)
  | .stopped _ => some .initialization

def inspect (p : Program) (body site fuel : Nat) (world : FFI.World := {}) : Option Issue :=
  inspectWith (.none body site) p fuel world

private def Checked (body site : Nat) (pending : List Nat) : Status → Prop
  | .stopped _ => pending = []
  | .running u => Continuation body site pending u

private theorem follow {pending : List Nat} {status : Status}
    (checked : Checked body site pending status) (owed : activation ∈ pending) :
    ∃ u, status = .running u ∧ MustFinish body site activation u := by
  cases status with
  | stopped _ => simp [show pending = [] from checked] at owed
  | running u => exact ⟨u, rfl, checked.2 activation owed⟩

variable {rule : Shortcut body site}

private theorem stop_checked {n : Nat} {pending : List Nat} {o : Outcome}
    (valid : scanWith rule n pending (.stopped o) = none) :
    Checked body site pending (.stopped o) := by
  simpa [scanWith, Checked] using valid

private theorem scanned {fuel : Nat} {pending : List Nat} {status : Status}
    (valid : scanWith rule fuel pending status = none) : Checked body site pending status := by
  induction fuel generalizing pending status with
  | zero =>
    cases status with
    | stopped => exact stop_checked valid
    | running => contradiction
  | succ n ih =>
    cases status with
    | stopped => exact stop_checked valid
    | running u =>
      rw [scanWith] at valid
      split at valid
      · rename_i found
        exact rule.resume found trivial
      · rename_i t found
        exact rule.resume found (ih valid)
      have next (choice) (legal : LegalChoice u choice) :
          ∃ owed, track site pending (event body site u choice) = .ok owed ∧
            Checked body site owed (step u choice) := by
        obtain ⟨c, move, seen, accepted⟩ := searchChoices.cover valid legal
        rw [move, seen]
        cases record : track site pending (event body site u c) with
        | error => simp [record] at accepted
        | ok owed =>
          exact ⟨owed, rfl, ih (by simpa [record] using accepted)⟩
      have tracked (choice) (legal : LegalChoice u choice) : Tracks body site pending u choice := by
        obtain ⟨owed, record, checked⟩ := next choice legal
        exact ⟨owed, record, fun _ active => follow checked active⟩
      refine ⟨Visits.ofStep ?_, fun _ active => .ofTrack active tracked⟩
      intro choice legal
      obtain ⟨_, _, continued⟩ := next choice legal
      refine ⟨(tracked choice legal).accepted, ?_⟩
      intro v move
      rw [move] at continued
      exact continued.1

theorem Visits.ofScanWith {fuel : Nat}
    (valid : scanWith rule fuel [] (.running s) = none) : Visits body site s :=
  (scanned valid).1

/-- Resume a scan with the evaluations that began before the current state. -/
theorem Visits.andPending_of_scan {fuel : Nat} {pending : List Nat}
    (valid : scan body site fuel pending (.running s) = none) :
    Visits body site s ∧ ∀ id ∈ pending, MustFinish body site id s :=
  scanned valid

end Assertion

open Assertion

/-- Check a site in its calling program. The input universe must be
inhabited, every legal input must install successfully, and every reachable
start must complete in the activation that started the evaluation. -/
structure AssertionHoldsAt (p : Program) (body site : Nat) (world : FFI.World := {}) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args
  check : ∀ args, Arguments p args → ∃ s, init p args world = .running s ∧ Visits body site s

/-- Specialize to an assertion in the entry body. -/
abbrev AssertionHolds (p : Program) (site : Nat) : Prop := AssertionHoldsAt p p.entry site

/-- Specialize the assertion to a state reached by the default scheduler. -/
theorem AssertionHoldsAt.atRun {p : Program} {body site : Nat} {world : FFI.World}
    {args : List Value} (proof : AssertionHoldsAt p body site world) (valid : Arguments p args)
    {n : Nat} {s : State} (reached : run n (init p args world) = .running s) :
    Accepted body site s none := by
  obtain ⟨first, initOk, visits⟩ := proof.check args valid
  rw [initOk] at reached
  exact visits s (.ofRun reached) none trivial

theorem AssertionHoldsAt.noArgs {p : Program} {body site : Nat} {s : State} {world : FFI.World}
    (start : init p [] world = .running s) (checked : Visits body site s)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world := by
  refine ⟨present, by simp [empty], ⟨[], by simp [Arguments, empty]⟩, ?_⟩
  intro args h
  have eq := h.1
  rw [empty] at eq
  cases List.map_eq_nil_iff.mp eq
  exact ⟨s, start, checked⟩

/-- Prove a concrete program from a parameterless entry. An invalid
initialization fails this rule before any instructions can be checked. -/
theorem AssertionHoldsAt.ofScanWith {p : Program} {body site : Nat} {world : FFI.World}
    (rule : Shortcut body site) (fuel : Nat)
    (valid : inspectWith rule p fuel world = none)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world := by
  unfold inspectWith at valid
  cases start : init p [] world <;> rw [start] at valid
  · exact .noArgs start (.ofScanWith valid) empty present
  · contradiction

theorem AssertionHoldsAt.ofScan {p : Program} {body site : Nat} {world : FFI.World} (fuel : Nat)
    (valid : inspect p body site fuel world = none)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site world :=
  .ofScanWith (.none body site) fuel valid empty present

/-- The external environment may choose a new result at each interaction.
Quantification includes the progress choices of every partial call. -/
def AssertionHoldsWith (p : Program) (body site : Nat) (bindings : FFI.Bindings) : Prop :=
  ∀ oracle : FFI.Oracle, AssertionHoldsAt p body site { bindings, oracle }

end SomeLang.Runtime
