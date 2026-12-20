import SomeLang.Runtime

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
  | passed (activation : Nat)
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
      | .ok true => .passed f.id
      | _ => .other
    | _ => .other

def event (body site : Nat) (s : State) : Option Nat → Event
  | none => observe body site s
  | some id =>
    match selectTask s id with
    | .ok selected => observe body site selected
    | .error _ => .other

def LegalChoice (s : State) : Option Nat → Prop
  | none => True
  | some id => id ∈ s.extra.runnable

inductive Reachable (initial : State) : State → Prop
  | refl : Reachable initial initial
  | next {s t choice} (before : Reachable initial s) (legal : LegalChoice s choice)
      (move : step s choice = .running t) : Reachable initial t

abbrev Schedule := Nat → Option Nat

def trace (s : State) (σ : Schedule) : Nat → Status
  | 0 => .running s
  | n + 1 =>
    match trace s σ n with
    | .running t => step t (σ n)
    | .stopped o => .stopped o

def atTime (body site : Nat) (s : State) (σ : Schedule) (n : Nat) : Event :=
  match trace s σ n with
  | .running t => event body site t (σ n)
  | .stopped _ => .other

def Legal (s : State) (σ : Schedule) : Prop :=
  ∀ n t, trace s σ n = .running t → LegalChoice t (σ n)

/-- A task that remains runnable must eventually execute an instruction.
A stopped run cannot starve a task. In particular no abort or deadlock
can be excluded on fairness grounds. -/
def WeaklyFair (s : State) (σ : Schedule) : Prop :=
  ∀ id n, (∀ j ≥ n, ∃ t, trace s σ j = .running t ∧ id ∈ t.extra.runnable) →
    ∃ j ≥ n, ∃ t, trace s σ j = .running t ∧ (σ j).getD t.extra.current = id

/-- Explicitly include every finite schedule followed by round-robin. -/
def Fair (s : State) (σ : Schedule) : Prop :=
  WeaklyFair s σ ∨ ∃ n, ∀ j ≥ n, σ j = none

def MustFinish (body site activation : Nat) (s : State) : Prop :=
  ∀ σ, Legal s σ → Fair s σ →
    ∃ k, atTime body site s σ k = .passed activation ∧
      ∀ j < k, atTime body site s σ j ≠ .start activation

def Accepted (body site : Nat) (s : State) (choice : Option Nat) : Prop :=
  ∀ activation, event body site s choice = .start activation →
    ∃ t, step s choice = .running t ∧ MustFinish body site activation t

def Visits (body site : Nat) (initial : State) : Prop :=
  ∀ s, Reachable initial s → ∀ choice, LegalChoice s choice → Accepted body site s choice

variable {body site activation : Nat} {s t : State} {σ : Schedule}

def tail (σ : Schedule) : Schedule := fun i => σ (i + 1)

theorem trace_tail (move : step s (σ 0) = .running t) (n : Nat) :
    trace s σ (n + 1) = trace t (tail σ) n := by
  induction n with
  | zero => exact move
  | succ n ih => rw [trace, ih, trace]; rfl

theorem Legal.tail (h : Legal s σ) (move : step s (σ 0) = .running t) :
    Legal t (tail σ) := by
  intro n u reached
  exact h (n + 1) u ((trace_tail move n).trans reached)

theorem Fair.tail (h : Fair s σ) (move : step s (σ 0) = .running t) :
    Fair t (tail σ) := by
  rcases h with weak | ⟨n, defaults⟩
  · left
    intro id n runnable
    have always : ∀ j ≥ n + 1, ∃ u, trace s σ j = .running u ∧ id ∈ u.extra.runnable := by
      rintro (_ | j) hj
      · omega
      rw [trace_tail move]
      exact runnable j (by omega)
    obtain ⟨j, hj, u, reached, selected⟩ := weak id (n + 1) always
    cases j with
    | zero => omega
    | succ j =>
      rw [trace_tail move] at reached
      exact ⟨j, by omega, u, reached, selected⟩
  · exact .inr ⟨n, fun j hj => defaults (j + 1) (by omega)⟩

theorem MustFinish.default (h : MustFinish body site activation s) :
    ∃ k, atTime body site s (fun _ => none) k = .passed activation ∧
      ∀ j < k, atTime body site s (fun _ => none) j ≠ .start activation :=
  h _ (fun _ _ _ => trivial) (.inr ⟨0, fun _ _ => rfl⟩)

theorem MustFinish.ofStep
    (go : ∀ choice, LegalChoice s choice →
      event body site s choice = .passed activation ∨
      (event body site s choice ≠ .start activation ∧
        ∃ u, step s choice = .running u ∧ MustFinish body site activation u)) :
    MustFinish body site activation s := by
  intro σ legal fair
  rcases go (σ 0) (legal 0 s rfl) with hit | ⟨fresh, u, move, rest⟩
  · exact ⟨0, hit, by simp⟩
  obtain ⟨k, hit, noStart⟩ := rest (tail σ) (legal.tail move) (fair.tail move)
  have shifted (n : Nat) : atTime body site s σ (n + 1) = atTime body site u (tail σ) n := by
    unfold atTime
    rw [trace_tail move]
    rfl
  refine ⟨k + 1, (shifted k).trans hit, ?_⟩
  rintro (_ | j) hj
  · exact fresh
  rw [shifted]
  exact noStart j (by omega)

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

theorem Reachable.trans {u : State} (first : Reachable s t) (last : Reachable t u) :
    Reachable s u := by
  induction last with
  | refl => exact first
  | next _ legal move ih => exact .next ih legal move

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

private theorem cover (body site : Nat) {choice : Option Nat} (legal : LegalChoice s choice) :
    ∃ c ∈ choices s, step s choice = step s c ∧ event body site s choice = event body site s c := by
  cases choice with
  | none => exact ⟨none, by simp [choices], rfl, rfl⟩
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
        · simp [event, select_current found current]
      exact ⟨some id, queued pending, rfl, rfl⟩
    exact ⟨some id, queued legal, rfl, rfl⟩

private def track (pending : List Nat) : Event → Option (List Nat)
  | .start id => if id ∈ pending then none else some (id :: pending)
  | .passed id => some (pending.erase id)
  | .other => some pending

inductive Issue where
  | initialization
  | exhausted
  | reentry
  | earlyReturn
  | failed (reason : Fault)
  deriving DecidableEq, Repr

private def interrupted : Outcome → Issue
  | .returned .. => .earlyReturn
  | .failed _ f => .failed f

/-- Explore each possible next dispatch. The bound must cover every path
to a stop. A timeout, a duplicate visit, or an unfinished evaluation fails
the check. The general assertion does not require this bound. -/
def scan (body site : Nat) : Nat → List Nat → Status → Option Issue
  | _, pending, .stopped o => if pending.isEmpty then none else some (interrupted o)
  | 0, _, .running _ => some .exhausted
  | n + 1, pending, .running u =>
    (choices u).findSome? fun choice =>
      match track pending (event body site u choice) with
      | none => some .reentry
      | some next => scan body site n next (step u choice)

def inspect (p : Program) (body site fuel : Nat) : Option Issue :=
  match init p [] with
  | .running s => scan body site fuel [] (.running s)
  | .stopped _ => some .initialization

private def Checked (body site : Nat) (pending : List Nat) : Status → Prop
  | .stopped _ => pending = []
  | .running u => Visits body site u ∧ ∀ id ∈ pending, MustFinish body site id u

private theorem follow {pending : List Nat} {status : Status}
    (checked : Checked body site pending status) (owed : activation ∈ pending) :
    ∃ u, status = .running u ∧ MustFinish body site activation u := by
  cases status with
  | stopped _ =>
    change pending = [] at checked
    simp [checked] at owed
  | running u => exact ⟨u, rfl, checked.2 activation owed⟩

private theorem scanned {fuel : Nat} {pending : List Nat} {status : Status}
    (valid : scan body site fuel pending status = none) : Checked body site pending status := by
  induction fuel generalizing pending status with
  | zero =>
    cases status with
    | stopped => cases pending <;> first | rfl | contradiction
    | running => contradiction
  | succ n ih =>
    cases status with
    | stopped => cases pending <;> first | rfl | contradiction
    | running u =>
      have next (choice) (legal : LegalChoice u choice) :
          ∃ owed, track pending (event body site u choice) = some owed ∧
            Checked body site owed (step u choice) := by
        obtain ⟨c, hc, move, seen⟩ := cover body site legal
        rw [move, seen]
        rw [scan] at valid
        have accepted := List.findSome?_eq_none_iff.mp valid c hc
        cases record : track pending (event body site u c) with
        | none => simp [record] at accepted
        | some owed =>
          exact ⟨owed, rfl, ih (by simpa [record] using accepted)⟩
      refine ⟨Visits.ofStep ?_, ?_⟩
      · intro choice legal
        obtain ⟨owed, recorded, continued⟩ := next choice legal
        constructor
        · intro id start
          rw [start, track] at recorded
          split at recorded <;> try contradiction
          cases recorded
          exact follow continued (by simp)
        · intro v move
          rw [move] at continued
          exact continued.1
      · intro id active
        apply MustFinish.ofStep
        intro choice legal
        obtain ⟨owed, recorded, continued⟩ := next choice legal
        cases observed : event body site u choice <;> rw [observed, track] at recorded
        · split at recorded <;> try contradiction
          rename_i fresh
          cases recorded
          exact .inr ⟨fun eq => fresh ((Event.start.inj eq).symm ▸ active),
            follow continued (List.mem_cons_of_mem _ active)⟩
        · rename_i other
          cases recorded
          by_cases eq : id = other
          · exact .inl (by rw [eq])
          exact .inr ⟨by simp, follow continued ((List.mem_erase_of_ne eq).mpr active)⟩
        · cases recorded
          exact .inr ⟨by simp, follow continued active⟩

end Assertion

open Assertion

/-- Check a site in its calling program. The input universe must be
inhabited, every legal input must install successfully, and every reachable
start must complete in the activation that started the evaluation. -/
structure AssertionHoldsAt (p : Program) (body site : Nat) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args
  check : ∀ args, Arguments p args → ∃ s, init p args = .running s ∧ Visits body site s

/-- Specialize to an assertion in the entry body. -/
abbrev AssertionHolds (p : Program) (site : Nat) : Prop := AssertionHoldsAt p p.entry site

theorem AssertionHoldsAt.noArgs {p : Program} {body site : Nat} {s : State}
    (start : init p [] = .running s) (checked : Visits body site s)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site := by
  refine ⟨present, by simp [empty], ⟨[], by simp [Arguments, empty]⟩, ?_⟩
  intro args h
  have eq := h.1
  rw [empty] at eq
  cases List.map_eq_nil_iff.mp eq
  exact ⟨s, start, checked⟩

/-- Prove a concrete program from a parameterless entry. An invalid
initialization fails this rule before any instructions can be checked. -/
theorem AssertionHoldsAt.ofScan {p : Program} {body site : Nat} (fuel : Nat)
    (valid : inspect p body site fuel = none)
    (empty : parameterTypes p = [] := by rfl)
    (present : existsStart p body site = true := by rfl) :
    AssertionHoldsAt p body site := by
  unfold inspect at valid
  cases start : init p [] <;> rw [start] at valid
  · exact .noArgs start (scanned valid).1 empty present
  · contradiction

end SomeLang.Runtime
