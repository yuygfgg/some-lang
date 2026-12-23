import Lean
import SomeLang.Runtime.Assertion.Segment

/-!
A law exposes a Lean predicate on source types and operations. An import
selects a definition. Only a proof of an application establishes a fact.
The proof driver supplies the same program and foreign implementations that
it uses to check the assertion.
-/

namespace SomeLang.Law
open Lean

/-- A runtime closure argument has a fixed target and possibly stateful captures. -/
structure Closure where
  layout : Nat
  tag : Nat
  deriving Lean.ToExpr, Hashable, BEq

def Closure.value (c : Closure) (fields : Fields) : Value :=
  .aggregate c.layout (some c.tag) fields

def Closure.Admits (c : Closure) (p : Program) (fields : Fields) : Prop :=
  (c.value fields).valid ∧ (c.value fields).matchesLayout p.layouts false = true

/-- The index belongs to this particular program. A closure body also has
an environment parameter. The signature alone does not identify the code. -/
structure Operation where
  program : Runtime.Program
  body : Nat
  bindings : FFI.Bindings
  environment : Option Closure := none

namespace Operation
open SomeLang.Runtime

/-- Run the selected operation as an entry with fresh input storage. A
contract for a call in a live heap must also account for the caller. -/
def start (op : Operation) (args : List Value) (oracle : FFI.Oracle) : Status :=
  init {op.program with entry := op.body} args {bindings := op.bindings, oracle}

/-- Add the compiler's hidden exclusive reference to the closure. An empty
capture domain cannot prove a property vacuously. -/
def onInputs (op : Operation) (args : List Value) (test : List Value → Prop) : Prop :=
  match op.environment with
  | none => test args
  | some c =>
    Assertion.Independent op.program (.aggregate c.layout) ∧
    (∃ fields, c.Admits op.program fields) ∧
    ∀ fields, c.Admits op.program fields → test (.unique (c.value fields) :: args)

private theorem onInputs.map {op : Operation} {args : List Value} {P Q : List Value → Prop}
    (h : op.onInputs args P) (f : ∀ xs, P xs → Q xs) : op.onInputs args Q := by
  unfold onInputs at *
  cases e : op.environment <;> rw [e] at h
  · exact f _ h
  · exact ⟨h.1, h.2.1, fun _ ok => f _ (h.2.2 _ ok)⟩

/-- Report updates to source arguments only. A proof about the captures can
inspect the raw observation obtained from `start`. -/
def visible (op : Operation) : Observation → Observation
  | .stopped (.returned value updates) =>
    match op.environment, updates with
    | none, _ => .stopped (.returned value updates)
    | some _, _ :: rest => .stopped (.returned value rest)
    | some _, [] => .unavailable .badArguments
  | out => out

/-- Every fair execution must return this result for all admissible capture
states and every external choice permitted by the selected bindings. -/
def Returns (op : Operation) (args : List Value) (value : Value) (updates : List Slot := []) : Prop :=
  op.onInputs args fun xs =>
    ∀ oracle, ∃ s, op.start xs oracle = .running s ∧
      ∀ σ, Legal s σ → Fair s σ →
        ∃ n, op.visible (trace s σ n).observe = .stopped (.returned value updates)

-- Check a finite run only when all legal choices give the same step.
-- A call that wakes a competing task needs a different proof.
private def check : Nat → Status → Observation
  | 0, status => status.observe
  | _ + 1, .stopped o => (Status.stopped o).observe
  | n + 1, .running s =>
    if s.extra.ready.toList.isEmpty then check n (step s) else .running s.point

private theorem check_correct {op : Operation} {fuel : Nat} {s : State} {o : SomeLang.Outcome}
    (done : op.visible (check fuel (.running s)) = .stopped o) {σ : Schedule} (legal : Legal s σ) :
    ∃ n, op.visible (trace s σ n).observe = .stopped o := by
  induction fuel generalizing s σ with
  | zero => contradiction
  | succ n ih =>
    rw [check] at done
    split at done
    · rename_i alone
      have only := (Assertion.soleChoice (body := 0) (site := 0) alone (legal 0 s rfl)).1
      rw [← only] at done
      cases h : step s (σ 0) <;> rw [h] at done
      · obtain ⟨k, hit⟩ := ih done (legal.tail h)
        exact ⟨k + 1, by rw [trace_tail h]; exact hit⟩
      · refine ⟨1, ?_⟩
        rw [show trace s σ 1 = _ from h]
        cases n <;> exact done
    · contradiction

/-- The bound is a proof parameter. The exported law can use the unbounded
`Returns` proposition regardless of which tactic discharges this equation. -/
def observe (op : Operation) (args : List Value) (oracle : FFI.Oracle) (fuel : Nat) : Observation :=
  match op.start args oracle with
  | .running s => op.visible (check fuel (.running s))
  | .stopped _ => .unavailable .badArguments

theorem Returns.ofCheck {op : Operation} {args : List Value} {value : Value} {updates : List Slot}
    (fuel : Nat)
    (ok : op.onInputs args fun xs =>
      ∀ oracle, op.observe xs oracle fuel = .stopped (.returned value updates)) :
    op.Returns args value updates := by
  refine ok.map ?_
  intro xs ok oracle
  specialize ok oracle
  unfold observe at ok
  cases h : op.start xs oracle <;> rw [h] at ok
  · exact ⟨_, rfl, fun _ legal _ => check_correct ok legal⟩
  · contradiction

end Operation

/-- The source type and the operations selected for its interface bounds. -/
structure TypeBinding where
  program : Runtime.Program
  ty : Ty
  operations : List (String × Operation)

def TypeBinding.operation? (t : TypeBinding) (name : String) : Option Operation :=
  t.operations.lookup name

/-- Describe the arguments in some-lang syntax. The compiler checks these
parameters against the actual Lean binder kinds before instantiation. -/
structure Export where
  decl : Name
  params : String

initialize exports : SimplePersistentEnvExtension Export NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun names e => names.insert e.decl
    addImportedFn := mkStateFromImportedEntries (fun names e => names.insert e.decl) {}
  }

/-- The host accepts only the two binding forms that it constructs. No
implicit propositions, instance arguments or dependent proof terms can
silently change the law selected by a source program. -/
def argumentKinds (info : ConstantInfo) : Except String (Array String) := do
  let .defnInfo defn := info | throw "expected a definition"
  unless defn.safety == .safe && info.levelParams.isEmpty do
    throw "expected a safe definition without universe parameters"
  let mut ty := defn.type
  let mut kinds := #[]
  while let .forallE _ binder body bi := ty do
    unless bi.isExplicit do throw "expected explicit parameters"
    if binder.isConstOf ``TypeBinding then kinds := kinds.push "type"
    else if binder.isConstOf ``Operation then kinds := kinds.push "operation"
    else throw "expected a Law.TypeBinding or Law.Operation parameter"
    ty := body
  unless ty.isProp do throw "expected a predicate with result Prop"
  if kinds.isEmpty then throw "expected at least one argument"
  return kinds

syntax (name := someLawAttr) "some_law" ppSpace str : attr

initialize registerBuiltinAttribute {
  name := `someLawAttr
  descr := "export a Lean predicate to some-lang proof declarations"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    let `(attr| some_law $params:str) := stx | throwError "invalid some_law attribute"
    unless kind == .global do throwError "[some_law] requires a public declaration"
    ensureAttrDeclIsPublic `some_law name kind
    let env ← getEnv
    if (env.getModuleIdxFor? name).isSome || isPrivateName name then
      throwError "[some_law] must mark a public definition in its own module"
    let .str _ short := name | throwError "expected a named law"
    if (exports.getEntries env).any (fun e => e.decl.getString! == short) then
      throwError "duplicate law export '{short}'"
    if params.getString.trimAscii.isEmpty then throwError "expected a some-lang parameter list"
    if let .error msg := argumentKinds (← getConstInfo name) then
      throwError "invalid law {name}: {msg}"
    modifyEnv fun env => exports.addEntry env ⟨name, params.getString⟩
}

end SomeLang.Law
