import Lean
import SomeLang.Runtime.Assertion.Scope

/-!
Several callable arguments can share one runtime layout. A proof binding
fixes the tag in each such *entry* slot. It leaves the captures, all other
values, and every subsequent call (including recursion) unconstrained.
-/

namespace SomeLang.Runtime
open Assertion

namespace Selection

/-- Tags follow the source parameter order. An absent tag leaves that
slot unrestricted. An empty list means no more restrictions. -/
abbrev Tags := List (Option Nat)

def acceptsValue (tag : Option Nat) (v : Value) : Prop :=
  match tag with
  | none => True
  | some n => match v with
    | .aggregate _ actual _ => actual = some n
    | _ => False

def accepts : Tags → List Value → Prop
  | [], _ => True
  | _ :: _, [] => False
  | t :: ts, v :: vs => acceptsValue t v ∧ accepts ts vs

theorem accepts_cons (tags : Tags) (v : Value) (vs : List Value) :
    accepts tags (v :: vs) ↔ acceptsValue tags.head?.join v ∧ accepts tags.tail vs := by
  cases tags <;> simp [accepts, acceptsValue]

inductive Kind where
  | assertion
  | requirement
  | reach (guards : List Nat)
  deriving Lean.ToExpr

/-- Reuse the same obligations as an ordinary independent entry. -/
def Kind.check (kind : Kind) (p : Program) (body site : Nat) (world : FFI.World)
    (args : List Value) : Prop :=
  match kind with
  | .assertion => ∃ s, init p args world = .running s ∧ Visits body site s
  | .requirement => ∃ s f, init p args world = .running s ∧
      s.stack.head? = some f ∧ Requirements body site f.id s
  | .reach guards => ∃ s f, init p args world = .running s ∧
      s.stack.head? = some f ∧ Reaches body site f.id (some guards) s

def Kind.inspect (kind : Kind) (p : Program) {body site : Nat} (rule : Shortcut body site)
    (fuel : Nat) (world : FFI.World) (args : List Value) : Option Issue :=
  match kind with
  | .assertion => inspectWith rule p fuel world args
  | .requirement => inspectRequire rule p fuel world args
  | .reach guards => inspectReach p body site (some guards) fuel world args

theorem Kind.ofScan {kind : Kind} {p : Program} {body site : Nat} {rule : Shortcut body site}
    {fuel : Nat} {world : FFI.World} {args : List Value}
    (ok : kind.inspect p rule fuel world args = none) : kind.check p body site world args := by
  cases kind <;> simp only [Kind.inspect, Kind.check] at *
  · unfold inspectWith at ok
    cases start : init p args world <;> rw [start] at ok
    · exact ⟨_, rfl, Visits.ofScanWith ok⟩
    · contradiction
  · unfold inspectRequire at ok
    obtain ⟨s, f, start, frame, scan⟩ := inspected ok
    exact ⟨s, f, start, frame, .ofScan scan⟩
  · unfold inspectReach at ok
    obtain ⟨s, f, start, frame, scan⟩ := inspected ok
    exact ⟨s, f, start, frame, .ofScan scan⟩

end Selection

/-- Selecting callbacks must leave a nonempty input domain. The program
and the scheduler do not change, and installation remains an obligation. -/
structure SelectedHoldsAt (p : Program) (body site : Nat) (tags : Selection.Tags)
    (kind : Selection.Kind) (world : FFI.World := {}) : Prop where
  present : existsStart p body site = true
  independent : ∀ t ∈ parameterTypes p, Independent p t
  inhabited : ∃ args, Arguments p args ∧ Selection.accepts tags args
  check : ∀ args, Arguments p args → Selection.accepts tags args →
    kind.check p body site world args

def SelectedHoldsWith (p : Program) (body site : Nat) (tags : Selection.Tags)
    (kind : Selection.Kind) (bindings : FFI.Bindings) : Prop :=
  ∀ oracle : FFI.Oracle, SelectedHoldsAt p body site tags kind { bindings, oracle }

end SomeLang.Runtime
