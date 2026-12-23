import Lean
import SomeLang.Runtime.Assertion

/-!
A proof of a generic definition quantifies over instantiations of its MIR.
Only the compiler can designate type and operation slots. The instruction
stream of the entry and of each ordinary helper stays fixed. Instantiation
produces an ordinary Runtime.Program, evaluated by the same scheduler.
-/

namespace SomeLang.Proof
open SomeLang.Runtime

structure Family where
  /-- Indices reserved for type parameters in the template layout table. -/
  types : List Nat := []
  /-- Abstract interface methods and callable parameters in the body table. -/
  operations : List Nat := []
  /-- Layout, tag and body of each callable argument with an open environment. -/
  captures : List (Nat × Nat × Nat) := []
  deriving Lean.ToExpr, Hashable, Inhabited, Repr, BEq

@[export sl_family] def family (types operations : List Nat) : Family :=
  {types, operations}

@[export sl_family_callback] def familyCallback (f : Family) (layout tag body : Nat) : Family :=
  {f with captures := (layout, tag, body) :: f.captures}

namespace Family

/-- Extra definitions belong to the implementation. All indices in supplied
bodies and layouts refer to the final program, including its fixed prefix. -/
structure Substitution where
  typeAt : Nat → Ty
  method : Nat → Body
  environment : Nat → List Ty := fun _ => []
  bodies : List Body := []
  layouts : List Layout := []
  destructors : List (Ty × Nat) := []
  resources : List (Nat × Resource) := []

def replace (f : Family) (s : Substitution) : Ty → Ty
  | .aggregate i => if i ∈ f.types then s.typeAt i else .aggregate i
  | .buffer t => .buffer (replace f s t)
  | .array t => .array (replace f s t)
  | .boxed t => .boxed (replace f s t)
  | .shared t => .shared (replace f s t)
  | .exclusive t => .exclusive (replace f s t)
  | .sharedSlice t => .sharedSlice (replace f s t)
  | .exclusiveSlice t => .exclusiveSlice (replace f s t)
  | t => t

def layout (f : Family) (s : Substitution) (i : Nat) : Layout → Layout
  | .tuple ts => .tuple (ts.map (f.replace s))
  | .inlineArray t n => .inlineArray (f.replace s t) n
  | .record owner fields => .record owner (fields.map (fun (n,t) => (n,f.replace s t)))
  | .enumTy owner variants => .enumTy owner (variants.map (fun (n,ts) => (n,ts.map (f.replace s))))
  | .callable envs => .callable (envs.mapIdx fun tag ts =>
    match f.captures.find? (fun (idx, t, _) => idx == i && tag == t) with
    | some (_, _, body) => s.environment body
    | none => ts.map (f.replace s))

def resource (f : Family) (s : Substitution) : Resource → Resource
  | .matrix t => .matrix (f.replace s t)
  | .rowView t => .rowView (f.replace s t)
  | .atomic t => .atomic (f.replace s t)
  | .shared t => .shared (f.replace s t)
  | .claim t => .claim (f.replace s t)
  | .task t => .task (f.replace s t)
  | r => r

def body (f : Family) (s : Substitution) (b : Body) : Body :=
  { b with locals := b.locals.map fun l => {l with ty := f.replace s l.ty} }

def instantiate (f : Family) (p : Program) (s : Substitution) : Program :=
  { p with
    bodies := (p.bodies.mapIdx fun i b =>
      if i ∈ f.operations then s.method i else f.body s b) ++ s.bodies
    layouts := p.layouts.mapIdx (f.layout s) ++ s.layouts
    destructors := p.destructors.map (fun (t, k) => (f.replace s t, k)) ++ s.destructors
    resources := p.resources.map (fun (k, r) => (k, f.resource s r)) ++ s.resources }

private def signature (b : Body) : List Local × Option Ty :=
  (b.locals.filter (·.role.isParameter), (b.locals[b.returnLocal]?).map (·.ty))

/-- The quantifier ranges over all implementations of the required shape,
including implementations never called by the current executable. The
input restrictions match those of an independent proof for a concrete function.
Successful initialization and all execution claims remain proof obligations. -/
structure Instance (f : Family) (p : Program) where
  subst : Substitution
  compatible : ∀ i ∈ f.operations, ∃ b, p.bodies[i]? = some b ∧
    signature (subst.method i) = signature (f.body subst b)
  independent : ∀ t ∈ Assertion.parameterTypes (f.instantiate p subst),
    Assertion.Independent (f.instantiate p subst) t
  inhabited : ∃ args, Assertion.Arguments (f.instantiate p subst) args

variable {f : Family} {p : Program}

def Instance.program (i : Instance f p) := f.instantiate p i.subst

def Instance.ty (i : Instance f p) (t : Ty) := f.replace i.subst t

end Family
end SomeLang.Proof
