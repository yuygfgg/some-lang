import SomeLang.Runtime.Value
import Std.Data.HashSet.Basic
import Std.Data.TreeMap.Basic

/-!
Storage for resources that outlive an activation. Resource identifiers stay
stable when handles move. The current task's stack lives in the machine.
Only parked or preempted tasks store their stacks here.
-/

namespace SomeLang.Runtime

structure Generator where
  allocation : Nat
  body : Nat
  block : Nat
  locals : Array Nat
  active : List Nat
  outward : List (Nat × Nat) := []
  running : Bool := false
  completed : Bool := false
  deriving Repr, Inhabited

structure Matrix where
  allocation : Nat
  rows : Nat
  columns : Nat
  elements : Array Nat
  deriving Repr, Inhabited

inductive RowLayout where
  | indices (rows : Array Nat)
  | stride (first count step : Nat)
  deriving Repr, Inhabited

structure RowView where
  source : Nat
  layout : RowLayout
  dependencies : List Reference
  deriving Repr, Inhabited

structure Package where
  payload : Nat
  -- The unique claimant also owns a reference to the package.
  references : Nat := 1
  claimed : Bool := false
  deriving Repr, Inhabited

inductive TaskStatus where
  | runnable
  | waiting (child : Nat)
  | waitingGroup (group : Nat)
  | completed (result : Nat)
  deriving Repr, BEq, Inhabited

inductive Completion where
  | root
  | handle (owner : Nat) (waiter : Option Nat)
  | group (id : Nat)
  deriving Repr, Inhabited

structure TaskInfo where
  status : TaskStatus := .runnable
  stack : List Frame := []
  completion : Completion := .root
  environment : Option Nat := none
  cancelled : Bool := false
  deriving Repr, Inhabited

structure TaskGroup where
  owner : Nat
  parent : Nat
  active : Nat := 0
  deriving Repr, Inhabited

/-- The front is in dispatch order. The back is in reverse insertion order. -/
structure Ready where
  front : List Nat := []
  back : List Nat := []
  deriving Repr, Inhabited

structure Extra where
  nextHandle : Nat := 0
  generators : Std.TreeMap Nat Generator := ∅
  matrices : Std.TreeMap Nat Matrix := ∅
  views : Std.TreeMap Nat RowView := ∅
  atomics : Std.TreeMap Nat Value := ∅
  packages : Std.TreeMap Nat Package := ∅
  current : Nat := 0
  tasks : Std.TreeMap Nat TaskInfo := (∅ : Std.TreeMap Nat TaskInfo).insert 0 {}
  ready : Ready := {}
  groups : Std.TreeMap Nat TaskGroup := ∅
  outstanding : Std.TreeMap Nat Nat := ∅
  deriving Repr, Inhabited

/-- Follow owned storage during cleanup. A shared package belongs to the
final handle only. An ordinary borrow never transfers its payload. -/
def Extra.ownedCells (e : Extra) (kind : HandleKind) (id : Nat) : List Nat :=
  match kind with
  | .generator => (e.generators.get? id).map (·.locals.toList) |>.getD []
  | .matrix => (e.matrices.get? id).map (·.elements.toList) |>.getD []
  | .shared =>
    match e.packages.get? id with
    | some p => if p.references = 1 then [p.payload] else []
    | none => []
  | _ => []

/-- Split views can share the same source loan. -/
def Extra.holders (e : Extra) (kind : HandleKind) (id : Nat) : List Nat :=
  match kind with
  | .rowView => (e.views.get? id).map (fun v => v.dependencies.map (·.holder)) |>.getD []
  | _ => []

/-- A split dependency is internal to a region only if the region
contains every view that still retains that dependency. -/
def Extra.internalViewHolders (e : Extra) (viewIds : List Nat) : List Nat := Id.run do
  if viewIds.isEmpty then return []
  let region := Std.HashSet.ofList viewIds
  let mut external : Std.HashSet Nat := ∅
  for (id, view) in e.views do
    unless region.contains id do
      for r in view.dependencies do external := external.insert r.holder
  return ((viewIds.flatMap (e.holders .rowView)).filter (!external.contains ·)).eraseDups

end SomeLang.Runtime
