import SomeLang.Runtime.IR

/-!
Runtime descriptors name storage by cell number. A move transfers a reference
occurrence unchanged. Copying a shared reference creates a fresh holder.
-/

namespace SomeLang.Runtime

abbrev Failure := SomeLang.Fault

inductive HandleKind where
  | generator | task | taskGroup | atomic | shared | claim | matrix | rowView
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A view retains the identity and physical order of the complete sequence.
`start` is a physical offset. `length` counts the accessible elements.
For a lane set, `stride` is the original row width and `lanes` counts the
remaining columns. An empty view still needs a live source allocation. -/
structure Sequence where
  allocation : Nat
  source : Nat
  elements : Array Nat
  start : Nat
  length : Nat
  element : Ty
  descriptor : Nat
  stride : Nat := 1
  lanes : Option Nat := none
  deriving Repr, BEq, Inhabited

def Sequence.contiguous (s : Sequence) : Bool :=
  s.stride == 1 && s.lanes.isNone

def Sequence.position (s : Sequence) (i : Nat) : Nat :=
  match s.lanes with
  | none => s.start + i * s.stride
  | some n => s.start + (i / n) * s.stride + (i % n)

def Sequence.cells (s : Sequence) : List Nat :=
  if s.contiguous then (s.elements.extract s.start (s.start + s.length)).toList
  else (List.range s.length).filterMap fun i => s.elements[s.position i]?

def Sequence.target (s : Sequence) : Nat :=
  if s.length == 0 then s.descriptor else s.elements[s.start]?.getD s.descriptor

structure Reference where
  cell : Nat
  allocation : Nat
  mode : RefMode
  authority : List Nat
  holder : Nat
  sequence : Option Sequence := none
  deriving Repr, BEq, Inhabited

/-- Access can include heap payloads. Only inline cells need fixed addresses. -/
structure Grant where
  id : Nat
  mode : RefMode
  target : List Nat
  addresses : List Nat
  parents : List Nat
  holders : List Nat
  sequence : Bool := false
  /-- A closure environment grants each capture independently. -/
  captures : Bool := false
  deriving Repr, BEq, Inhabited

inductive Datum where
  | scalar (value : SomeLang.Value)
  | pointer (id : Nat)
  | aggregate (tag : Option Nat) (fields : List Nat)
  | array (allocation descriptor capacity : Nat) (elements : Array Nat)
  | boxed (payload : Nat)
  | ref (reference : Reference)
  | handle (kind : HandleKind) (id : Nat)
  deriving Repr, BEq, Inhabited

structure Cell where
  allocation : Nat
  ty : Ty
  live : Bool := true
  value : Option Datum := none
  deriving Repr, BEq, Inhabited

structure Location where
  cell : Nat
  authority : List Nat := []
  readOnly : Bool := false
  sequence : Option Sequence := none
  temporary : Bool := false
  deriving Repr, BEq, Inhabited

/-- The call stack records the continuation of each returning activation. -/
inductive Resume where
  | entry
  | caller (dst next : Nat)
  | callback
  | cleanup (receiver : Nat)
  | generator (id dst next : Nat)
  | task (id : Nat)
  deriving Repr, BEq, Inhabited

/-- A cleanup may suspend to run user code. Keep the remaining work with
the frame, including a staged replacement that already left its source. -/
inductive Work where
  | visit (cell : Nat) (authority : List Nat := [])
  | components (cell : Nat) (authority : List Nat := [])
  | finish (cell : Nat) (authority : List Nat := [])
  | release (allocation : Nat)
  | retire (cell : Nat)
  | install (cell : Nat) (value : Datum) (authority : List Nat := [])
  | finishTask (id result : Nat)
  | finishGenerator (id dst next : Nat)
  | advance
  | boundary
  deriving Repr, BEq, Inhabited

structure Frame where
  id : Nat
  body : Nat
  block : Nat
  operation : Nat := 0
  locals : Array Nat
  resume : Resume := .entry
  work : List Work := []
  replies : List FFI.Data := []
  deriving Repr, BEq, Inhabited

def Frame.point (f : Frame) : Point := ⟨f.body, f.block, f.operation⟩

end SomeLang.Runtime
