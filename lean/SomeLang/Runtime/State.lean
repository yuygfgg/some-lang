import SomeLang.Runtime.Extra
import SomeLang.Runtime.Index
import SomeLang.Aggregate
import Std.Data.TreeSet.Basic

/-! Global storage for ordinary calls, suspended generators and tasks. -/

namespace SomeLang.Runtime

structure State where
  program : Program
  stack : List Frame := []
  cells : NatIndex Cell := ∅
  allocations : NatIndex (Std.TreeSet Nat) := ∅
  byteConstants : List (Array UInt8 × Sequence) := []
  loans : List Grant := []
  nextCell : Nat := 0
  nextAllocation : Nat := 0
  nextActivation : Nat := 0
  nextHolder : Nat := 0
  nextLoan : Nat := 0
  extra : Extra := {}
  result : Option Datum := none
  inputs : List Nat := []
  world : FFI.World := {}
  deriving Repr, Inhabited

inductive Outcome where
  | returned (value : Datum) (state : State)
  | failed (point : Point) (error : Fault)
  deriving Repr, Inhabited

inductive Status where
  | running (state : State)
  | stopped (outcome : Outcome)
  deriving Repr, Inhabited

def State.point (s : State) : Point :=
  (s.stack.head?.map Frame.point).getD ⟨s.program.entry, 0, 0⟩

-- Only a cell with a registered source hook can be a destructor receiver.
-- Ordinary recursive calls move arguments without walking the caller stack.
def State.isDropReceiver (s : State) (id : Nat) : Bool :=
  !s.program.destructors.isEmpty &&
    (s.cells.get? id).any (fun c => (s.program.destructors.lookup c.ty).isSome) &&
    s.stack.any (fun f => f.resume == .cleanup id)

def State.block? (s : State) : Option Block := do
  let f ← s.stack.head?
  guard f.work.isEmpty
  let b ← s.program.bodies[f.body]?
  b.blocks[f.block]?

def State.currentOp? (s : State) : Option Op := do
  let b ← s.block?
  b.ops[s.point.operation]?

def State.currentTerm? (s : State) : Option Term := do
  let b ← s.block?
  guard (s.point.operation == b.ops.length)
  return b.term

abbrev Eval := StateT State (Except Fault)

def raise (f : Fault) : Eval α := throw f

def liftFault (r : Except Fault α) : Eval α :=
  match r with
  | .ok x => pure x
  | .error f => throw f

def top : Eval Frame := do
  let some frame := (← get).stack.head? | throw .invalidPoint
  return frame

def updateTop (f : Frame → Frame) : Eval Unit := do
  let current ← top
  modify fun s => { s with stack := f current :: s.stack.tail }

def pushFrame (f : Frame) : Eval Unit :=
  modify fun s => { s with stack := f :: s.stack }

def popFrame : Eval Frame := do
  let f ← top
  modify fun s => { s with stack := s.stack.tail }
  return f

-- A terminator can commit the jump before its cleanup suspends. On
-- resumption, stop at the new block so its first instruction is observable.
def jump (block : Nat) : Eval Unit :=
  updateTop fun f =>
    let work := if f.work.isEmpty then [] else f.work ++ [.boundary]
    { f with block, operation := 0, work }

def advance : Eval Unit :=
  updateTop fun f => { f with operation := f.operation + 1 }

def freshActivation : Eval Nat := do
  let id := (← get).nextActivation
  modify fun s => { s with nextActivation := id + 1 }
  return id

def bodyAt (id : Nat) : Eval Body := do
  let some body := (← get).program.bodies[id]? | throw .unknownBody
  return body

def localCell (slot : Nat) : Eval Nat := do
  let some id := (← top).locals[slot]? | throw .unknownLocal
  return id

def localTy (slot : Nat) : Eval Ty := do
  let some decl := (← bodyAt (← top).body).locals[slot]? | throw .unknownLocal
  return decl.ty

def newAllocation : Eval Nat := do
  let id := (← get).nextAllocation
  modify fun s => { s with
    nextAllocation := id + 1
    allocations := s.allocations.insert id ∅ }
  return id

def newCell (allocation : Nat) (ty : Ty) (live := true) : Eval Nat := do
  let some members := (← get).allocations.get? allocation | throw .invalidIdentity
  let id := (← get).nextCell
  modify fun s => { s with
    cells := s.cells.insert id { allocation, ty, live }
    allocations := s.allocations.insert allocation (members.insert id)
    nextCell := id + 1 }
  return id

def newRoot (ty : Ty) (live := true) : Eval Nat := do
  newCell (← newAllocation) ty live

def cell (id : Nat) : Eval Cell := do
  let some c := (← get).cells.get? id | throw .invalidIdentity
  return c

def updateCell (id : Nat) (f : Cell → Cell) : Eval Unit := do
  let c ← cell id
  modify fun s => { s with cells := s.cells.insert id (f c) }

def releaseCell (id : Nat) : Eval Unit := do
  let c ← cell id
  let some members := (← get).allocations.get? c.allocation | throw .invalidIdentity
  if c.value.isSome then throw .occupied
  modify fun s => { s with
    cells := s.cells.erase id
    allocations := s.allocations.insert c.allocation (members.erase id) }

/-- A released allocation may contain empty slots but no owned values. -/
def releaseAllocation (id : Nat) : Eval Unit := do
  let some members := (← get).allocations.get? id | throw .invalidIdentity
  for k in members do
    if (← cell k).value.isSome then throw .occupied
  modify fun s => { s with
    cells := members.foldl (fun cells k => cells.erase k) s.cells
    allocations := s.allocations.erase id }

def read (id : Nat) : Eval Datum := do
  let c ← cell id
  unless c.live do throw .staleReference
  let some v := c.value | throw .uninitialized
  return v

def take (id : Nat) : Eval Datum := do
  let v ← read id
  updateCell id fun c => { c with value := none }
  return v

def put (id : Nat) (v : Datum) : Eval Unit := do
  let c ← cell id
  unless c.live do throw .staleReference
  if c.value.isSome then throw .occupied
  -- A type-only layout identifies a handle target. No operation can
  -- create a value of this type, including a direct move or a host input.
  if (← get).program.resource? c.ty == some .typeOnly then throw .invalidLayout
  let v := match v with
    | .scalar x => Datum.scalar (Numeric.adapt c.ty x)
    | _ => v
  updateCell id fun slot => { slot with value := some v }

/-- Persistent frames share one allocation. Ordinary locals have separate lifetimes. -/
def freshLocals (body : Nat) (allocation : Option Nat := none) : Eval (Array Nat) := do
  let decl ← bodyAt body
  let mut locals := #[]
  for d in decl.locals do
    let id ← match allocation with
      | none => newRoot d.ty d.role.isParameter
      | some a => newCell a d.ty d.role.isParameter
    locals := locals.push id
  return locals

def freshFrame (body : Nat) (resume : Resume) (allocation : Option Nat := none) : Eval Frame := do
  let locals ← freshLocals body allocation
  return { id := ← freshActivation, body, block := (← bodyAt body).entry, locals, resume }

end SomeLang.Runtime
