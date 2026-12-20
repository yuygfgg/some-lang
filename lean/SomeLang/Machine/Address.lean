import SomeLang.Machine.Loans
import SomeLang.Machine.Projection

/-!
Borrowed views name inline storage in this activation or immutable inputs
from a suspended caller. A reborrow fixes all indices when the borrow starts.
A copied local descriptor stays live independently of the original holder.
-/

namespace SomeLang.Machine

abbrev Slots := List Slot

def slot (xs : Slots) (i : Nat) : Except Fault Slot :=
  match xs[i]? with
  | some x => .ok x
  | none => .error .unknownLocal

def declaration (body : Body) (i : Nat) : Except Fault Local :=
  match body.locals[i]? with
  | some decl => .ok decl
  | none => .error .unknownLocal

def read (xs : Slots) (i : Nat) : Except Fault Value := do
  match ← slot xs i with
  | .live (some v) => return v
  | .live none => throw .moved
  | .dead => throw .stale

def readDirect (b : Body) (xs : Slots) (i : Nat) (layouts : List Layout := []) :
    Except Fault Value := do
  if b.hasExclusive layouts then
    if let some fault := conflict b xs (.cell ⟨i, []⟩) .shared (layouts := layouts) then throw fault
  read xs i

def indexAt (layouts : List Layout) (b : Body) (xs : Slots) (i : Nat) : Except Fault Int := do
  let .int _ n ← readDirect b xs i layouts | throw .typeMismatch
  return n

def elements : Value → Except Fault Fields
  | .aggregate _ _ fields | .frozenSlice _ fields | .buffer _ fields
  | .array _ _ fields | .boxed _ fields => .ok fields
  | _ => .error .invalidProjection

/-- Read the current value at an already resolved address. -/
def fieldAt (v : Value) : List Nat → Except Fault Value
  | [] => .ok v
  | i :: path => do
    let fields ← elements v
    let some field := fields.get? i | throw .invalidLayout
    let some child := field | throw .moved
    fieldAt child path

def readAt (xs : Slots) (addr : Address) : Except Fault Value := do
  fieldAt (← read xs addr.base) addr.path

/-- A snapshot contains only values visible through a shared parameter.
The callee can neither write to the suspended frame nor observe identity. -/
inductive Origin where
  | frame (address : Address) (via : Option Loan)
  | snapshot (value : Value) (path : List Nat)
  deriving Repr

def Origin.read (xs : Slots) : Origin → Except Fault Value
  | .frame address _ => readAt xs address
  | .snapshot value path => fieldAt value path

def Origin.child (i : Nat) : Origin → Origin
  | .frame addr via => .frame { addr with path := addr.path ++ [i] } via
  | .snapshot value path => .snapshot value (path ++ [i])

def snapshotSlice (element : Ty) (value : Value) (start length : Nat) (mode := RefMode.shared) :
    Except Fault Value := do
  let fields ← elements value
  let some selected := fields.extract start length | throw (.abort .boundsFailure)
  return if mode == .exclusive then .uniqueSlice element selected else .frozenSlice element selected

/-- Freeze the selected cells while the caller is suspended. Entry checks
the full layout of the resulting value, including every selected element. -/
def freeze (xs : Slots) : Value → Except Fault Value
  | .borrowed ty ⟨.cell addr, mode, _⟩ | .borrowed ty ⟨.array addr, mode, _⟩ => do
    let v ← readAt xs addr
    unless v.ty == ty do throw .typeMismatch
    return if mode == .exclusive then .unique v else .frozen v
  | .borrowed element ⟨.slice addr start length, mode, _⟩ => do
    snapshotSlice element (← readAt xs addr) start length mode
  | v => .ok v

/-- The start and length are relative to the array at the origin. -/
inductive View where
  | cell (ty : Ty) (origin : Origin)
  | slice (element : Ty) (origin : Origin) (start length : Nat)
  deriving Repr

namespace View

def fromValue : Value → Except Fault View
  | .borrowed ty loan =>
    match loan.region with
    | .cell addr | .array addr => .ok (.cell ty (.frame addr (some loan)))
    | .slice addr start length => .ok (.slice ty (.frame addr (some loan)) start length)
  | .frozen v => .ok (.cell v.ty (.snapshot v []))
  | v@(.frozenSlice elem fields) => .ok (.slice elem (.snapshot v []) 0 fields.length)
  | _ => .error .typeMismatch

def sequence (layouts : List Layout) (xs : Slots) : View → Except Fault (Ty × Origin × Nat × Nat)
  | .slice elem addr start length => .ok (elem, addr, start, length)
  | .cell (.array elem) addr => do
    let .array _ _ fields ← addr.read xs | throw .typeMismatch
    return (elem, addr, 0, fields.length)
  | .cell (.aggregate id) addr => do
    let some (.inlineArray elem length) := layouts[id]? | throw .typeMismatch
    return (elem, addr, 0, length)
  | _ => .error .typeMismatch

def bound (layouts : List Layout) (b : Body) (xs : Slots) (defaultValue : Nat) :
    Option Nat → Except Fault Int
  | some i => indexAt layouts b xs i
  | none => .ok defaultValue

private def checkVariant (xs : Slots) (origin : Origin) : Projection → Except Fault Unit
  | .variantPayload expected _ => do
    let .aggregate _ tag _ ← origin.read xs | throw .invalidProjection
    unless tag == some expected do throw .invalidProjection
  | _ => .ok ()

def advance (layouts : List Layout) (b : Body) (xs : Slots) : View → Projection → Except Fault View
  | .cell (.boxed target) addr, .dereference => do
    let .boxed .. ← addr.read xs | throw .typeMismatch
    return .cell target (addr.child 0)
  | .cell _ addr, .dereference => do fromValue (← addr.read xs)
  | view, .subslice start stop => do
    let (elem, addr, offset, length) ← sequence layouts xs view
    let first ← bound layouts b xs 0 start
    let last ← bound layouts b xs length stop
    if 0 ≤ first ∧ first ≤ last ∧ last ≤ length then
      return .slice elem addr (offset + first.toNat) (last - first).toNat
    else throw (.abort .boundsFailure)
  | .slice elem addr offset length, proj => do
    let (i, _) ← (Layout.inlineArray elem length).locate proj (indexAt layouts b xs)
    return .cell elem (addr.child (offset + i))
  | .cell (.array elem) addr, proj => do
    let .array _ _ fields ← addr.read xs | throw .typeMismatch
    let (i, _) ← (Layout.inlineArray elem fields.length).locate proj (indexAt layouts b xs)
    return .cell elem (addr.child i)
  | .cell (.aggregate id) addr, proj => do
    let some layout := layouts[id]? | throw .invalidLayout
    checkVariant xs addr proj
    let (i, ty) ← layout.locate proj (indexAt layouts b xs)
    return .cell ty (addr.child i)
  | _, _ => .error .invalidProjection

def resolve (layouts : List Layout) (b : Body) (xs : Slots) (place : Place) :
    Except Fault View := do
  let decl ← declaration b place.base
  let _ ← slot xs place.base
  place.projections.foldlM (advance layouts b xs) (.cell decl.ty (.frame ⟨place.base, []⟩ none))

private def localRegion (layouts : List Layout) : View → Option (Region × Option Loan)
  | .cell ty (.frame addr via) => some (Region.ofTy layouts addr ty, via)
  | .slice _ (.frame addr via) start length => some (.slice addr start length, via)
  | _ => none

/-- Access through a reference uses the complete authority chain. Ownership
transfer and cleanup report a separate fault for a direct owner conflict. -/
def authorize (layouts : List Layout) (b : Body) (xs : Slots) (view : View)
    (mode : RefMode) (borrowing := false) (directFault : Option Fault := none)
    (excluding : List Nat := []) : Except Fault Unit := do
  let some (region, via) := view.localRegion layouts
    | if mode == .shared then return () else throw .sharedConflict
  if let some fault := conflict b xs region mode via excluding borrowing layouts then
    throw (if via.isNone then directFault.getD fault else fault)

mutual
  -- A cell borrow requires every inline component. The contents of a
  -- separate allocation can have holes that later projections will check.
  private def inlineReady : Value → Bool
    | .aggregate _ _ fields => inlineFieldsReady fields
    | _ => true

  private def inlineFieldsReady : Fields → Bool
    | .nil => true
    | .vacant _ => false
    | .present v rest => inlineReady v && inlineFieldsReady rest
end

def borrow (layouts : List Layout) (xs : Slots) (mode : RefMode) : View → Except Fault Value
  | .cell ty origin => do
    let .ok value := origin.read xs | throw .uninitialized
    unless value.ty == ty && inlineReady value && value.matchesLayout layouts true do
      throw .uninitialized
    match origin with
    | .frame addr via =>
      return .borrowed ty ⟨Region.ofTy layouts addr ty, mode, (via.map Loan.chain).getD []⟩
    | .snapshot .. => return .frozen value
  | .slice element origin start length => do
    let value ← origin.read xs
    match origin with
    | .frame addr via =>
      return .borrowed element ⟨.slice addr start length, mode, (via.map Loan.chain).getD []⟩
    | .snapshot .. => snapshotSlice element value start length

end View

/-- Reading through a reference preserves the owning storage. -/
def readView (layouts : List Layout) (b : Body) (xs : Slots) (place : Place) :
    Except Fault Value := do
  let view@(.cell _ origin) ← View.resolve layouts b xs place | throw .invalidProjection
  if b.hasExclusive layouts then view.authorize layouts b xs .shared
  origin.read xs

/-- Only owning or exclusive places can be modified. Cleanup checks the complete region
after excluding the references that it releases in the same instruction. -/
def checkWrite (layouts : List Layout) (b : Body) (xs : Slots) (p : Place)
    (fault : Option Fault := none) (excluding : List Nat := []) (holders : Slots := xs) :
    Except Fault Unit := do
  if b.hasRefs layouts || p.isView then
    let view ← View.resolve layouts b xs p
    view.authorize layouts b holders .exclusive false fault excluding

end SomeLang.Machine
