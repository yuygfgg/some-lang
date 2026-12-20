import SomeLang.Machine.Arguments
import SomeLang.Machine.ParseI64

/-!
Collection intrinsics consume their reference operand. A growth moves
the backing storage. Removal shifts a suffix. Both operations preserve
the addresses of separately allocated values outside the affected range.
-/

namespace SomeLang.Machine

structure ArrayAccess where
  loan : Loan
  element : Ty
  capacity : Nat
  fields : Fields

def openArray (xs : Slots) (ref : Value) : Except Fault ArrayAccess := do
  let .borrowed (.array elem) loan := ref | throw .typeMismatch
  unless loan.mode == .exclusive do throw .sharedConflict
  let .array addr := loan.region | throw .typeMismatch
  let .array actual capacity fields ← readAt xs addr | throw .typeMismatch
  if actual ≠ elem then throw .typeMismatch
  return ⟨loan, elem, capacity, fields⟩

/-- An empty view of this array pins its backing descriptor. Empty views
of inner arrays matter only if the affected suffix owns their storage. -/
def pinsResize (array : Address) (start length : Nat) (loan : Loan) : Bool :=
  match loan.region with
  | .slice owner _ 0 =>
    array.path.isPrefixOf owner.path && sliceOverlaps array start length owner
  | _ => false

def checkResize (layouts : List Layout) (b : Body) (xs : Slots) (access : ArrayAccess) (start : Nat) :
    Except Fault Unit := do
  let addr := access.loan.region.address
  let length := access.fields.length - start
  let affected := Region.slice addr start length
  if blockedBy b xs affected .exclusive (some access.loan) (layouts := layouts) then
    throw .moveBlockedByLoan
  if (referenceSlots b layouts).any (fun i => xs[i]?.any fun s =>
      (heldLoans s).any (pinsResize addr start length)) then
    throw .moveBlockedByLoan

/-- Growth relocates the inline cells of all elements. An allocation
owned by one of these cells stays at the same logical path. -/
def growthPlan (access : ArrayAccess) : Relocations :=
  let addr := access.loan.region.address
  memberPlan addr (fun i => some (memberAddress addr i)) 0 access.fields

/-- The removed member moves to the result. Later members move one place
left. Each lookup uses the original array, never a partially shifted one. -/
def removalPlan (access : ArrayAccess) (index dst : Nat) : Relocations :=
  let addr := access.loan.region.address
  memberPlan addr (fun i =>
    if i < index then none
    else if i == index then some ⟨dst, []⟩
    else some (memberAddress addr (i - 1))) 0 access.fields

/-- Double a full buffer. The first push allocates one cell. -/
def nextCapacity (capacity : Nat) : Nat := max 1 (2 * capacity)

def grow (layouts : List Layout) (b : Body) (xs : Slots) (access : ArrayAccess) : Except Fault Nat := do
  if access.fields.length < access.capacity then return access.capacity
  checkResize layouts b (pinnedHolders xs (growthPlan access)) access 0
  let capacity := nextCapacity access.capacity
  unless capacity < 2^64 do throw .capacity
  return capacity

/-- Clear first checks the inline cells for relocation. It then destroys
the payloads that growth or removal would have kept alive. -/
def checkClear (layouts : List Layout) (b : Body) (xs : Slots) (access : ArrayAccess) :
    Except Fault Unit := do
  let payloads := growthPlan access
  checkResize layouts b (pinnedHolders xs payloads) access 0
  if !payloads.isEmpty && (referenceSlots b layouts).any (fun i => xs[i]?.any fun s =>
      (heldLoans s).any fun loan => payloads.any (·.follows loan)) then
    throw .externalSurvivor

def resize (layouts : List Layout) (b : Body) (xs : Slots) (access : ArrayAccess)
    (capacity : Nat) (fields : Fields) : Except Fault Slots := do
  let addr := access.loan.region.address
  let decl ← declaration b addr.base
  let current ← slot xs addr.base
  let value := Value.array access.element capacity fields
  let (_, updated) ← projectAt layouts (put layouts b addr.base .replace value)
    addr.path decl.ty current
  return xs.set addr.base updated

/-- A split consumes the parent descriptor. Each half gets a separate
loan, including a zero-length half at either boundary. -/
structure Split where
  layout : Nat
  element : Ty
  left : Loan
  right : Loan

def Split.pair (split : Split) : Value :=
  .aggregate split.layout none (.ofList [
    .borrowed split.element split.left, .borrowed split.element split.right])

def splitSlice (layouts : List Layout) (xs : Slots) (dst : Ty) (whole boundary : Value) :
    Except Fault Split := do
  let .int _ i := boundary | throw .typeMismatch
  let .borrowed elem parent := whole | throw .typeMismatch
  unless parent.mode == .exclusive do throw .sharedConflict
  let .slice addr start length := parent.region | throw .typeMismatch
  if i < 0 ∨ length < i then throw (.abort .boundsFailure)
  let .aggregate id := dst | throw .typeMismatch
  unless layouts[id]?.bind Layout.slicePair? == some elem do throw .invalidLayout
  let fields ← elements (← readAt xs addr)
  let some selected := fields.extract start length | throw (.abort .boundsFailure)
  unless selected.matchesLayout (List.replicate length elem) layouts false do
    throw .uninitialized
  let atIndex := i.toNat
  let left := Loan.mk (.slice addr start atIndex) .exclusive parent.chain
  let right := Loan.mk (.slice addr (start + atIndex) (length - atIndex)) .exclusive parent.chain
  return ⟨id, elem, left, right⟩

def intrinsic (layouts : List Layout) (b : Body) (xs : Slots) (op : Intrinsic) (dst : Nat) :
    Except Fault Slots := do
  match op with
  | .array =>
    let .array elem := (← declaration b dst).ty | throw .typeMismatch
    write layouts b xs dst (.array elem 0 .nil)
  | .boxed arg =>
    let moves := operandPlan xs arg [] ⟨dst, [0]⟩
    let (value, rest) ← take b xs arg (pinnedHolders xs moves) layouts
    return relocate (← write layouts b rest dst (.boxed value.ty (.present value .nil))) moves
  | .unbox arg =>
    let moves := operandPlan xs arg [0] ⟨dst, []⟩
    let (value, rest) ← take b xs arg (pinnedHolders xs moves) layouts
    let .boxed _ (.present payload .nil) := value | throw .moved
    return relocate (← write layouts b rest dst payload) moves
  | .push array item =>
    let (ref, rest) ← take b xs array (layouts := layouts)
    let access ← openArray rest ref
    let capacity ← grow layouts b rest access
    let moves := operandPlan rest item [] (memberAddress access.loan.region.address access.fields.length)
    let (value, rest) ← take b rest item (pinnedHolders xs moves) layouts
    let final ← resize layouts b rest access capacity (access.fields.append value)
    return relocate (← write layouts b final dst .unit .forwardUnit) moves
  | .remove array index =>
    let (ref, rest) ← take b xs array (layouts := layouts)
    let access ← openArray rest ref
    let .int _ i ← operand b rest index layouts | throw .typeMismatch
    if i < 0 then throw (.abort .boundsFailure)
    let some field := access.fields.get? i.toNat | throw (.abort .boundsFailure)
    let moves := removalPlan access i.toNat dst
    checkResize layouts b (pinnedHolders rest moves) access i.toNat
    let some value := field | throw .moved
    let final ← resize layouts b rest access access.capacity (access.fields.removeAt i.toNat)
    return relocate (← write layouts b final dst value) moves
  | .clear array =>
    let (ref, rest) ← take b xs array (layouts := layouts)
    let access ← openArray rest ref
    checkClear layouts b rest access
    let final ← resize layouts b rest access access.capacity .nil
    write layouts b final dst .unit .forwardUnit
  | .splitAt whole boundary =>
    let index ← operand b xs boundary layouts
    let (ref, rest) ← take b xs whole (layouts := layouts)
    let decl ← declaration b dst
    let split ← splitSlice layouts rest decl.ty ref index
    write layouts b rest dst split.pair
  | .parseI64 arg okTag errTag invalidTag =>
    let (ref, rest) ← take b xs arg (layouts := layouts)
    let .frozenSlice (.int .u8) fields ← passArgument b xs ref layouts | throw .typeMismatch
    let decl ← declaration b dst
    let some shape := ParseI64.resolve layouts decl.ty okTag errTag invalidTag
      | throw .invalidLayout
    let bytes ← ParseI64.decode fields
    write layouts b rest dst (shape.encode (ParseI64.parse bytes))

end SomeLang.Machine
