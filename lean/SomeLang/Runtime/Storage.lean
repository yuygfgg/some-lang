import SomeLang.Runtime.Loans

/-! Install values, relocate inline fields and preserve heap identities. -/

namespace SomeLang.Runtime

def layoutAt (ty : Ty) : Eval Layout := do
  let .aggregate id := ty | throw .invalidLayout
  let some layout := (← get).program.layouts[id]? | throw .invalidLayout
  return layout

def members (ty : Ty) (tag : Option Nat) (count : Nat) : Eval (List Ty) := do
  let some types := (← layoutAt ty).checkedMembers tag count | throw .invalidLayout
  unless types.length == count do throw .invalidLayout
  return types

def install (dst : Location) (value : Datum) : Eval Unit := do
  dst.requireWritable
  if dst.sequence.isSome then throw .invalidProjection
  checkAccess dst.cell true dst.authority
  put dst.cell value
  extend dst.cell dst.authority

def installUnit (dst : Nat) : Eval Unit := do
  let id ← localCell dst
  checkAccess id true
  if (← cell id).value != some (.scalar .unit) then put id (.scalar .unit)

/-- Supply already relocated fields. A component and its inline descendants
belong to the enclosing aggregate's allocation. -/
def buildValue (allocation : Nat) (ty : Ty) (tag : Option Nat)
    (fields : List Datum) : Eval Datum := do
  let types ← members ty tag fields.length
  let mut ids := []
  for t in types, v in fields do
    let id ← newCell allocation t
    put id v
    ids := id :: ids
  return .aggregate tag ids.reverse

def build (dst : Nat) (tag : Option Nat) (fields : List Datum) : Eval Unit := do
  let c ← cell dst
  install { cell := dst } (← buildValue c.allocation c.ty tag fields)

def newBacking (element : Ty) : Eval (Nat × Nat) := do
  let allocation ← newAllocation
  -- The descriptor identifies an empty slice even after the owner moves.
  let descriptor ← newCell allocation (.buffer element)
  return (allocation, descriptor)

def slice (s : Sequence) (authority : List Nat := []) : Location :=
  { cell := s.target, sequence := some s, authority }

def whole (allocation source descriptor : Nat) (elements : Array Nat) (ty : Ty) : Sequence :=
  { allocation, source, elements, start := 0, length := elements.size, element := ty, descriptor }

mutual
  /-- Allocate a host value or a literal. References in host inputs always
  refer to fresh, independent backing cells. -/
  def materialize (allocation : Nat) : Value → Eval Datum
    | .int t n => pure (.scalar (.int t n))
    | .float t bits => pure (.scalar (.float t bits))
    | .unit => pure (.scalar .unit)
    | .bool b => pure (.scalar (.bool b))
    | .aggregate id tag fields => do
      -- A resource's placeholder layout cannot supply a live identity.
      -- Only the corresponding runtime operation can create the handle.
      if ((← get).program.resources.lookup id).isSome then throw .badArguments
      return .aggregate tag (← materializeFields allocation fields)
    | .array elem cap fields => do
      let (a, descriptor) ← newBacking elem
      let children ← materializeFields a fields
      return .array a descriptor cap children.toArray
    | .boxed _ fields => do
      let a ← newAllocation
      let [payload] ← materializeFields a fields | throw .invalidLayout
      return .boxed payload
    | .frozen v => do
      let id ← newRoot v.ty
      put id (← materialize (← cell id).allocation v)
      return .ref (← borrow { cell := id } .shared)
    | .unique v => do
      let id ← newRoot v.ty
      put id (← materialize (← cell id).allocation v)
      return .ref (← borrow { cell := id } .exclusive)
    | .frozenSlice ty fields => do
      let id ← newRoot (.buffer ty)
      let a := (← cell id).allocation
      let children ← materializeFields a fields
      put id (.aggregate none children)
      return .ref (← borrow (slice (whole a id id children.toArray ty)) .shared)
    | .uniqueSlice ty fields => do
      let id ← newRoot (.buffer ty)
      let a := (← cell id).allocation
      let children ← materializeFields a fields
      put id (.aggregate none children)
      return .ref (← borrow (slice (whole a id id children.toArray ty)) .exclusive)
    | .buffer .. => throw .badArguments

  def materializeFields (allocation : Nat) : Fields → Eval (List Nat)
    | .nil => pure []
    | .vacant _ => throw .badArguments
    | .present v rest => do
      let id ← newCell allocation v.ty
      put id (← materialize allocation v)
      return id :: (← materializeFields allocation rest)
end

-- ConstantPool interns byte strings by their exact bytes. Keep the
-- backing for the lifetime of the program, even when no view is live.
private def decodeBytes : Fields → Array UInt8 → Except Fault (Array UInt8)
  | .nil, bytes => .ok bytes
  | .present (.int .u8 n) tail, bytes =>
    if 0 ≤ n ∧ n < 256 then decodeBytes tail (bytes.push n.toNat.toUInt8)
    else .error .badArguments
  | _, _ => .error .badArguments

private def byteConstant (bytes : Array UInt8) : Eval Sequence := do
  if let some seq := (← get).byteConstants.lookup bytes then return seq
  let ty := Ty.int .u8
  let id ← newRoot (.buffer ty)
  let allocation := (← cell id).allocation
  let mut elements := #[]
  for b in bytes do
    let k ← newCell allocation ty
    put k (.scalar (.int .u8 b.toNat))
    elements := elements.push k
  put id (.aggregate none elements.toList)
  let seq := whole allocation id id elements ty
  modify fun s => { s with byteConstants := (bytes, seq) :: s.byteConstants }
  return seq

def literal (v : Value) : Eval Datum := do
  if let .frozenSlice (.int .u8) fields := v then
    let bytes ← liftFault (decodeBytes fields #[])
    let seq ← byteConstant bytes
    -- Constants have no owner loan. Copies share only the immutable bytes.
    return .ref {
      cell := seq.source, allocation := seq.allocation, sequence := some seq
      authority := [], mode := .shared, holder := ← freshHolder }
  unless v.literalShape && decide v.valid do throw .badArguments
  materialize 0 v

def operand : Operand → Eval Datum
  | .constant v => literal v
  | .local slot => do
    let id ← localCell slot
    checkAccess id false
    read id

def scalar (v : Operand) : Eval Value := do
  let .scalar x ← operand v | throw .typeMismatch
  return x

def condition (v : Operand) : Eval Bool := do
  let .bool b ← scalar v | throw .typeMismatch
  return b

def State.condition (s : State) (v : Operand) : Except Fault Bool :=
  (Runtime.condition v s).map Prod.fst

def indexValue (arg : Operand) : Eval Nat := do
  let .int _ x ← scalar arg | throw .typeMismatch
  if x < 0 then throw (.abort .boundsFailure)
  return x.toNat

/-- Move or copy the inline part of a value. The recursion depth cannot
exceed the number of cells in the source store. -/
def transport (copy : Bool) (allocation : Nat) : Nat → Datum → Eval Datum
  | 0, _ => throw .permissionInvariant
  | n + 1, .aggregate tag fields => do
    let mut ids := []
    for old in fields do
      let c ← cell old
      let id ← newCell allocation c.ty
      if c.value.isSome then
        let v ← if copy then read old else take old
        put id (← transport copy allocation n v)
      else if copy then throw .uninitialized
      unless copy do releaseCell old
      ids := id :: ids
    return .aggregate tag ids.reverse
  | _ + 1, .ref r => do
    validateReference r
    return .ref (← if copy then copyReference r else pure r)
  | _ + 1, .scalar v => pure (.scalar v)
  | _ + 1, .pointer id => pure (.pointer id)
  | _ + 1, v => if copy then throw .exclusiveConflict else pure v

def relocateValue (v : Datum) (allocation : Nat) : Eval Datum := do
  transport false allocation ((← get).cells.size + 1) v

def takeForMove (src : Location) (allocation : Nat) : Eval Datum := do
  src.requireWritable
  if src.sequence.isSome then throw .invalidProjection
  if (← get).isDropReceiver src.cell then throw .moveBlockedByLoan
  unless src.authority.isEmpty do checkAccess src.cell true src.authority
  checkRelocation [src.cell] src.authority
  unless src.authority.isEmpty do
    shrink src.authority ((← footprint .access [src.cell]).erase src.cell)
      ((← footprint .inlineCells [src.cell]).erase src.cell)
  relocateValue (← take src.cell) allocation

def takeOperand (arg : Operand) (allocation : Nat) : Eval Datum := do
  match arg with
  | .constant v => literal v
  | .local slot =>
    let id ← localCell slot
    let c ← cell id
    if c.live && c.ty == .unit && c.value.isNone then return .scalar .unit
    takeForMove { cell := id } allocation

def moveValue (src dst : Location) : Eval Unit := do
  src.requireWritable
  if src.cell == dst.cell then return
  install dst (← takeForMove src (← cell dst.cell).allocation)

def relocate (src dst : Nat) : Eval Unit :=
  moveValue { cell := src } { cell := dst }

def copyValue (src dst : Location) : Eval Unit := do
  if src.sequence.isSome then throw .invalidProjection
  checkAccess src.cell false src.authority
  let value ← read src.cell
  let copied ← transport true (← cell dst.cell).allocation ((← get).cells.size + 1) value
  install dst copied

end SomeLang.Runtime
