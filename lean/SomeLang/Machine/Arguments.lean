import SomeLang.Machine.Storage

/-!
Pass exclusive arguments by transferring each authorized cell into a
private slot. The caller is suspended until the callee restores every cell.
The caller records the exact targets independently of the argument holders.
-/

namespace SomeLang.Machine

def writeTarget : Value → Option Loan
  | .borrowed _ loan => if loan.mode == .exclusive then some loan else none
  | _ => none

/-- Check authority before any argument holder goes out of scope. -/
def checkArgument (layouts : List Layout) (b : Body) (xs : Slots) : Value → Except Fault Unit
  | .borrowed _ loan =>
    match conflict b xs loan.region loan.mode (some loan) (layouts := layouts) with
    | some fault => .error fault
    | none => .ok ()
  | .aggregate id .. =>
    if (Ty.aggregate id).mayHoldLoan layouts then .error .badArguments else .ok ()
  | _ => .ok ()

def passArgument (b : Body) (xs : Slots) (v : Value) (layouts : List Layout := []) : Except Fault Value := do
  checkArgument layouts b xs v
  freeze xs v

mutual
  /-- Array holes and consumed closure captures travel with their owner.
  Ordinary fields, tuple positions and boxed values must be restored. -/
  def initialized (layouts : List Layout) : Value → Bool
    | .aggregate id _ fields =>
      match layouts[id]? with
      | some (.inlineArray ..) | some (.callable ..) => true
      | some (.tuple ..) | some (.record ..) | some (.enumTy ..) | none =>
        initializedFields layouts fields
    | .boxed _ fields => initializedFields layouts fields
    | v => !v.ty.isRef

  def initializedFields (layouts : List Layout) : Fields → Bool
    | .nil => true
    | .vacant _ => false
    | .present v rest => initialized layouts v && initializedFields layouts rest
end

/-- Only a marked parameter can return a vacancy on its error variant.
The backing buffer of a slice always exists, even for an empty view. -/
def allowsVacancy (decl : Local) (result : Value) : Bool :=
  match decl.role with
  | .vacantParameter errTag =>
    match result with
    | .aggregate _ (some tag) _ => !decl.ty.isInternal && tag == errTag
    | _ => false
  | _ => false

def checkUpdate (layouts : List Layout) (permit : Bool) : Slot → Bool
  | .dead => false
  | .live none => permit
  | .live (some v) =>
    !v.ty.mayHoldLoan layouts && (permit || initialized layouts v) && v.matchesLayout layouts true

abbrev restored (layouts : List Layout) : Slot → Bool := checkUpdate layouts false

/-- Check the restoration obligation before releasing any caller. -/
def collect (layouts : List Layout) (b : Body) (xs : Slots) (result : Value) :
    Except Fault Slots := do
  let updates := xs.drop b.locals.length
  let decls := b.backingLocals
  unless updates.length == decls.length && updates.zipIdx.all (fun (s, i) =>
      decls[i]?.any fun d => checkUpdate layouts (allowsVacancy d result) s) do
    throw .unrestored
  return updates

def restoreSlice (layouts : List Layout) (start length : Nat) (value : Value) : Edit Unit :=
  fun ty old => do
    let .buffer elem fields := value | throw .typeMismatch
    unless fields.length == length do throw .unrestored
    let root ← components layouts ty old
    let .inlineArray target _ := root.layout | throw .invalidLayout
    if elem ≠ target then throw .typeMismatch
    let some merged := root.fields.replaceRange start fields | throw (.abort .boundsFailure)
    return ((), .present (root.pack merged))

def restoreEdit (layouts : List Layout) (b : Body) (region : Region) : Slot → Edit Unit
  | .dead => fun _ _ => .error .unrestored
  | .live none => fun _ old =>
    if region.isSlice then .error .unrestored
    else if old == .dead then .error .stale
    else .ok ((), .vacant)
  | .live (some value) =>
    match region with
    | .slice _ start length => restoreSlice layouts start length value
    | .cell addr | .array addr => put layouts b addr.base .replace value

def restoreOne (layouts : List Layout) (b : Body) (xs : Slots) (loan : Loan)
    (update : Slot) : Except Fault Slots := do
  unless loan.mode == .exclusive do throw .badArguments
  if let some fault := conflict b xs loan.region .exclusive (some loan) (layouts := layouts) then throw fault
  let addr := loan.region.address
  let decl ← declaration b addr.base
  let current ← slot xs addr.base
  let (_, updated) ← projectAt layouts (restoreEdit layouts b loan.region update)
    addr.path decl.ty current
  return xs.set addr.base updated

def restoreArgs (layouts : List Layout) (b : Body) (xs : Slots) :
    List Loan → Slots → Except Fault Slots
  | [], [] => .ok xs
  | loan :: loans, update :: updates => do
    let next ← restoreOne layouts b xs loan update
    restoreArgs layouts b next loans updates
  | _, _ => .error .badArguments

end SomeLang.Machine
