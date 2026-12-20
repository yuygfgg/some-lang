import SomeLang.Machine.Relocation

/-!
A place denotes storage. Each edit reaches one slot and rebuilds only its
ancestors. An operand names a whole local or a constant. Stores, constructors
and calls take incoming operands, including integers and Booleans.
-/

namespace SomeLang.Machine

-- Two distinct index locals can identify the same storage cell.
def sameProjection (layouts : List Layout) (b : Body) (xs : Slots) : Projection → Projection → Bool
  | .index i, .index j | .indexCursor i, .index j
  | .index i, .indexCursor j | .indexCursor i, .indexCursor j =>
    (indexAt layouts b xs i).toOption == (indexAt layouts b xs j).toOption
  | l, r => l == r

def samePlace (layouts : List Layout) (b : Body) (xs : Slots) (src dst : Place) : Bool :=
  src.base == dst.base && List.isEqv src.projections dst.projections (sameProjection layouts b xs)

def constant (v : Value) : Except Fault Value :=
  if v.literalShape ∧ v.valid then .ok v else .error .typeMismatch

def operand (b : Body) (xs : Slots) (arg : Operand) (layouts : List Layout := []) :
    Except Fault Value :=
  match arg with
  | .local i => readDirect b xs i layouts
  | .constant v => constant v

/-- A vacant, live void operand transfers unit without a stored payload. -/
def take (body : Body) (xs : Slots) (arg : Operand) (holders : Slots := xs)
    (layouts : List Layout := []) :
    Except Fault (Value × Slots) :=
  match arg with
  | .constant v => do return (← constant v, xs)
  | .local i => do
    if body.hasRefs layouts && blockedBy body holders (.cell ⟨i, []⟩) .exclusive (layouts := layouts) then
      throw .moveBlockedByLoan
    match ← slot xs i with
    | .live (some v) => return (v, xs.set i .vacant)
    | .live none =>
      if (← declaration body i).ty = .unit then return (.unit, xs)
      throw .moved
    | .dead => throw .stale

/-- Moving a reference into an argument does not end its loan. Check all
arguments against the holders at the start of the instruction. -/
def takeArgs (body : Body) (xs : Slots) (args : List Operand) (holders : Slots := xs)
    (layouts : List Layout := []) :
    Except Fault (List Value × Slots) :=
  match args with
  | [] => .ok ([], xs)
  | arg :: args => do
    let (v, rest) ← take body xs arg holders layouts
    let (vs, rest) ← takeArgs body rest args holders layouts
    return (v :: vs, rest)

/-- Resolve indices against the frame at instruction entry. Operand transfers
can vacate an index local before the destination receives its value. -/
def visit {α : Type} (layouts : List Layout) (b : Body) (xs : Slots) (p : Place)
    (edit : Edit α) (indices : Slots := xs) : Except Fault (α × Slots) := do
  if p.isView then
    let .cell _ (.frame addr _) ← View.resolve layouts b indices p | throw .sharedConflict
    let decl ← declaration b addr.base
    let current ← slot xs addr.base
    let (a, updated) ← projectAt layouts edit addr.path decl.ty current
    return (a, xs.set addr.base updated)
  else
    let decl ← declaration b p.base
    let current ← slot xs p.base
    let (a, updated) ← project layouts (indexAt layouts b indices) edit p.projections decl.ty current
    return (a, xs.set p.base updated)

-- A temporary can hold the previous result of a call inside a loop.
-- A store replaces a binding. A void return can forward an existing unit.
inductive WriteMode where
  | install
  | replace
  | forwardUnit

def writable (b : Body) (p : Place) (mode : WriteMode) : Slot → Except Fault Unit
  | .dead => .error .stale
  | .live old =>
    if p.projections.isEmpty && b.locals[p.base]?.any (·.role == .temporary) then .ok () else
    match mode, old with
    | .replace, _ | _, none | .forwardUnit, some .unit => .ok ()
    | _, _ => .error .occupied

def put (layouts : List Layout) (b : Body) (p : Place) (mode : WriteMode) (v : Value) :
    Edit Unit := fun ty old => do
  writable b p mode old
  let value := Numeric.adapt ty v
  if value.ty ≠ ty then throw .typeMismatch
  unless value.matchesLayout layouts true do throw .invalidLayout
  return ((), .present value)

def write (layouts : List Layout) (b : Body) (xs : Slots) (p : Place) (v : Value)
    (mode := WriteMode.install) (indices : Slots := xs) : Except Fault Slots := do
  checkWrite layouts b indices p
  return (← visit layouts b xs p (put layouts b p mode v) indices).2

def reserve (b : Body) (p : Place) : Edit Ty := fun ty old => do
  writable b p .install old
  return (ty, .vacant)

def load (consume : Bool) : Edit Value := fun _ s =>
  match s with
  | .live (some v) => .ok (v, if consume then .vacant else s)
  | .live none => .error .moved
  | .dead => .error (if consume then .moved else .stale)

/-- Moving the last component out of a root tuple vacates the tuple itself.
A record keeps its skeleton. An enum keeps its active variant. -/
def vacateTuple (layouts : List Layout) (xs : Slots) (i : Nat) : Slots :=
  match xs[i]? with
  | some (.live (some (.aggregate id _ fields))) =>
    match layouts[id]? with
    | some (.tuple _) => if fields.allVacant then xs.set i .vacant else xs
    | _ => xs
  | _ => xs

/-- Checking a place can materialize a record before its first field assignment. -/
def checkPlace (layouts : List Layout) (b : Body) (xs : Slots) (p : Place) :
    Except Fault Slots := do
  if p.isView then
    discard <| View.resolve layouts b xs p
    return xs
  return (← visit layouts b xs p (fun _ old => .ok ((), old))).2

private def checkCopy (layouts : List Layout) (b : Body) (xs : Slots) (p : Place) :
    Except Fault Unit := do
  if b.hasExclusive layouts then
    let view ← View.resolve layouts b xs p
    if let .cell ty _ := view then
      if ty.mayHoldExclusive layouts then throw .exclusiveConflict
    view.authorize layouts b xs .shared

def loadPlace (layouts : List Layout) (b : Body) (xs : Slots) (p : Place) (consume : Bool)
    (indices : Slots := xs) (holders : Slots := indices) : Except Fault (Value × Slots) := do
  if consume then
    checkWrite layouts b indices p (some .moveBlockedByLoan) (holders := holders)
    visit layouts b xs p (load true) indices
  else if p.isView then
    return (← readView layouts b indices p, xs)
  else
    checkCopy layouts b indices p
    visit layouts b xs p (load false) indices

def transfer (layouts : List Layout) (b : Body) (xs : Slots) (src dst : Place) (consume : Bool) :
    Except Fault Slots := do
  let resolved ← checkPlace layouts b xs src
  if consume && samePlace layouts b xs src dst then return resolved
  let (_, prepared) ← visit layouts b resolved dst (reserve b dst) xs
  let moves := if consume then transferPlan layouts b xs src dst else []
  let (value, rest) ← loadPlace layouts b prepared src consume xs
    (transferHolders layouts b xs src moves)
  if !consume && b.hasHandles layouts && ownsPayload value then throw .typeMismatch
  let written ← write layouts b rest dst value .install xs
  let result := relocate written moves
  if consume && !src.projections.isEmpty then return vacateTuple layouts result src.base
  return result

def assemble (tag : Option Nat) (values : List Value) : Ty → Except Fault Value
  | .aggregate id => .ok (.aggregate id tag (.ofList values))
  | .array elem =>
    if tag.isNone then .ok (.array elem values.length (.ofList values)) else .error .invalidLayout
  | .boxed target =>
    if tag.isNone then .ok (.boxed target (.ofList values)) else .error .invalidLayout
  | _ => .error .invalidLayout

def construct (layouts : List Layout) (b : Body) (xs : Slots) (tag : Option Nat)
    (args : List Operand) (dst : Place) : Except Fault Slots := do
  let (ty, prepared) ← visit layouts b xs dst (reserve b dst)
  let moves := fieldPlan layouts b xs args dst
  let (values, rest) ← takeArgs b prepared args (pinnedHolders xs moves) layouts
  let value ← assemble tag values ty
  return relocate (← write layouts b rest dst value .install xs) moves

def store (layouts : List Layout) (b : Body) (xs : Slots) (d : Nat) (arg : Operand) :
    Except Fault Slots := do
  let moves := match arg with
    | .local i => transferPlan layouts b xs i d
    | .constant _ => []
  let (v, rest) ← take b xs arg (pinnedHolders xs moves) layouts
  return relocate (← write layouts b rest d v .replace) moves

def clear (layouts : List Layout) (b : Body) (xs : Slots) (p : Place)
    (excluding : List Nat := []) : Except Fault Slots := do
  checkWrite layouts b xs p (some .externalSurvivor) excluding
  return (← visit layouts b xs p (fun _ old => .ok ((), old.clear))).2

/-- Consume the result of ordinary MIR evaluation without evaluating the expression again. -/
def checkAssertion (site : Nat) : Value → Except Fault Unit
  | .bool true => .ok ()
  | .bool false => .error (.assertionFailed site)
  | _ => .error .typeMismatch

/-- Execute an operation without advancing the program point. -/
def operation (body : Body) (xs : Slots) (op : Op) (layouts : List Layout := []) :
    Except Fault Slots := do
  match op with
  | .storageLive i => return xs.set i (← slot xs i).activate
  | .storageDead i =>
    checkWrite layouts body xs i (some .externalSurvivor)
    let _ ← slot xs i
    return xs.set i .dead
  | .checkPlace p => checkPlace layouts body xs p
  | .constant v d => write layouts body xs d (← constant v)
  | .copy s d => transfer layouts body xs s d false
  | .move s d => transfer layouts body xs s d true
  | .borrow mode src dst =>
    let view ← View.resolve layouts body xs src
    view.authorize layouts body xs mode true
    write layouts body xs dst (← view.borrow layouts xs mode)
  | .construct tag args d => construct layouts body xs tag args d
  | .unary op arg d =>
    let v ← Numeric.unary op (← operand body xs arg layouts)
    write layouts body xs d v
  | .binary op left right d =>
    let v ← Numeric.binary op (← operand body xs left layouts) (← operand body xs right layouts)
    write layouts body xs d v
  | .convert arg target d =>
    let v ← Numeric.convert (← operand body xs arg layouts) target
    write layouts body xs d v
  | .store d incoming => store layouts body xs d incoming
  | .drop p _ => clear layouts body xs p
  | .cleanup roots _ => roots.foldlM (fun ys (i : Nat) => clear layouts body ys i roots) xs
  | .proofStart _ => return xs
  | .proofAssert site condition =>
    checkAssertion site (← operand body xs condition layouts)
    return xs

end SomeLang.Machine
