import SomeLang.Machine.ParseI64

/-!
Check each table and instruction of a program, including blocks that
entry cannot reach. Slot initialization and lifetime are execution properties.
-/

namespace SomeLang
namespace Validate

private abbrev Check := Except String

private def bodyAt (p : Program) (id : Nat) : Check Body :=
  match p.bodies[id]? with
  | some b => .ok b
  | none => .error s!"unknown body {id}"

private def localTy (b : Body) (i : Nat) : Check Ty :=
  match b.locals[i]? with
  | some decl => .ok decl.ty
  | none => .error s!"unknown local {i}"

private def layoutAt (p : Program) (ty : Ty) : Check Layout := do
  let .aggregate id := ty | throw "expected an aggregate type"
  let some layout := p.layouts[id]? | throw s!"unknown layout {id}"
  return layout

private def distinct (ids : List Nat) (kind : String) : Check Unit := do
  let mut seen := []
  for id in ids do
    if seen.contains id then throw s!"duplicate {kind} {id}"
    seen := id :: seen

private def owns (owners : List Nat) : Ty → Bool
  | .aggregate id => owners.contains id
  | ty => ty.isHandle

private def isSlicePair (p : Program) : Ty → Bool
  | .aggregate id => p.layouts[id]?.any (·.slicePair?.isSome)
  | _ => false

-- Each pass marks at least one new layout or reaches the fixed point.
private def owningLayouts (p : Program) : List Nat := Id.run do
  let mut owners := []
  for _ in p.layouts do
    let old := owners.length
    for (layout, i) in p.layouts.zipIdx do
      if !owners.contains i && layout.fieldTypes.any (owns owners) then
        owners := i :: owners
    if owners.length == old then break
  return owners

-- Follow every handle to its stored type. References remain local to a
-- frame and cannot occur inside an allocation or another aggregate.
private def storedType : Ty → Ty
  | .array elem | .boxed elem => storedType elem
  | ty => ty

private def dataType (p : Program) (ty : Ty) : Check Unit := do
  let content := storedType ty
  if content.isInternal || content.isRef then throw s!"invalid stored type {repr content}"
  if isSlicePair p content then throw "a slice pair must occupy a local slot"
  if let .aggregate _ := content then discard <| layoutAt p content

-- Reject cycles through handles as well as inline fields. A successful
-- check gives a finite type tree for each local and argument.
private def layouts (p : Program) : Check Unit := do
  let mut pending := []
  for (layout, id) in p.layouts.zipIdx do
    match layout with
    -- A signature can occur only in an unused variant or empty collection.
    -- An empty environment table admits no constructor tag.
    | .tuple _ | .callable _ => pure ()
    | .inlineArray _ length =>
      unless length < 2^64 do throw s!"array length does not fit usize in layout {id}"
    | .record _ fields => distinct (fields.map Prod.fst) "record field"
    | .enumTy _ variants => distinct (variants.map Prod.fst) "enum variant"
    let stored := match layout.slicePair? with
      | some elem => [elem]
      | none => layout.fieldTypes
    for field in stored do
      (dataType p field).mapError fun e => s!"layout {id}, {e}"
    let deps := stored.filterMap fun ty =>
      match storedType ty with
      | .aggregate i => some i
      | _ => none
    pending := (id, deps) :: pending
  for _ in p.layouts do
    if pending.isEmpty then return ()
    let next := pending.filter fun node =>
      node.2.any fun i => pending.any fun other => other.1 == i
    if next.length == pending.length then throw "cyclic layout"
    pending := next

private def elementTy (p : Program) (ty : Ty) : Check Ty := do
  if let .array elem := ty then return elem
  let .inlineArray element _ ← layoutAt p ty | throw "expected an inline array"
  return element

private def index (b : Body) (i : Nat) : Check Unit := do
  let .int _ ← localTy b i | throw s!"index local {i} must be an integer"

private inductive Access where
  | read | write | borrow (mode : RefMode) | check

private def Access.needsWrite : Access → Bool
  | .write | .borrow .exclusive => true
  | _ => false

-- A subslice denotes a region. Indexing that region selects a single place.
private def placeTy (p : Program) (b : Body) (place : Place) (access := Access.read) :
    Check Ty := do
  let mut ty ← localTy b place.base
  let mut region := false
  for projection in place.projections do
    match projection with
    | .dereference =>
      if access.needsWrite && ty.isShared then throw "cannot modify a shared view"
      match ty with
      | .shared target | .exclusive target | .boxed target => ty := target
      | .sharedSlice elem | .exclusiveSlice elem => ty := elem; region := true
      | _ => throw "invalid dereference"
    | .subslice start stop =>
      if let some i := start then index b i
      if let some i := stop then index b i
      unless region do ty ← elementTy p ty
      region := true
    | .index i | .indexCursor i =>
      index b i
      unless region do ty ← elementTy p ty
      region := false
    | _ =>
      if region then throw "expected a slice index"
      let layout ← layoutAt p ty
      let some (_, member) := layout.project projection
        | throw s!"invalid projection {repr projection} on {repr ty}"
      ty := member
  match access with
  | .borrow mode =>
    if ty.isRef || isSlicePair p ty then throw "cannot borrow a reference slot"
    return mode.ty ty region
  | .check => return ty
  | .read | .write =>
    if region then throw "a slice region must be borrowed"
    return ty

private def operandTy (b : Body) : Operand → Check Ty
  | .local i => localTy b i
  | .constant v => do
    unless v.literalShape do throw "expected a scalar or a complete byte string constant"
    if v.valid then .ok v.ty else .error s!"out-of-range constant {repr v}"

private def integer (b : Body) (arg : Operand) : Check IntTy := do
  let .int ty ← operandTy b arg | throw "expected an integer operand"
  return ty

private def numeric (b : Body) (arg : Operand) : Check NumTy := do
  let some ty := (← operandTy b arg).num? | throw "expected a numeric operand"
  return ty

-- A divergent expression supplies no value. An integer of the same width
-- still requires an explicit conversion or bit cast to change its type.
private def checkType (expected actual : Ty) : Check Unit := do
  unless actual == expected || actual == .never do
    throw s!"expected {repr expected}, got {repr actual}"

private def arguments (b : Body) (args : List Operand) (types : List Ty) : Check Unit := do
  unless args.length == types.length do
    throw s!"expected {types.length} operands, got {args.length}"
  for arg in args, ty in types do
    checkType ty (← operandTy b arg)

private def unaryTy (op : UnaryOp) (arg : Ty) : Check Ty :=
  match op, arg with
  | .not, .bool | .bitNot, .int _ | .plus, .int _
  | .neg, .float _ | .plus, .float _ => .ok arg
  | .neg, .int ty =>
    if ty.signed then .ok arg else .error "cannot negate an unsigned integer"
  | _, _ => .error s!"invalid operand type {repr arg} for {repr op}"

private def binaryTy (op : BinaryOp) (ty : NumTy) : Check Ty :=
  match op with
  | .eq | .ne | .lt | .le | .gt | .ge => .ok .bool
  | .add | .sub | .mul | .div => .ok ty.toTy
  | .remainder | .bitAnd | .bitXor | .bitOr | .shl | .shr =>
    match ty with
    | .int _ => .ok ty.toTy
    | .float _ => .error "expected integer operands"

private def operation (p : Program) (owners : List Nat) (b : Body) (op : Op) : Check Unit := do
  let writable := fun x => placeTy p b x .write
  match op with
  | .storageLive i | .storageDead i => discard <| localTy b i
  | .checkPlace i => discard <| placeTy p b i .check
  | .proofStart _ => pure ()
  | .proofAssert _ condition => checkType .bool (← operandTy b condition)
  | .drop i _ => discard <| writable i
  | .constant v dst => checkType (← writable dst) (← operandTy b (.constant v))
  | .copy src dst =>
    let ty ← placeTy p b src
    if ty.mayHoldExclusive p.layouts then throw "cannot copy an exclusive reference"
    if owns owners ty then throw "cannot copy a value that owns heap storage"
    checkType (← writable dst) ty
  | .move src dst => checkType (← writable dst) (← writable src)
  | .borrow mode src dst => checkType (← writable dst) (← placeTy p b src (.borrow mode))
  | .store dst arg => checkType (← localTy b dst) (← operandTy b arg)
  | .construct tag fields dst =>
    match ← writable dst with
    | .array elem =>
      if tag.isSome then throw "array construction does not take a variant tag"
      arguments b fields (List.replicate fields.length elem)
    | .boxed target =>
      if tag.isSome then throw "box construction does not take a variant tag"
      arguments b fields [target]
    | ty =>
      let layout ← layoutAt p ty
      let some types := layout.checkedMembers tag fields.length
        | throw "constructor tag or arity does not match the layout"
      arguments b fields types
  | .unary op arg dst => checkType (← writable dst) (← unaryTy op (← operandTy b arg))
  | .binary op lhs rhs dst =>
    let ty ← numeric b lhs
    unless ty == (← numeric b rhs) do throw "binary operands have different types"
    checkType (← writable dst) (← binaryTy op ty)
  | .convert arg target dst =>
    discard <| numeric b arg
    checkType (← writable dst) target.toTy
  | .cleanup roots _ =>
    distinct roots "cleanup root"
    for i in roots do
      discard <| localTy b i
      if i == b.returnLocal then throw "cleanup includes the return local"

private def exclusiveArray (b : Body) (arg : Operand) : Check Ty := do
  let .exclusive (.array elem) ← operandTy b arg | throw "expected an exclusive array reference"
  return elem

private def intrinsic (p : Program) (b : Body) (op : Intrinsic) (dst : Nat) : Check Unit := do
  let result ← localTy b dst
  match op with
  | .array =>
    let .array _ := result | throw "array requires an Array result"
  | .boxed arg =>
    let .boxed target := result | throw "boxed requires a Box result"
    checkType target (← operandTy b arg)
  | .unbox arg =>
    let .boxed target ← operandTy b arg | throw "unbox requires a Box argument"
    checkType result target
  | .push array item =>
    checkType (← exclusiveArray b array) (← operandTy b item)
    checkType result .unit
  | .remove array index =>
    discard <| integer b index
    checkType result (← exclusiveArray b array)
  | .clear array =>
    discard <| exclusiveArray b array
    checkType result .unit
  | .splitAt whole boundary =>
    let .exclusiveSlice elem ← operandTy b whole | throw "split_at requires an exclusive slice"
    checkType (.int .usize) (← operandTy b boundary)
    unless (← layoutAt p result).slicePair? == some elem do
      throw "split_at requires a matching pair of exclusive slices"
  | .parseI64 arg okTag errTag invalidTag =>
    checkType (.sharedSlice (.int .u8)) (← operandTy b arg)
    unless (ParseI64.resolve p.layouts result okTag errTag invalidTag).isSome do
      throw "parse_i64 requires Result<i64, ParseError>"

private def call (p : Program) (b : Body) (id : Nat) (args : List Operand) (dst : Nat) :
    Check (List Local × Ty) := do
  let target ← bodyAt p id
  let params := target.locals.filter (·.role.isParameter)
  arguments b args (params.map Local.ty)
  let result ← localTy target target.returnLocal
  checkType (← localTy b dst) result
  return (params, result)

private def invoke (p : Program) (b : Body) (callee : Place) (targets : List Nat)
    (args : List Operand) (dst : Nat) : Check Unit := do
  unless callee.projections.isEmpty do throw "expected a direct callable local"
  let ty ← localTy b callee.base
  let .callable envs ← layoutAt p ty | throw "expected a callable layout"
  unless targets.length == envs.length do throw "incomplete callable target table"
  let .local holder :: _ := args | throw "missing environment reference"
  unless (← localTy b holder) == .exclusive ty do throw "expected an exclusive environment reference"
  let mut signature := none
  for id in targets do
    let (params, result) ← call p b id args dst
    unless params.head? == some ⟨.exclusive ty, .parameter⟩ do
      throw s!"incorrect environment parameter in body {id}"
    if signature.any (· != (params, result)) then throw "inconsistent callable signature"
    signature := some (params, result)

private def terminator (p : Program) (b : Body) (term : Term) : Check Unit := do
  for target in term.successors do
    unless target < b.blocks.length do throw s!"unknown block {target}"
  match term with
  | .branch cond .. =>
    unless (← operandTy b cond) == .bool do throw "branch condition must be Boolean"
  | .switchTag place targets =>
    let .enumTy _ variants ← layoutAt p (← placeTy p b place)
      | throw "switch requires an enum"
    distinct (targets.map Prod.fst) "switch variant"
    for (tag, _) in targets do
      unless variants.any (·.1 == tag) do throw s!"unknown variant {tag}"
  | .call id args dst _ => discard <| call p b id args dst
  | .invoke callee targets args dst _ => invoke p b callee targets args dst
  | .bitCast arg target dst _ =>
    unless (← numeric b arg).width == target.width do throw "bit cast changes width"
    checkType (← localTy b dst) target.toTy
  | .intrinsic op dst _ => intrinsic p b op dst
  | .len arg dst _ =>
    match ← operandTy b arg with
    | .sharedSlice _ | .exclusiveSlice _ => pure ()
    | .shared target | .exclusive target => discard <| elementTy p target
    | _ => throw "len requires a sequence reference"
    checkType (← localTy b dst) (.int .usize)
  | .goto _ | .ret | .abort | .unreachable => pure ()

-- A call that returns never has a syntactic continuation but no normal edge.
private def edges (p : Program) (term : Term) : Check (List Nat) := do
  if let id :: _ := term.callees then
    let callee ← bodyAt p id
    if (← localTy callee callee.returnLocal) == .never then return []
  return term.successors

private def exits (p : Program) (b : Body) (result : Ty) : Check Unit := do
  let mut pending := [b.entry]
  let mut seen := pending
  -- Mark blocks when enqueuing them. Each iteration visits a distinct block.
  for _ in b.blocks do
    let id :: rest := pending | return ()
    pending := rest
    let some block := b.blocks[id]? | throw s!"unknown block {id}"
    match block.term with
    | .unreachable => throw s!"control reaches Unreachable in block {id}"
    | .ret => if result == .never then throw s!"never function returns in block {id}"
    | _ =>
      for next in ← edges p block.term do
        unless seen.contains next do
          seen := next :: seen
          pending := next :: pending

private def body (p : Program) (owners : List Nat) (b : Body) : Check Unit := do
  unless b.entry < b.blocks.length do throw s!"unknown entry block {b.entry}"
  let result ← localTy b b.returnLocal
  let mut errorTag := none
  for (decl, i) in b.locals.zipIdx do
    if let .vacantParameter tag := decl.role then
      unless decl.ty.isExclusive do throw s!"vacant parameter {i} must be exclusive"
      let .enumTy _ variants ← layoutAt p result | throw "vacant parameters require a Result"
      unless variants.length == 2 && variants.all (·.2.length == 1) &&
          (variants.lookup tag).isSome do throw "invalid Result error variant"
      if errorTag.any (· != tag) then throw "vacant parameters disagree on the error variant"
      errorTag := some tag
    let ty ← match decl.ty with
      | .shared target | .sharedSlice target | .exclusive target | .exclusiveSlice target => do
        if decl.role == .returnValue then throw s!"reference local {i} escapes on return"
        if target.isRef then throw s!"nested reference in local {i}"
        pure target
      | _ => pure decl.ty
    if isSlicePair p decl.ty then
      unless decl.role == .binding || decl.role == .temporary do
        throw s!"slice pair {i} cannot cross a call boundary"
    else
      (dataType p ty).mapError fun e => s!"local {i}, {e}"
    unless (decl.role == .returnValue) == (i == b.returnLocal) do
      throw s!"incorrect return role for local {i}"
  for (block, i) in b.blocks.zipIdx do
    for (op, j) in block.ops.zipIdx do
      (operation p owners b op).mapError fun err => s!"block {i}, operation {j}, {err}"
    (terminator p b block.term).mapError fun err => s!"block {i}, terminator, {err}"
  exits p b result

end Validate

/-- Validate all captured bodies before executing a program or stating its contract. -/
def Program.validate (p : Program) : Except String Unit := do
  discard <| Validate.bodyAt p p.entry
  let owners := Validate.owningLayouts p
  Validate.layouts p
  -- A tag must denote the same implementation at every invocation of
  -- the same callable layout, including invocations in cold blocks.
  let mut dispatch : List (Ty × List Nat) := []
  for (body, i) in p.bodies.zipIdx do
    (Validate.body p owners body).mapError fun err => s!"body {i}, {err}"
    for block in body.blocks do
      if let .invoke callee targets .. := block.term then
        let ty ← Validate.localTy body callee.base
        match dispatch.lookup ty with
        | some known =>
          if known != targets then throw s!"body {i}, inconsistent callable target table"
        | none => dispatch := (ty, targets) :: dispatch

end SomeLang
