import SomeLang.Runtime.Storage

/-! Resolve typed projections to stable cells, following one active loan at a time. -/

namespace SomeLang.Runtime

private def ensureSkeleton (p : Location) : Eval Unit := do
  let c ← cell p.cell
  if c.value.isSome || !c.live then return
  let .aggregate _ := c.ty | return
  let layout ← layoutAt c.ty
  let some fields := layout.members none | return
  p.requireWritable
  checkAccess p.cell true p.authority
  let ids ← fields.mapM fun ty => newCell c.allocation ty
  install p (.aggregate none ids)

def followBox (id : Nat) : Eval Nat := do
  let mut base := id
  for _ in [: (← get).cells.size] do
    let .boxed payload ← read base | return base
    base := payload
  throw .permissionInvariant

private def follow (p : Location) (r : Reference) : Eval Location := do
  validateReference r
  unless p.authority.isEmpty do checkAccess p.cell false p.authority
  return {
    cell := r.cell
    authority := r.authority
    readOnly := p.readOnly || r.mode == .shared
    sequence := r.sequence }

def sequenceAt (p : Location) : Eval (Location × Sequence) := do
  if let some view := p.sequence then return (p, view)
  let mut src := p
  if let .ref r ← read src.cell then
    src ← follow src r
    if let some view := src.sequence then return (src, view)
  let base ← followBox src.cell
  let c ← cell base
  match ← read base with
  | .array a descriptor _ elements =>
    let .array elem := c.ty | throw .invalidLayout
    return (src, whole a base descriptor elements elem)
  | .aggregate none fields =>
    let elem ← match c.ty with
      | .buffer elem => pure elem
      | ty => do
        let .inlineArray elem _ ← layoutAt ty | throw .invalidProjection
        pure elem
    return (src, whole c.allocation base base fields.toArray elem)
  | _ => throw .invalidProjection

private def member (src : Location) (proj : Projection) : Eval Location := do
  let .aggregate tag fields ← read src.cell | throw .invalidProjection
  let layout ← layoutAt (← cell src.cell).ty
  if let .variantPayload expected _ := proj then
    unless tag == some expected do throw .invalidProjection
  let index ← match layout, proj with
    | .callable _, .tupleField i => pure i
    | _, _ => do
      let some (i, _) := layout.project proj | throw .invalidProjection
      pure i
  let some target := fields[index]? | throw .invalidProjection
  return { src with cell := target }

private def bound (index : Option Nat) (fallback : Nat) : Eval Nat :=
  match index with
  | none => pure fallback
  | some slot => indexValue (.local slot)

private def project (src : Location) (proj : Projection) : Eval Location := do
  match proj with
  | .field _ | .tupleField _ | .index _ | .indexCursor _ | .subslice .. =>
    if src.sequence.isNone then ensureSkeleton src
  | _ => pure ()
  match proj with
  | .field _ | .tupleField _ | .variantPayload .. => member src proj
  | .dereference =>
    match ← read src.cell with
    | .ref r => follow src r
    | .boxed payload => return { src with cell := payload, sequence := none }
    | _ => throw .invalidProjection
  | .index slot | .indexCursor slot =>
    let (base, view) ← sequenceAt src
    unless view.contiguous do throw .invalidProjection
    let i ← indexValue (.local slot)
    unless i < view.length do throw (.abort .boundsFailure)
    let some target := view.elements[view.start + i]? | throw .invalidLayout
    return { base with cell := target, sequence := none }
  | .subslice first last =>
    let (base, view) ← sequenceAt src
    unless view.contiguous do throw .invalidProjection
    let lo ← bound first 0
    let hi ← bound last view.length
    unless lo ≤ hi ∧ hi ≤ view.length do throw (.abort .boundsFailure)
    let sub := { view with start := view.start + lo, length := hi - lo }
    return { base with cell := sub.target, sequence := some sub }

def resolve (place : Place) : Eval Location := do
  let f ← top
  let some decl := (← bodyAt f.body).locals[place.base]? | throw .unknownLocal
  let temporary := place.projections.isEmpty && decl.role == .temporary
  let src : Location := { cell := ← localCell place.base, temporary }
  place.projections.foldlM project src

/-- Moving the last field out of a tuple also vacates the tuple slot. -/
def vacateTuple (src : Place) : Eval Unit := do
  match src.projections.getLast? with
  | some (.field _) | some (.tupleField _) | some (.variantPayload ..) =>
    let id ← localCell src.base
    let c ← cell id
    let some (.aggregate none fields) := c.value | return
    let .tuple _ ← layoutAt c.ty | return
    let s ← get
    if fields.all (fun k => (s.cells.get? k).all (·.value.isNone)) then
      let _ ← take id
      for k in fields do releaseCell k
  | _ => pure ()

end SomeLang.Runtime
