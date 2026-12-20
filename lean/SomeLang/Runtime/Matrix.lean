import SomeLang.Runtime.Arguments
import SomeLang.Runtime.Rows

/-! Row views retain the matrix borrow and delegate access to individual
elements. Splitting or reordering a view never moves an element. -/

namespace SomeLang.Runtime.Extensions

private def matrixFromValues (height width values : Operand) (dst : Nat) : Eval Unit := do
  let rows ← indexValue height
  let columns ← indexValue width
  let .array old descriptor _ items ← consume values | throw .typeMismatch
  if rows * columns >= 2^64 then throw (.abort .allocationFailure)
  unless rows * columns == items.size do throw (.abort .boundsFailure)
  for item in items do
    let _ ← read item
  checkRelocation (descriptor :: items.toList)
  let allocation ← newAllocation
  let mut elements := #[]
  for item in items do
    let target ← newCell allocation (← cell item).ty
    relocate item target
    elements := elements.push target
  releaseAllocation old
  let id ← freshHandle
  let matrix : Matrix := { allocation, rows, columns, elements }
  modifyExtra fun e => { e with matrices := e.matrices.insert id matrix }
  installLocal dst (.handle .matrix id)

def dropMatrix (id : Nat) : Eval Release := do
  let matrix ← object Extra.matrices id
  if (← get).extra.views.any (fun _ v => v.source == id) then throw .externalSurvivor
  modifyExtra fun e => { e with matrices := e.matrices.erase id }
  return (matrix.elements.toList, [matrix.allocation])

private def saveView (id : Nat) (view : RowView) : Eval Unit :=
  modifyExtra fun e => { e with views := e.views.insert id view }

private def newView (view : RowView) : Eval Datum := do
  let id ← freshHandle
  saveView id view
  return .handle .rowView id

private def eraseView (id : Nat) : Eval Unit :=
  modifyExtra fun e => { e with views := e.views.erase id }

def dropView (id : Nat) : Eval Release := do
  let view ← object Extra.views id
  eraseView id
  let views := (← get).extra.views
  for r in view.dependencies do
    unless views.any (fun _ v => v.dependencies.any (·.holder == r.holder)) do
      endHolder r.holder
  return ([], [])

private def matrixRows (arg : Operand) (dst : Nat) : Eval Unit := do
  -- Transfer the source holder to the view. Only the final view ends it.
  let r ← takeReference arg .exclusive
  let source ← handleId .matrix (← read r.cell)
  let matrix ← object Extra.matrices source
  if matrix.rows > RowLayout.maxRows then throw .capacity
  let layout := RowLayout.indices (Array.range matrix.rows)
  installLocal dst (← newView { source, layout, dependencies := [r] })

private def viewAt (r : Reference) : Eval (Nat × RowView) := do
  let id ← handleId .rowView (← read r.cell)
  return (id, ← object Extra.views id)

private def metadata (arg : Operand) (rows : Bool) (dst : Nat) : Eval Unit :=
  useReference arg .shared fun r => do
    let (_, view) ← viewAt r
    let source ← object Extra.matrices view.source
    let result := if rows then view.layout.count else source.columns
    installLocal dst (.scalar (.int .usize result))

private def splitRows (arg atIndex : Operand) (dst : Nat) : Eval Unit := do
  let index ← indexValue atIndex
  let id ← handleId .rowView (← consume arg)
  let (front, back) ← liftFault ((← object Extra.views id).split index)
  saveView id front
  build (← localCell dst) none [.handle .rowView id, ← newView back]

private def takeRow (arg : Operand) (dst : Nat) : Eval Unit :=
  useReference arg .exclusive fun r => do
    let (id, view) ← viewAt r
    if view.layout.count == 0 then return ← optionResult dst none
    let (front, rest) ← liftFault (view.split 1)
    saveView id rest
    optionResult dst (some (← newView front))

private def mergeViews (left : Nat) (arg : Operand) (complete : Bool) : Eval Unit := do
  let right ← handleId .rowView (← consume arg)
  if left == right then throw .permissionInvariant
  let a ← object Extra.views left
  let b ← object Extra.views right
  let source ← object Extra.matrices a.source
  let merged ← liftFault (a.combine b source.rows complete)
  -- Both dependency lists now belong to the retained handle.
  eraseView right
  saveView left merged

private def appendRows (target arg : Operand) (dst : Nat) : Eval Unit :=
  useReference target .exclusive fun r => do
    let (id, _) ← viewAt r
    mergeViews id arg false
    installUnit dst

private def recombineRows (a b : Operand) (dst : Nat) : Eval Unit := do
  let id ← handleId .rowView (← consume a)
  mergeViews id b true
  installLocal dst (.handle .rowView id)

private def layoutField (id : Nat) : Eval Nat := do
  let .scalar (.int .usize n) ← take id | throw .typeMismatch
  releaseCell id
  unless IntTy.usize.inRange n do throw .typeMismatch
  return n.toNat

private def layoutError (dst id tag : Nat) : Eval Unit := do
  let c ← cell (← localCell dst)
  let tags := (← get).program.tags
  let [pairTy] ← members c.ty (some tags.resultErr) 1 | throw .invalidLayout
  let [_, errorTy] ← members pairTy none 2 | throw .invalidLayout
  let error ← buildValue c.allocation errorTy (some tag) []
  let pair ← buildValue c.allocation pairTy none [.handle .rowView id, error]
  result dst false pair

private def tryRowLayout (arg layout : Operand) (dst : Nat) : Eval Unit := do
  let id ← handleId .rowView (← consume arg)
  let view ← object Extra.views id
  let .aggregate none [a, b, c] ← consume layout | throw .typeMismatch
  let first ← layoutField a
  let count ← layoutField b
  let step ← layoutField c
  let tags := (← get).program.tags
  let some matrix := (← get).extra.matrices.get? view.source
    | return ← layoutError dst id tags.layoutSourceMismatch
  match view.layout.compact tags matrix.rows first count step with
  | .ok layout =>
    saveView id { view with layout }
    result dst true (.handle .rowView id)
  | .error tag => layoutError dst id tag

private def elementMut (arg i j : Operand) (dst : Nat) : Eval Unit := do
  let row ← indexValue i
  let column ← indexValue j
  useReference arg .exclusive fun r => do
    let (_, view) ← viewAt r
    let source ← object Extra.matrices view.source
    let target ← liftFault (view.element source row column)
    let authority := r.authority ++ view.dependencies.flatMap (·.authority)
    let child ← borrow { cell := target, authority } .exclusive
    installLocal dst (.ref child)

def matrixIntrinsic (op : Intrinsic) (args : List Operand) (dst : Nat) : Eval Unit :=
  match op, args with
  | .matrixFromValues, [h, w, values] => matrixFromValues h w values dst
  | .matrixRows, [arg] => matrixRows arg dst
  | .rowCount, [arg] => metadata arg true dst
  | .columnCount, [arg] => metadata arg false dst
  | .splitRows, [arg, n] => splitRows arg n dst
  | .takeRow, [arg] => takeRow arg dst
  | .appendRows, [target, arg] => appendRows target arg dst
  | .tryRowLayout, [arg, layout] => tryRowLayout arg layout dst
  | .elementMut, [arg, i, j] => elementMut arg i j dst
  | .recombineRows, [a, b] => recombineRows a b dst
  | _, _ => throw .badArguments

end SomeLang.Runtime.Extensions
