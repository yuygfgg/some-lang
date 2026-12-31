import SomeLang.Runtime.Cleanup
import SomeLang.ParseI64

/-! Array, box and slice operations for concrete cell identities. -/

namespace SomeLang.Runtime

def construct (dst : Location) (tag : Option Nat) (args : List Operand) : Eval Unit := do
  let target ← cell dst.cell
  match target.ty with
  | .array elem =>
    unless tag.isNone do throw .invalidLayout
    let (a, descriptor) ← newBacking elem
    let mut slots := #[]
    for arg in args do
      let id ← newCell a elem
      put id (← takeOperand arg a)
      slots := slots.push id
    install dst (.array a descriptor slots.size slots)
  | .boxed ty =>
    let [arg] := args | throw .badArguments
    unless tag.isNone do throw .invalidLayout
    let payload ← newRoot ty
    put payload (← takeOperand arg (← cell payload).allocation)
    install dst (.boxed payload)
  | .aggregate _ =>
    let fields ← args.mapM (fun arg => takeOperand arg target.allocation)
    install dst (← buildValue target.allocation target.ty tag fields)
  | _ => throw .invalidLayout

private def takeRef (arg : Operand) (dst : Nat) : Eval Reference := do
  let .ref r ← takeOperand arg (← cell dst).allocation | throw .typeMismatch
  validateReference r
  return r

private def lengthOf (arg : Operand) : Eval Nat := do
  let value ← operand arg
  let n ← match value with
    | .ref r => do
      validateReference r
      if let some seq := r.sequence then pure seq.length
      else
        let (_, seq) ← sequenceAt { cell := r.cell, authority := r.authority }
        pure seq.length
    | .array _ _ _ fields => pure fields.size
    | .aggregate _ fields => pure fields.length
    | _ => throw .typeMismatch
  match arg, value with
  | .local i, _ => scheduleCleanup [← localCell i]
  | .constant _, .ref r => endHolder r.holder
  | _, _ => pure ()
  return n

private structure Buffer where
  owner : Nat
  element : Ty
  allocation : Nat
  descriptor : Nat
  capacity : Nat
  elements : Array Nat
  authority : List Nat

private def openArray (arg : Operand) : Eval Buffer := do
  let .ref r ← operand arg | throw .typeMismatch
  validateReference r
  unless r.mode == .exclusive && r.sequence.isNone do throw .sharedConflict
  let owner ← followBox r.cell
  checkAccess owner true r.authority
  let .array element := (← cell owner).ty | throw .typeMismatch
  let .array a descriptor cap elements ← read owner | throw .typeMismatch
  return ⟨owner, element, a, descriptor, cap, elements, r.authority⟩

private def Buffer.commit (b : Buffer) : Eval Unit := do
  let _ ← take b.owner
  put b.owner (.array b.allocation b.descriptor b.capacity b.elements)
  extend b.owner b.authority

-- A parent's access follows its handle. An independent element address
-- cannot move. Empty views pin the allocation's own descriptor.
private def Buffer.detach (b : Buffer) (start : Nat) : Eval Unit := do
  let suffix := (b.elements.extract start b.elements.size).toList
  checkRelocation (b.descriptor :: suffix)
  shrink b.authority (← footprint .access suffix) (← footprint .relocation suffix)

private def Buffer.grow (b : Buffer) (additional : Nat) : Eval Buffer := do
  let length := b.elements.size + additional
  if length ≤ b.capacity then return b
  b.detach 0
  let mut capacity := b.capacity
  for _ in [:additional] do
    if length ≤ capacity then break
    capacity := max 1 (2 * capacity)
  if capacity ≥ 2 ^ 64 then throw .capacity
  let (allocation, descriptor) ← newBacking b.element
  let mut elements := #[]
  for src in b.elements do
    let dst ← newCell allocation b.element
    if (← cell src).value.isSome then relocate src dst
    elements := elements.push dst
  releaseAllocation b.allocation
  return { b with allocation, descriptor, capacity, elements }

private def push (arg item : Operand) (dst : Nat) : Eval Unit := do
  let b ← (← openArray arg).grow 1
  let id ← newCell b.allocation b.element
  put id (← takeOperand item b.allocation)
  Buffer.commit { b with elements := b.elements.push id }
  endHolder (← takeRef arg (← localCell dst)).holder
  installUnit dst

private def appendBytes (arg source : Operand) (dst : Nat) : Eval Unit := do
  let target ← localCell dst
  let r ← takeRef source target
  let some seq := r.sequence | throw .typeMismatch
  let b ← (← openArray arg).grow seq.length
  let mut elements := b.elements
  for src in seq.cells do
    checkAccess src false r.authority
    let .scalar (.int .u8 byte) ← read src | throw .typeMismatch
    let id ← newCell b.allocation b.element
    put id (.scalar (.int .u8 byte))
    elements := elements.push id
  Buffer.commit { b with elements }
  endHolder r.holder
  endHolder (← takeRef arg target).holder
  installUnit dst

private def remove (arg index : Operand) (dst : Nat) : Eval Unit := do
  let b ← openArray arg
  let i ← indexValue index
  let some selected := b.elements[i]? | throw (.abort .boundsFailure)
  b.detach i
  relocate selected dst
  -- Move each source to its immediate predecessor. A vacant source
  -- leaves its predecessor vacant, so holes also shift by one.
  let mut slot := selected
  for src in b.elements.extract (i + 1) b.elements.size do
    if (← cell src).value.isSome then relocate src slot
    slot := src
  releaseCell slot
  Buffer.commit { b with elements := b.elements.pop }
  endHolder (← takeRef arg dst).holder

/-- On the first visit, run element destructors with the caller's grant.
On resumption all elements are vacant. Only then retire the backing slots. -/
private def clear (hooks : Hooks) (arg : Operand) (dst : Nat) : Eval Bool := do
  let b ← openArray arg
  let ids := b.elements.toList
  checkRelocation (b.descriptor :: ids)
  let cells := (← get).cells
  if ids.any (fun k => (cells.get? k).any (·.value.isSome)) then
    queueRoots ids b.authority false
    unless ← flush hooks do return false
  b.detach 0
  for id in ids do releaseCell id
  Buffer.commit { b with elements := #[] }
  endHolder (← takeRef arg (← localCell dst)).holder
  installUnit dst
  return true

private def unbox (arg : Operand) (dst : Nat) : Eval Unit := do
  let .boxed payload ← takeOperand arg (← cell dst).allocation | throw .typeMismatch
  let owner := (← cell payload).allocation
  relocate payload dst
  releaseAllocation owner

private def takeSequence (arg : Operand) (dst : Nat) (mode : RefMode) :
    Eval (Reference × Sequence) := do
  let r ← takeRef arg dst
  unless r.mode == mode do throw .sharedConflict
  let some seq := r.sequence | throw .typeMismatch
  return (r, seq)

-- A projection transfers the reference and its existing grant. Only a
-- split creates two independently movable child grants.
private def installView (dst : Nat) (r : Reference) (seq : Sequence) : Eval Unit :=
  install { cell := dst } (.ref { r with cell := seq.target, sequence := some seq })

private def splitView (dst : Nat) (r : Reference) (left right : Sequence) : Eval Unit := do
  for id in left.cells do checkPackageFull id
  for id in right.cells do checkPackageFull id
  let a ← borrow (slice left r.authority) .exclusive
  let b ← borrow (slice right r.authority) .exclusive
  endHolder r.holder
  build dst none [.ref a, .ref b]

-- The end of a view is one position past its last physical element.
-- Advancing another full stride could run past the backing allocation.
private def boundary (seq : Sequence) (i : Nat) : Nat :=
  if seq.length == 0 then seq.start
  else if i == seq.length then seq.position (i - 1) + 1
  else seq.position i

private def splitAt (arg index : Operand) (dst : Nat) : Eval Unit := do
  let n ← indexValue index
  let (r, seq) ← takeSequence arg dst .exclusive
  if seq.lanes.isSome then throw .typeMismatch
  if n > seq.length then throw (.abort .boundsFailure)
  let left := { seq with length := n }
  let right := { seq with start := boundary seq n, length := seq.length - n }
  splitView dst r left right

private def steppedCount (n step : Nat) : Nat :=
  if n == 0 then 0 else (n - 1) / step + 1

private def selectView (arg first step : Operand) (dst : Nat) (mode : RefMode)
    (last : Option Operand := none) : Eval Unit := do
  let (r, seq) ← takeSequence arg dst mode
  if seq.lanes.isSome then throw .typeMismatch
  let lo ← indexValue first
  let hi ← match last with
    | none => pure seq.length
    | some stop => indexValue stop
  let k ← indexValue step
  unless lo ≤ hi ∧ hi ≤ seq.length ∧ k > 0 do throw (.abort .boundsFailure)
  let stride := seq.stride * k
  if stride ≥ 2 ^ 64 then throw (.abort .arithmeticOverflow)
  installView dst r { seq with start := boundary seq lo, length := steppedCount (hi - lo) k, stride }

private def contiguousRun (arg first count : Operand) (dst : Nat) (mode : RefMode) :
    Eval Unit := do
  let (r, seq) ← takeSequence arg dst mode
  if seq.lanes.isSome then throw .typeMismatch
  let i ← indexValue first
  let n ← indexValue count
  unless i + n ≤ seq.length ∧ (seq.stride = 1 ∨ n ≤ 1) do throw (.abort .boundsFailure)
  installView dst r { seq with start := boundary seq i, length := n, stride := 1 }

private def lanesMut (arg width : Operand) (dst : Nat) : Eval Unit := do
  let (r, seq) ← takeSequence arg dst .exclusive
  unless seq.contiguous do throw .typeMismatch
  let n ← indexValue width
  if n == 0 then throw (.abort .boundsFailure)
  installView dst r { seq with stride := n, lanes := some n }

private def splitLane (arg : Operand) (dst : Nat) : Eval Unit := do
  let (r, seq) ← takeSequence arg dst .exclusive
  let some n := seq.lanes | throw .typeMismatch
  if n == 0 then throw (.abort .boundsFailure)
  -- One element from each remaining row, including a partial final row.
  let count := steppedCount seq.length n
  let lane := { seq with length := count, lanes := none }
  let rest := { seq with
    start := seq.start + min 1 seq.length, length := seq.length - count, lanes := some (n - 1) }
  splitView dst r lane rest

private def viewMetadata (arg : Operand) (dst : Nat) (op : Intrinsic) : Eval Unit := do
  let (r, seq) ← takeSequence arg dst .shared
  let n ← match op, seq.lanes with
    | .stridedLen, none => pure seq.length
    | .stridedStride, none => pure seq.stride
    | .laneCount, some remaining => pure remaining
    | _, _ => throw .typeMismatch
  endHolder r.holder
  install { cell := dst } (.scalar (.int .usize n))

/-- Recombination is recoverable. A rejected pair keeps both descriptors
and all existing children. A successful join delegates from both grants. -/
def joined? (loans : List Grant) (left right : Reference) : Option Sequence := do
  let a ← left.sequence
  let b ← right.sequence
  guard (left.mode == .exclusive && right.mode == .exclusive)
  guard (a.contiguous && b.contiguous)
  guard (a.allocation == b.allocation && a.source == b.source && a.elements == b.elements)
  guard (a.start + a.length == b.start && b.start + b.length ≤ a.elements.size)
  guard (!intersects left.authority right.authority)
  guard (!loans.any fun g => intersects g.parents (left.authority ++ right.authority))
  return { a with length := a.length + b.length }

private def recombine (a b : Operand) (dst : Nat) : Eval Unit := do
  let left ← takeRef a dst
  let right ← takeRef b dst
  let tags := (← get).program.tags
  match joined? (← get).loans left right with
  | some seq =>
    let r ← borrow (slice seq (left.authority ++ right.authority)) .exclusive
    endHolder left.holder
    endHolder right.holder
    build dst (some tags.resultOk) [.ref r]
  | none =>
    let c ← cell dst
    let [pairTy] ← members c.ty (some tags.resultErr) 1 | throw .invalidLayout
    let pair ← buildValue c.allocation pairTy none [.ref left, .ref right]
    build dst (some tags.resultErr) [pair]

private def parseI64 (arg : Operand) (dst : Nat) : Eval Unit := do
  let r ← takeRef arg dst
  let some seq := r.sequence | throw .typeMismatch
  let mut bytes := []
  for id in seq.cells do
    checkAccess id false r.authority
    let .scalar (.int .u8 n) ← read id | throw .typeMismatch
    bytes := UInt8.ofNat n.toNat :: bytes
  endHolder r.holder
  let p := (← get).program
  let t := p.tags
  let c ← cell dst
  let some shape := ParseI64.resolve p.layouts c.ty t.resultOk t.resultErr t.parseInvalid
    | throw .invalidLayout
  install { cell := dst } (← materialize c.allocation (shape.encode (ParseI64.parse bytes.reverse)))

def intrinsic (hooks : Hooks) (op : Intrinsic) (args : List Operand) (slot next : Nat) :
    Eval Unit := do
  let id ← localCell slot
  let dst : Location := { cell := id }
  match op, args with
  | .array, [] => construct dst none []
  | .boxed, [x] => construct dst none [x]
  | .unbox, [x] => unbox x id
  | .len, [x] => install dst (.scalar (.int .usize (← lengthOf x)))
  | .push, [a, v] => push a v slot
  | .appendBytes, [a, source] => appendBytes a source slot
  | .remove, [a, i] => remove a i id
  | .clear, [a] => unless ← clear hooks a slot do return
  | .splitAt, [a, i] | .splitStrided, [a, i] => splitAt a i id
  | .recombineSlices, [a, b] => recombine a b id
  | .strided, [a, i, k] => selectView a i k id .shared
  | .stridedMut, [a, i, k] => selectView a i k id .exclusive
  | .stridedSelect, [a, i, j, k] => selectView a i k id .shared (some j)
  | .stridedSelectMut, [a, i, j, k] => selectView a i k id .exclusive (some j)
  | .stridedSlice, [a, i, n] => contiguousRun a i n id .shared
  | .stridedSliceMut, [a, i, n] => contiguousRun a i n id .exclusive
  | .lanesMut, [a, n] => lanesMut a n id
  | .splitLane, [a] => splitLane a id
  | .stridedLen, [a] | .stridedStride, [a] | .laneCount, [a] => viewMetadata a id op
  | .bitCast, [x] =>
    let target ← cell id
    let some t := target.ty.num? | throw .typeMismatch
    let .scalar value ← takeOperand x target.allocation | throw .typeMismatch
    install dst (.scalar (← liftFault (Numeric.bitCast value t)))
  | .parseI64, [x] => parseI64 x id
  | .abort, _ => throw (.abort .sourceAbort)
  | _, _ => return ← hooks.call (.intrinsic op) args slot next
  jump next

end SomeLang.Runtime
