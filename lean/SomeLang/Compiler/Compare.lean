import SomeLang.Compiler.Bridge
import SomeLang.Compiler.Arguments
import SomeLang.Compiler.Display
import SomeLang.Runtime.Observe
import Std.Data.HashMap.Basic

/-!
Compare the Rust machine with the ordinary Lean runtime before each
instruction. Both observers number reachable cells in encounter order.
A reference names its target, even when the target is temporarily vacant.
Only the runtime advances the Lean state. No proof consumes a comparison.
-/

namespace SomeLang.Compiler

structure Comparison where
  steps : Nat
  result : Runtime.Status
  error : Option String

namespace Compare

structure Cursor where
  sources : List BodyInfo
  current : Comparison
  inputs : Array Value

/-- Edges in an observed cell point into the same snapshot. Numbering
cells independently of storage IDs preserves aliasing across frames. -/
inductive Cell where
  | dead | vacant
  | scalar (value : Value)
  | aggregate (layout : Nat) (tag : Option Nat) (fields : List Nat)
  | array (element : Ty) (capacity : Nat) (fields : List Nat)
  | boxed (element : Ty) (payload : Nat)
  | ref (mode : RefMode) (target : Nat)
  | slice (mode : RefMode) (element : Ty) (start stride : Nat) (lanes : Option Nat) (fields : List Nat)
  | buffer (element : Ty) (fields : List Nat)
  | handle (kind : Runtime.HandleKind)
  | pointer (bits : Nat)
  deriving Repr, BEq, Inhabited

structure Frame where
  point : Point
  locals : List Nat
  continuation : Option (Nat × Nat) := none
  deriving Repr, BEq, Inhabited

inductive Snapshot where
  | running (stack : List Frame) (updates : List Cell) (cells : Array Cell)
  | returned (value : Cell) (updates : List Cell) (cells : Array Cell)
  | aborted (point : Point) (reason : AbortReason)
  | falseAssumption (point : Point) (kind : AssumptionKind)
  deriving Repr, BEq

private structure Numbering where
  indices : Std.HashMap Nat Nat := {}
  order : Array Nat := #[]

private abbrev Readback := StateT Numbering (Except Fault)

private def number (id : Nat) : Readback Nat := do
  if let some i := (← get).indices[id]? then return i
  let i := (← get).order.size
  modify fun names => ⟨names.indices.insert id i, names.order.push id⟩
  return i

private def datum (s : Runtime.State) (ty : Ty) (value : Runtime.Datum) : Readback Cell := do
  match value, ty with
  | .scalar v, _ => return .scalar v
  | .aggregate tag ids, .aggregate layout => return .aggregate layout tag (← ids.mapM number)
  | .aggregate _ ids, .buffer element => return .buffer element (← ids.mapM number)
  | .array _ _ cap ids, .array element => return .array element cap (← ids.toList.mapM number)
  | .boxed id, .boxed element => return .boxed element (← number id)
  | .ref r, _ =>
    let _ ← liftM (Runtime.validateReference r s)
    if let some view := r.sequence then
      return .slice r.mode view.element view.start view.stride view.lanes (← view.cells.mapM number)
    return .ref r.mode (← number r.cell)
  | .handle kind _, _ => return .handle kind
  | .pointer bits, _ => return .pointer bits
  | _, _ => throw .invalidLayout

private def readCell (s : Runtime.State) (id : Nat) : Readback Cell := do
  let some c := s.cells.get? id | throw .invalidIdentity
  if !c.live then return .dead
  let some v := c.value | return .vacant
  datum s c.ty v

-- Visit each reachable cell once, including targets in suspended frames.
private def storage (s : Runtime.State) : Readback (Array Cell) := do
  let mut cells := #[]
  for i in [:s.cells.size] do
    let some id := (← get).order[i]? | break
    cells := cells.push (← readCell s id)
  unless cells.size == (← get).order.size do throw .invalidIdentity
  return cells

private def readFrame (f : Runtime.Frame) : Readback Frame := do
  let next := match f.resume with
    | .caller dst next | .generator _ dst next => some (dst, next)
    | _ => none
  return ⟨f.point, ← f.locals.toList.mapM number, next⟩

private def inspect : Runtime.Status → Readback Snapshot
  | .running s => do
    let stack ← s.stack.mapM readFrame
    let updates ← s.inputs.mapM (readCell s)
    return .running stack updates (← storage s)
  | .stopped (.returned value s) => do
    let some body := s.program.bodies[s.program.entry]? | throw .unknownBody
    let some decl := body.locals[body.returnLocal]? | throw .unknownLocal
    let result ← datum s decl.ty value
    let updates ← s.inputs.mapM (readCell s)
    return .returned result updates (← storage s)
  | .stopped (.failed point (.abort reason)) => pure (.aborted point reason)
  | .stopped (.failed point (.assertionFailed _)) => pure (.aborted point .proofAssertion)
  | .stopped (.failed point (.falseAssumption kind)) => pure (.falseAssumption point kind)
  | .stopped (.failed _ error) => throw error

def snapshot (status : Runtime.Status) : Except Fault Snapshot :=
  (inspect status {}).map Prod.fst

@[export sl_dead] def dead := Cell.dead
@[export sl_vacant] def vacant := Cell.vacant
@[export sl_scalar_cell] def scalarCell := Cell.scalar
@[export sl_aggregate_cell] def aggregateCell := Cell.aggregate
@[export sl_array_cell] def arrayCell := Cell.array
@[export sl_box_cell] def boxCell := Cell.boxed
@[export sl_reference_cell] def referenceCell := Cell.ref
@[export sl_slice_cell] def sliceCell := Cell.slice
@[export sl_buffer_cell] def bufferCell := Cell.buffer
@[export sl_pointer_cell] def pointerCell (bits : UInt64) := Cell.pointer bits.toNat
@[export sl_generator_cell] def generatorCell := Cell.handle .generator
@[export sl_task_cell] def taskCell := Cell.handle .task
@[export sl_task_group_cell] def taskGroupCell := Cell.handle .taskGroup
@[export sl_atomic_cell] def atomicCell := Cell.handle .atomic
@[export sl_shared_cell] def sharedCell := Cell.handle .shared
@[export sl_claim_cell] def claimCell := Cell.handle .claim
@[export sl_matrix_cell] def matrixCell := Cell.handle .matrix
@[export sl_row_view_cell] def rowViewCell := Cell.handle .rowView
@[export sl_frame] def frame (body block operation : Nat) (locals : List Nat) : Frame :=
  ⟨⟨body, block, operation⟩, locals, none⟩
@[export sl_continuation] def continuation (f : Frame) (dst next : Nat) : Frame :=
  { f with continuation := some (dst, next) }
@[export sl_running] def running (stack : List Frame) (updates cells : List Cell) :=
  Snapshot.running stack updates cells.toArray
@[export sl_normal_exit] def normalExit (value : Cell) (updates cells : List Cell) :=
  Snapshot.returned value updates cells.toArray
@[export sl_aborted] def aborted (body block operation : Nat) (reason : AbortReason) :=
  Snapshot.aborted ⟨body, block, operation⟩ reason
@[export sl_false_assumption] def falseAssumption (body block operation : Nat) (kind : AssumptionKind) :=
  Snapshot.falseAssumption ⟨body, block, operation⟩ kind

@[export sl_abort_ProofAssertion] def assertion := AbortReason.proofAssertion
@[export sl_abort_SourceAbort] def sourceAbort := AbortReason.sourceAbort
@[export sl_abort_ArithmeticOverflow] def overflow := AbortReason.arithmeticOverflow
@[export sl_abort_DivisionByZero] def divZero := AbortReason.divisionByZero
@[export sl_abort_InvalidShift] def shift := AbortReason.invalidShift
@[export sl_abort_ConversionFailure] def conversion := AbortReason.conversionFailure
@[export sl_abort_BoundsFailure] def bounds := AbortReason.boundsFailure
@[export sl_abort_AllocationFailure] def allocation := AbortReason.allocationFailure

inductive Arguments where
  | text (items : List String)
  | values (items : List Value)

private def prepare (c : Capture) (args : Arguments) : Except String Cursor := do
  let values ← match args with
    | .text items => parseArgs c.program items
    | .values items => pure items
  let initial := Runtime.init c.program values
  if let .stopped (.failed _ fault) := initial then throw s!"invalid call: {repr fault}"
  -- Rust borrows the actual target after installing it in independent storage.
  let inputs := values.map fun
    | .frozen v | .unique v => v
    | v => v
  return ⟨c.sources, ⟨0, initial, none⟩, inputs.toArray⟩

@[export sl_begin_compare] def start (c : Capture) (args : Arguments) : Cursor :=
  match prepare c args with
  | .ok cursor => cursor
  | .error e => ⟨c.sources, ⟨0, Runtime.init c.program [], some e⟩, #[]⟩

@[export sl_ready] def ready (c : Cursor) := c.current.error.isNone
@[export sl_current] def current (c : Cursor) := c.current

-- The Rust caller visits checked values according to the parameter types.
-- Lean owns the representation of every constructor and field list.
@[export sl_inputs] def inputs (c : Cursor) := c.inputs
@[export sl_input_size] def inputSize (vs : Array Value) : USize := vs.size.toUSize
@[export sl_input_at] def inputAt (vs : Array Value) (i : USize) : Value := vs[i.toNat]!

@[export sl_input_bits] def inputBits : Value → UInt64
  | .int t n => (t.toBits n).toUInt64
  | .float _ x => x.toUInt64
  | .bool b => if b then 1 else 0
  | .unit => 0
  | _ => panic! "expected a scalar input"

@[export sl_input_tag] def inputTag : Value → UInt32
  | .aggregate _ (some tag) _ => tag.toUInt32
  | _ => panic! "expected an enum input"

@[export sl_input_capacity] def inputCapacity : Value → UInt64
  | .array _ capacity _ => capacity.toUInt64
  | _ => panic! "expected a growable array input"

@[export sl_input_fields] def inputFields : Value → Array Value
  | .frozenSlice _ fields | .uniqueSlice _ fields | .aggregate _ _ fields
  | .array _ _ fields | .boxed _ fields => collect fields #[]
  | _ => panic! "expected a composite input"
where
  collect (fields : Fields) (acc : Array Value) : Array Value :=
    match fields with
    | .nil => acc
    | .present v rest => collect rest (acc.push v)
    | .vacant _ => panic! "vacant field in a checked input"

private def mismatch (sources : List BodyInfo) (rust lean : Snapshot) : String := Id.run do
  let .running rs ru rc := rust | return s!"Rust: {repr rust}\nLean: {repr lean}"
  let .running ls lu lc := lean | return s!"Rust: {repr rust}\nLean: {repr lean}"
  if rs.length != ls.length then
    return s!"stack depth differs, Rust {rs.length}, Lean {ls.length}"
  for ((r, l), depth) in (rs.zip ls).zipIdx do
    if r.point != l.point then
      return s!"frame {depth} point differs\nRust: {repr r.point}\nLean: {repr l.point}"
    let info := sources[r.point.body]?
    let name := (info.map BodyInfo.name).getD s!"body {r.point.body}"
    if r.continuation != l.continuation then return s!"{name}, frame {depth} continuation differs"
    if r.locals.length != l.locals.length then return s!"{name}, frame {depth} local count differs"
    for ((a, b), i) in (r.locals.zip l.locals).zipIdx do
      if a != b || rc[a]? != lc[b]? then
        let label := ((info.bind (·.localName? i)).map fun x => s!" ({x})").getD ""
        return s!"{name}, frame {depth}, slot {i}{label}\nRust: {repr rc[a]?}\nLean: {repr lc[b]?}"
  if ru != lu then return s!"exclusive updates differ\nRust: {repr ru}\nLean: {repr lu}"
  for i in [:max rc.size lc.size] do
    if rc[i]? != lc[i]? then return s!"cell {i} differs\nRust: {repr rc[i]?}\nLean: {repr lc[i]?}"
  return "unrecognized state difference"

@[export sl_compare_result] def finish (c : Cursor) (rust : Snapshot) : Comparison := Id.run do
  if c.current.error.isSome then return c.current
  let loc := match c.current.result with
    | .running s => lookup c.sources s.point
    | .stopped (.failed p _) => lookup c.sources p
    | .stopped _ => none
  let detail ← match snapshot c.current.result with
    | .ok lean =>
      if rust == lean then return c.current
      pure (mismatch c.sources rust lean)
    | .error fault => pure s!"runtime fault: {repr fault}"
  let message := s!"{(loc.map toString).getD "end of execution"}: mismatch after {c.current.steps} steps\n{detail}"
  return { c.current with error := some message }

@[export sl_compare_step] def observe (c : Cursor) (rust : Snapshot) : Cursor :=
  let checked := finish c rust
  match checked.error, checked.result with
  | none, .running s => { c with current := ⟨checked.steps + 1, Runtime.step s, none⟩ }
  | _, _ => { c with current := checked }

@[export sl_text_arguments] def textArguments := Arguments.text
@[export sl_value_arguments] def valueArguments := Arguments.values
@[export sl_report] def report (c : Comparison) : IO String := do
  if let some err := c.error then throw <| IO.userError err
  return s!"Matched {c.steps} MIR steps."

end Compare
end SomeLang.Compiler
