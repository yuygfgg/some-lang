import SomeLang.Compiler.Bridge
import SomeLang.Compiler.Arguments
import SomeLang.Compiler.Display
import SomeLang.Machine
import SomeLang.Validate

/-!
Rust supplies the observed state before each instruction. Advance the Lean
machine independently and retain only the first mismatch. This test runner
does not participate in any proof.
-/

namespace SomeLang.Compiler

structure Comparison where
  steps : Nat
  result : Status
  error : Option String
  deriving Repr

namespace Compare

structure Cursor where
  capture : Capture
  current : Comparison
  inputs : Array Value

@[export sl_dead] def dead := Slot.dead
@[export sl_vacant] def vacant := Slot.vacant
@[export sl_present] def present := Slot.present
@[export sl_frame] def frame := Frame.mk
@[export sl_caller] def caller (frame : Frame) (dst next : Nat) (writes : List Loan) :=
  Caller.mk frame dst next writes
@[export sl_running] def running (top : Frame) (stack : List Caller) :=
  Status.running ⟨top, stack⟩
@[export sl_normal_exit] def normalExit (value : Value) (updates : List Slot) :=
  Status.stopped (.returned value updates)
@[export sl_aborted] def aborted (body block operation : Nat) (reason : AbortReason) :=
  Status.stopped (.failed ⟨body, block, operation⟩ (.abort reason))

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
  c.program.validate
  let values ← match args with
    | .text items => parseArgs c.program items
    | .values items => pure items
  let initial := init c.program c.program.entry values
  if let .stopped _ := initial then throw s!"invalid call: {repr initial}"
  -- Rust borrows the actual target after installing it in independent storage.
  let inputs := values.map fun
    | .frozen v | .unique v => v
    | v => v
  return ⟨c, ⟨0, initial, none⟩, inputs.toArray⟩

@[export sl_begin_compare] def start (c : Capture) (args : Arguments) : Cursor :=
  match prepare c args with
  | .ok cursor => cursor
  | .error e => ⟨c, ⟨0, init c.program c.program.entry [], some e⟩, #[]⟩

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

private def stateDifference (c : Capture) (rust lean : State) : String := Id.run do
  let rs := rust.frame :: rust.stack.map Caller.frame
  let ls := lean.frame :: lean.stack.map Caller.frame
  if rs.length != ls.length then
    return s!"stack depth differs, Rust {rs.length}, Lean {ls.length}"
  for ((r, l), depth) in (rs.zip ls).zipIdx do
    if r.point != l.point then
      return s!"frame {depth} point differs\nRust: {repr r.point}\nLean: {repr l.point}"
    let info := c.sources[r.body]?
    let name := (info.map BodyInfo.name).getD s!"body {r.body}"
    if r.locals.length != l.locals.length then
      return s!"{name} slot count differs, Rust {r.locals.length}, Lean {l.locals.length}"
    for ((a, b), i) in (r.locals.zip l.locals).zipIdx do
      if a != b then
        let label := ((info.bind (·.localName? i)).map fun x => s!" ({x})").getD ""
        return s!"{name}, frame {depth}, slot {i}{label}\nRust: {repr a}\nLean: {repr b}"
  for ((r, l), i) in (rust.stack.zip lean.stack).zipIdx do
    if r.destination != l.destination || r.continuation != l.continuation then
      return s!"caller {i} continuation differs\nRust: {r.destination} -> {r.continuation}\n" ++
        s!"Lean: {l.destination} -> {l.continuation}"
    if r.writes != l.writes then
      return s!"caller {i} write targets differ\nRust: {repr r.writes}\nLean: {repr l.writes}"
  return "unrecognized state difference"

private def statusText : Status → String
  | .running s => s!"running at {repr s.frame.point}"
  | .stopped o => toString (repr o)

private def mismatch (c : Cursor) (rust : Status) : String :=
  let loc := match c.current.result with
    | .running s => lookup c.capture.sources s.frame.point
    | .stopped (.failed p _) => lookup c.capture.sources p
    | .stopped _ => none
  let detail := match rust, c.current.result with
    | .running r, .running l => stateDifference c.capture r l
    | r, l => s!"Rust: {statusText r}\nLean: {statusText l}"
  s!"{(loc.map toString).getD "end of execution"}: mismatch after {c.current.steps} steps\n{detail}"

@[export sl_compare_result] def finish (c : Cursor) (rust : Status) : Comparison :=
  if c.current.error.isSome || c.current.result == rust then c.current
  else { c.current with error := some (mismatch c rust) }

@[export sl_compare_step] def observe (c : Cursor) (rust : Status) : Cursor :=
  let checked := finish c rust
  match checked.error, checked.result with
  | none, .running s => { c with current := ⟨checked.steps + 1, step c.capture.program s, none⟩ }
  | _, _ => { c with current := checked }

@[export sl_text_arguments] def textArguments := Arguments.text
@[export sl_value_arguments] def valueArguments := Arguments.values
@[export sl_report] def report (c : Comparison) : IO String := do
  if let some err := c.error then throw <| IO.userError err
  return s!"Matched {c.steps} MIR steps."

end Compare
end SomeLang.Compiler
