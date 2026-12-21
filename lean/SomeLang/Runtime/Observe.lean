import SomeLang.Runtime.Step

/-!
Read a snapshot without changing ownership. The runtime keeps its
store and reference identities. A caller can inspect ordinary values and
exclusive inputs after execution. Opaque resources need the original store.
-/

namespace SomeLang

/-- A read-only observation of a runtime cell. -/
inductive Slot where
  | dead
  | live (value : Option Value)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Slot.vacant : Slot := .live none
abbrev Slot.present (v : Value) : Slot := .live (some v)

/-- The return value and the final contents of exclusive arguments. -/
inductive Outcome where
  | returned (value : Value) (updates : List Slot := [])
  | failed (point : Point) (fault : Fault)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Runtime

private def projectValue (s : State) : Nat → Ty → Datum → Except Fault Value
  | 0, _, _ => throw .permissionInvariant
  | fuel + 1, ty, value => do
    let fields := fun ids : List Nat => do
      let mut result := Fields.nil
      for id in ids.reverse do
        let some c := s.cells.get? id | throw Fault.staleReference
        if !c.live then throw Fault.staleReference
        match c.value with
        | none => result := .vacant result
        | some v => result := .present (← projectValue s fuel c.ty v) result
      return result
    match value with
    | .scalar v => return v
    | .aggregate tag ids =>
      match ty with
      | .aggregate layout => return .aggregate layout tag (← fields ids)
      | .buffer elem => return .buffer elem (← fields ids)
      | _ => throw .invalidLayout
    | .boxed id =>
      let .boxed target := ty | throw .typeMismatch
      return .boxed target (← fields [id])
    | .array _ _ cap ids =>
      let .array elem := ty | throw .typeMismatch
      return .array elem cap (← fields ids.toList)
    | .ref r =>
      let _ ← validateReference r s
      if let some view := r.sequence then
        let contents ← fields view.cells
        return if r.mode == .shared then .frozenSlice view.element contents
          else .uniqueSlice view.element contents
      let some target := s.cells.get? r.cell | throw .staleReference
      let some datum := target.value | throw .uninitialized
      let v ← projectValue s fuel target.ty datum
      return if r.mode == .shared then .frozen v else .unique v
    | .handle .. | .pointer .. => throw .invalidLayout

def State.observeCell (s : State) (id : Nat) : Except Fault Slot := do
  let some c := s.cells.get? id | throw .invalidIdentity
  if !c.live then return .dead
  let some v := c.value | return .vacant
  return .present (← projectValue s (s.cells.size + 1) c.ty v)

def State.observeLocal (s : State) (slot : Nat) : Except Fault Slot := do
  let some f := s.stack.head? | throw .invalidPoint
  let some id := f.locals[slot]? | throw .unknownLocal
  s.observeCell id

def Outcome.erase : Outcome → Except Fault SomeLang.Outcome
  | .failed point error => pure (.failed point error)
  | .returned value s => do
    let some body := s.program.bodies[s.program.entry]? | throw .unknownBody
    let some decl := body.locals[body.returnLocal]? | throw .unknownLocal
    let result ← projectValue s (s.cells.size + 1) decl.ty value
    return .returned result (← s.inputs.mapM s.observeCell)

end Runtime

/-- A snapshot is a result, never an execution state or a resumable frame. -/
inductive Observation where
  | stopped (outcome : Outcome)
  | running (point : Point)
  | unavailable (fault : Fault)
  deriving Repr, BEq, DecidableEq, Inhabited

def Runtime.Status.observe : Runtime.Status → Observation
  | .running s => .running s.point
  | .stopped o =>
    match o.erase with
    | .ok result => .stopped result
    | .error fault => .unavailable fault

/-- Inspect an actual execution with the default scheduler. Use
`Runtime.execute` to retain the entire store and task queue. -/
def execute (p : Runtime.Program) (args : List Value) (fuel : Nat) :
    Observation :=
  (Runtime.execute p args fuel).observe

end SomeLang
