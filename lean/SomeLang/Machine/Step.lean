import SomeLang.Machine.Arguments
import SomeLang.Machine.Intrinsic

/-!
One transition executes one MIR operation or terminator. A direct call
pushes its caller and enters the callee. Only a return pops that caller.
-/

namespace SomeLang
namespace Machine

/-- An instruction reads only the active frame. Dispatch applies the stack effect. -/
inductive Action where
  | next (frame : Frame)
  | call (callee : Frame) (caller : Caller)
  | ret (value : Value) (updates : List Slot := [])
  deriving Repr, BEq, DecidableEq

def bodyAt (bodies : List Body) (id : Nat) : Except Fault Body :=
  match bodies[id]? with
  | some body => .ok body
  | none => .error .unknownBody

def result (body : Body) (xs : Slots) (layouts : List Layout := []) : Except Fault Value := do
  let ty := (← declaration body body.returnLocal).ty
  if ty.mayHoldLoan layouts || ty.isInternal then throw .typeMismatch
  let storage ← slot xs body.returnLocal
  if ty = .unit then return .unit
  let .live (some v) := storage | throw .uninitialized
  if v.ty ≠ ty then throw .typeMismatch
  return v

/-- Write a returned value and jump to the caller's continuation. -/
def resume (bodies : List Body) (caller : Caller) (v : Value) (layouts : List Layout := [])
    (updates : List Slot := []) :
    Except Fault Frame := do
  let body ← bodyAt bodies caller.frame.body
  let mode := if v.ty = .unit then WriteMode.forwardUnit else .install
  let restored ← restoreArgs layouts body.forExecution caller.frame.locals caller.writes updates
  let locals ← write layouts body.forExecution restored caller.destination v mode
  return { caller.frame.jump caller.continuation with locals }

/-- Read the callable through the exclusive environment argument. A
reference to a second callable with the same layout grants no authority. -/
private def invokeTag (layouts : List Layout) (body : Body) (xs : Slots)
    (callee : Place) (args : List Operand) : Except Fault (Nat × Nat) := do
  unless callee.projections.isEmpty do throw .invalidProjection
  let .local holder :: _ := args | throw .typeMismatch
  let .borrowed (.aggregate id) loan ← readDirect body xs holder layouts | throw .typeMismatch
  unless loan.mode == .exclusive do throw .exclusiveConflict
  unless loan.region == .cell ⟨callee.base, []⟩ do throw .typeMismatch
  unless (← declaration body callee.base).ty == .aggregate id do throw .typeMismatch
  let some (.callable envs) := layouts[id]? | throw .invalidLayout
  if let some fault := conflict body xs loan.region .shared (some loan) (layouts := layouts) then
    throw fault
  let value@(.aggregate actual (some tag) _) ← read xs callee.base | throw .typeMismatch
  unless actual == id && value.matchesLayout layouts true do throw .invalidLayout
  return (tag, envs.length)

def invokeTarget (layouts : List Layout) (body : Body) (xs : Slots)
    (callee : Place) (targets : List Nat) (args : List Operand) : Except Fault Nat := do
  let (tag, count) ← invokeTag layouts body xs callee args
  unless targets.length == count do throw .invalidLayout
  let some id := targets[tag]? | throw .unknownBody
  return id

/-- Renumbering bodies changes the selected body, never the closure tag. -/
theorem invokeTarget_map (r : Nat → Nat) (layouts : List Layout) (body : Body) (xs : Slots)
    (callee : Place) (targets : List Nat) (args : List Operand) :
    invokeTarget layouts body xs callee (targets.map r) args =
      r <$> invokeTarget layouts body xs callee targets args := by
  unfold invokeTarget
  cases invokeTag layouts body xs callee args with
  | error => rfl
  | ok pair =>
    obtain ⟨tag, count⟩ := pair
    simp only [bind, Except.bind, List.length_map, List.getElem?_map]
    split <;> try rfl
    cases targets[tag]? <;> rfl

/-- A successful dispatch selects the body's tag through an exclusive
grant to that exact callable. The active environment has its declared shape. -/
theorem invokeTarget_resolved {layouts : List Layout} {body : Body} {xs : Slots}
    {callee : Place} {targets : List Nat} {args : List Operand} {target : Nat}
    (ok : invokeTarget layouts body xs callee targets args = .ok target) :
    ∃ holder rest id envs tag fields loan,
      callee.projections = [] ∧ args = .local holder :: rest ∧
      readDirect body xs holder layouts =
        .ok (.borrowed (.aggregate id) loan) ∧
      loan.mode = .exclusive ∧ loan.region = .cell ⟨callee.base, []⟩ ∧
      layouts[id]? = some (.callable envs) ∧ targets.length = envs.length ∧
      read xs callee.base = .ok (.aggregate id (some tag) fields) ∧
      (Value.aggregate id (some tag) fields).matchesLayout layouts true = true ∧
      targets[tag]? = some target := by
  cases result : invokeTag layouts body xs callee args with
  | error => simp [invokeTarget, result, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨tag, count⟩ := pair
    simp only [invokeTarget, result, bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    simp only [invokeTag, bind, Except.bind, pure, Except.pure] at result
    repeat' first | contradiction | split at result
    cases result
    rename_i shape _
    simp only [Bool.and_eq_true, beq_iff_eq] at shape
    obtain ⟨rfl, checked⟩ := shape
    simp only [List.isEmpty_iff, beq_iff_eq] at *
    refine ⟨_, _, _, ‹List (List Ty)›, _, _, ‹Loan›, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, checked, ?_⟩ <;> assumption

/-- Direct and indirect calls share the same argument transfer and writeback. -/
def startCall (bodies : List Body) (layouts : List Layout) (f : Frame) (body : Body)
    (callee : Nat) (args : List Operand) (dst continuation : Nat) : Except Fault Action := do
  let target ← bodyAt bodies callee
  let (values, locals) ← takeArgs body.forExecution f.locals args (layouts := layouts)
  let inputs ← values.mapM (passArgument body.forExecution f.locals (layouts := layouts))
  let frame ← enter callee target inputs layouts true
  return .call frame ⟨{ f with locals }, dst, continuation, values.filterMap writeTarget⟩

def terminator (bodies : List Body) (layouts : List Layout) (f : Frame) (body : Body) :
    Term → Except Fault Action
  | .goto target => .ok (.next (f.jump target))
  | .branch condition yes no => do
    let .bool b ← operand body.forExecution f.locals condition layouts | throw .typeMismatch
    return .next (f.jump (if b then yes else no))
  | .switchTag src targets => do
    let (.aggregate _ (some tag) _, locals) ← loadPlace layouts body.forExecution f.locals src false
      | throw .invalidProjection
    let some target := targets.lookup tag | throw .invalidProjection
    return .next { f.jump target with locals }
  | .call callee args dst continuation =>
    startCall bodies layouts f body callee args dst continuation
  | .invoke callee targets args dst continuation => do
    let id ← invokeTarget layouts body.forExecution f.locals callee targets args
    startCall bodies layouts f body id args dst continuation
  | .bitCast arg target dst continuation => do
    let (v, rest) ← take body.forExecution f.locals arg (layouts := layouts)
    let locals ← write layouts body.forExecution rest dst (← Numeric.bitCast v target)
    return .next { f.jump continuation with locals }
  | .len arg dst continuation => do
    let (ref, rest) ← take body.forExecution f.locals arg (layouts := layouts)
    let view ← View.fromValue ref
    let (_, origin, _, length) ← view.sequence layouts f.locals
    discard <| origin.read f.locals
    let size ← Numeric.checked .usize length .conversionFailure
    let locals ← write layouts body.forExecution rest dst size
    return .next { f.jump continuation with locals }
  | .intrinsic op dst continuation => do
    let locals ← intrinsic layouts body.forExecution f.locals op dst
    return .next { f.jump continuation with locals }
  | .ret => do
    let value ← result body f.locals layouts
    return .ret value (← collect layouts body f.locals value)
  | .abort => .error (.abort .sourceAbort)
  | .unreachable => .error .unreachable

/-- Once the tag is known, a callable invocation executes exactly the
selected body's direct call with the hidden argument still in front. -/
theorem invoke_eq_call {bodies : List Body} {layouts : List Layout} {f : Frame} {body : Body}
    {callee : Place} {targets : List Nat} {args : List Operand} {target dst next : Nat}
    (selected : invokeTarget layouts body.forExecution f.locals callee targets args = .ok target) :
    terminator bodies layouts f body (.invoke callee targets args dst next) =
      terminator bodies layouts f body (.call target args dst next) := by
  simp only [terminator, selected]
  rfl

def transition (bodies : List Body) (layouts : List Layout) (f : Frame) : Except Fault Action := do
  let body ← bodyAt bodies f.body
  let some block := body.blocks[f.block]? | throw .invalidPoint
  match block.ops[f.operation]? with
  | some op =>
    let locals ← operation body.forExecution f.locals op layouts
    return .next { f with locals, operation := f.operation + 1 }
  | none =>
    if f.operation = block.ops.length then terminator bodies layouts f body block.term
    else throw .invalidPoint

def finish (bodies : List Body) (layouts : List Layout) (pc : Point) (stack : List Caller)
    (v : Value) (updates : List Slot := []) : Status :=
  match stack with
  | [] => .stopped (.returned v updates)
  | caller :: rest =>
    match resume bodies caller v layouts updates with
    | .ok frame => .running ⟨frame, rest⟩
    | .error fault => .stopped (.failed pc fault)

def dispatch (bodies : List Body) (layouts : List Layout) (pc : Point) (stack : List Caller) :
    Except Fault Action → Status
  | .ok (.next frame) => .running ⟨frame, stack⟩
  | .ok (.call frame caller) => .running ⟨frame, caller :: stack⟩
  | .ok (.ret v updates) => finish bodies layouts pc stack v updates
  | .error fault => .stopped (.failed pc fault)

end Machine

/-- Execute the current MIR point. A failure stops at that point without unwinding. -/
def step (p : Program) (s : State) : Status :=
  Machine.dispatch p.bodies p.layouts s.frame.point s.stack
    (Machine.transition p.bodies p.layouts s.frame)

end SomeLang
