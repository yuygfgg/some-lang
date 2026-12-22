import SomeLang.Runtime.Core
import SomeLang.Runtime.Scheduler

/-!
Run a Lean shadow in an ordinary call frame. The shadow sees snapshots.
Only the adapter can update a borrowed slice or enter a callback. The
ownership model of the C declaration is never part of this program.
-/

namespace SomeLang.Runtime.Foreign

private def inputScalar : Datum → Except Fault FFI.Data
  | .scalar .unit => .ok .unit
  | .scalar (.bool b) => .ok (.bool b)
  | .scalar (.int _ n) => .ok (.int n)
  | .scalar (.float _ n) => .ok (.float n)
  | .pointer id => .ok (.handle id)
  | _ => .error .foreignContract

/-- Check a foreign reply against its destination type before storing it. -/
def outputScalar (ty : Ty) (data : FFI.Data) : Eval Datum := do
  match ty, data with
  | .unit, .unit => return .scalar .unit
  | .bool, .bool b => return .scalar (.bool b)
  | .int t, .int n =>
    unless t.inRange n do throw .foreignContract
    return .scalar (.int t n)
  | .float t, .float x =>
    unless x < 2 ^ t.width do throw .foreignContract
    return .scalar (.float t x)
  | .aggregate _, .handle id =>
    unless (← get).program.resource? ty == some .foreignHandle do throw .foreignContract
    return .pointer id
  | _, _ => throw .foreignContract

private def buffer (id : Nat) (write : Bool) : Eval (Reference × Sequence) := do
  let .ref r ← read id | throw .foreignContract
  let some view := r.sequence | throw .foreignContract
  unless view.element == .int .u8 && (!write || r.mode == .exclusive) do
    throw .foreignContract
  validateReference r
  return (r, view)

/-- Read one argument using the current frame's actual storage and permissions. -/
def input (kind : FFI.Param) (id : Nat) : Eval FFI.Data := do
  match kind with
  | .scalar _ => liftFault (inputScalar (← read id))
  | .callback .. => return .callback
  | .bytes _ =>
    let (r, view) ← buffer id false
    let mut bytes := []
    for k in view.cells do
      checkAccess k false r.authority
      let .scalar (.int .u8 n) ← read k | throw .foreignContract
      bytes := n.toNat.toUInt8 :: bytes
    return .bytes bytes.reverse

private def updateBuffers (sig : FFI.Signature) (args : List Nat) (writes : FFI.Writes) : Eval Unit := do
  for (index, bytes) in writes do
    unless sig.params[index]? == some (.bytes true) do throw .foreignContract
    let some id := args[index]? | throw .foreignContract
    let (r, view) ← buffer id true
    unless bytes.length ≤ view.length do throw .foreignContract
    for k in view.cells, b in bytes do
      checkAccess k true r.authority
      let _ ← take k
      put k (.scalar (.int .u8 b.toNat))

theorem updateBuffers_nil (sig : FFI.Signature) (args : List Nat) (s : State) :
    updateBuffers sig args [] s = .ok ((), s) := rfl

theorem updateBuffers_readOnly {sig : FFI.Signature} (readOnly : sig.params.all (· != .bytes true))
    (args : List Nat) (index : Nat) (bytes : List UInt8) (writes : FFI.Writes) (s : State) :
    updateBuffers sig args ((index, bytes) :: writes) s = .error .foreignContract := by
  have invalid : (sig.params[index]? == some (.bytes true)) = false := by
    cases found : sig.params[index]? with
    | none => rfl
    | some p =>
      have allowed := List.all_eq_true.mp readOnly p (List.mem_of_getElem? found)
      simpa [bne] using allowed
  simp only [updateBuffers, List.forIn_cons, invalid, Bool.false_eq_true, ↓reduceIte]
  rfl

private def invoke (decl : Foreign) (args : List Nat) (index : Nat)
    (values : List FFI.Data) : Eval Unit := do
  let some targets := decl.callbacks.lookup index | throw .foreignContract
  let some closure := args[index]? | throw .foreignContract
  let f ← freshFrame (← closureTarget closure targets) .callback
  let env :: params ← parameters f | throw .foreignContract
  unless params.length == values.length do throw .foreignContract
  put env (.ref (← borrow { cell := closure } .exclusive))
  for dst in params, v in values do
    put dst (← outputScalar (← cell dst).ty v)
  pushFrame f

theorem invoke_noCallbacks {decl : Foreign} (empty : decl.callbacks = [])
    (args : List Nat) (index : Nat) (values : List FFI.Data) (s : State) :
    invoke decl args index values s = .error .foreignContract := by
  simp only [invoke, empty, List.lookup_nil]
  rfl

def resume (f : Frame) (ret : Nat) : Eval Unit := do
  let value ← if (← cell ret).ty == .unit && (← cell ret).value.isNone then
      pure FFI.Data.unit
    else liftFault (inputScalar (← take ret))
  let _ ← popFrame
  releaseFrame f
  updateTop fun caller => { caller with replies := value :: caller.replies }

/-- Apply the selected shadow after the runtime advances the cursor.
The current request reads its history and sample from the old world. -/
def respond (decl : Foreign) (f : Frame) (world : FFI.World)
    (shadow : FFI.Implementation) : Eval Unit := do
  let args ← parameters f
  let values ← (decl.signature.params.zip args).mapM fun (t, id) => input t id
  let action := shadow.run ⟨values, f.replies, world.history⟩ (world.oracle.sample world.cursor)
  match action with
  | .stop => throw (.abort .sourceAbort)
  | .invalid => throw .foreignContract
  | .call index params writes =>
    updateBuffers decl.signature args writes
    invoke decl args index params
  | .ret result writes =>
    updateBuffers decl.signature args writes
    let dst ← localCell (← bodyAt f.body).returnLocal
    put dst (← outputScalar (← cell dst).ty result)
    let record : FFI.Record := ⟨decl.symbol, values, result⟩
    modify fun s => { s with world.history := record :: world.history }
    jump 1

/-- A waiting thread remains at its call. A later interaction can resume
it. If no other thread can run, a finite delay is indistinguishable from
a reply now. An infinite wait is a stopped path in that case. -/
def execute (decl : Foreign) : Eval Unit := do
  let f ← top
  let world := (← get).world
  modify fun s => { s with world.cursor := world.cursor + 1 }
  let shadow := (world.bindings.lookup decl.symbol).getD ⟨FFI.unknown decl.signature, false⟩
  unless shadow.total do
    match world.oracle.progress world.cursor with
    | .respond => pure ()
    | .stop => throw (.abort .sourceAbort)
    | .wait =>
      if (← get).extra.ready.toList.isEmpty then throw .stalled
      return
  respond decl f world shadow

end SomeLang.Runtime.Foreign
