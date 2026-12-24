import SomeLang.Runtime.Core
import SomeLang.Runtime.Scheduler

/-!
Run a Lean shadow in an ordinary call frame. The shadow sees snapshots.
Only the adapter can write borrowed storage or enter a callback. The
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

-- The inline depth cannot exceed the number of distinct record and array
-- layouts. Consuming a callback result must also vacate its component cells.
def snapshot (consume : Bool) : Nat → Nat → Eval FFI.Data
  | 0, _ => throw .invalidLayout
  | depth + 1, id => do
    let v ← if consume then take id else read id
    match v with
    | .aggregate none ids =>
      let values ← ids.mapM (snapshot consume depth)
      match ← layoutAt (← cell id).ty with
      | .record .. => return .record values
      | .inlineArray .. => return .array values
      | _ => throw .foreignContract
    | _ => liftFault (inputScalar v)

private def object (id : Nat) (consume := false) : Eval FFI.Data := do
  snapshot consume ((← get).program.layouts.length + 1) id

-- A new result owns fresh children. A write through a borrow leaves each
-- child in its original cell, including the target of a field projection.
def storeObject (replace : Bool) : Nat → Nat → FFI.Data → Eval Unit
  | 0, _, _ => throw .invalidLayout
  | depth + 1, id, data => do
    let c ← cell id
    match data with
    | .record vs | .array vs =>
      let .aggregate _ := c.ty | throw .foreignContract
      let layout ← layoutAt c.ty
      match data, layout with
      | .record _, .record .. | .array _, .inlineArray .. => pure ()
      | _, _ => throw .foreignContract
      let some ts := layout.checkedMembers none vs.length | throw .foreignContract
      unless ts.length == vs.length do throw .foreignContract
      let ids ← if replace then do
          let .aggregate none ids ← read id | throw .foreignContract
          unless ids.length == vs.length do throw .foreignContract
          pure ids
        else do
          let ids ← ts.mapM (newCell c.allocation ·)
          put id (.aggregate none ids)
          pure ids
      for child in ids, v in vs do storeObject replace depth child v
    | _ =>
      let v ← outputScalar c.ty data
      if replace then
        let _ ← take id
        pure ()
      put id v

private def storeValue (id : Nat) (data : FFI.Data) (replace := false) : Eval Unit := do
  storeObject replace ((← get).program.layouts.length + 1) id data

private def reference (id : Nat) (write : Bool) : Eval Reference := do
  let .ref r ← read id | throw .foreignContract
  if write && r.mode != .exclusive then throw .foreignContract
  validateReference r
  return r

/-- Read one argument using the current frame's actual storage and permissions. -/
def input (kind : FFI.Param) (id : Nat) : Eval FFI.Data := do
  match kind with
  | .scalar _ => object id
  | .callback .. => return .callback
  | .ref w _ =>
    let r ← reference id w
    if r.sequence.isSome then throw .foreignContract
    checkAccess r.cell false r.authority
    object r.cell
  | .slice w _ =>
    let r ← reference id w
    let some view := r.sequence | throw .foreignContract
    return .slice (← view.cells.mapM fun k => do
      checkAccess k false r.authority
      object k)
  | .bytes w =>
    let r ← reference id w
    let some view := r.sequence | throw .foreignContract
    unless view.element == .int .u8 do throw .foreignContract
    let mut bytes := []
    for k in view.cells do
      checkAccess k false r.authority
      let .scalar (.int .u8 n) ← read k | throw .foreignContract
      bytes := n.toNat.toUInt8 :: bytes
    return .bytes bytes.reverse

private def update (kind : FFI.Param) (id : Nat) (data : FFI.Data) : Eval Unit := do
  let r ← reference id true
  match kind, r.sequence, data with
  | .ref true _, none, v =>
    checkAccess r.cell true r.authority
    storeValue r.cell v true
  | .slice true _, some view, .slice vs =>
    unless vs.length ≤ view.length do throw .foreignContract
    for k in view.cells, v in vs do
      checkAccess k true r.authority
      storeValue k v true
  | .bytes true, some view, .bytes bytes =>
    unless view.element == .int .u8 && bytes.length ≤ view.length do throw .foreignContract
    for k in view.cells, b in bytes do
      checkAccess k true r.authority
      let _ ← take k
      put k (.scalar (.int .u8 b.toNat))
  | _, _, _ => throw .foreignContract

private def updateBuffers (sig : FFI.Signature) (args : List Nat) (writes : FFI.Writes)
    (updates : FFI.Updates) : Eval Unit := do
  for (index, data) in writes.map (fun (i, bs) => (i, FFI.Data.bytes bs)) ++ updates do
    let some kind := sig.params[index]?.filter FFI.Param.writable | throw .foreignContract
    let some id := args[index]? | throw .foreignContract
    update kind id data

theorem updateBuffers_nil (sig : FFI.Signature) (args : List Nat) (s : State) :
    updateBuffers sig args [] [] s = .ok ((), s) := rfl

theorem updateBuffers_readOnly {sig : FFI.Signature} (readOnly : sig.params.all (!·.writable))
    (args : List Nat) (writes : FFI.Writes) (updates : FFI.Updates) (s : State)
    (changed : writes ≠ [] ∨ updates ≠ []) :
    updateBuffers sig args writes updates s = .error .foreignContract := by
  have invalid (i : Nat) : sig.params[i]?.filter FFI.Param.writable = none := by
    cases found : sig.params[i]? with
    | none => rfl
    | some p =>
      have allowed := List.all_eq_true.mp readOnly p (List.mem_of_getElem? found)
      simp only [Bool.not_eq_true'] at allowed
      simp [allowed]
  cases writes with
  | cons x xs =>
    cases x
    simp only [updateBuffers, List.map_cons, List.cons_append, List.forIn_cons, invalid]
    rfl
  | nil =>
    cases updates with
    | nil => simp at changed
    | cons x xs =>
      cases x
      simp only [updateBuffers, List.map_nil, List.nil_append, List.forIn_cons, invalid]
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
    storeValue dst v
  pushFrame f

theorem invoke_noCallbacks {decl : Foreign} (empty : decl.callbacks = [])
    (args : List Nat) (index : Nat) (values : List FFI.Data) (s : State) :
    invoke decl args index values s = .error .foreignContract := by
  simp only [invoke, empty, List.lookup_nil]
  rfl

def resume (f : Frame) (ret : Nat) : Eval Unit := do
  let value ← if (← cell ret).ty == .unit && (← cell ret).value.isNone then
      pure FFI.Data.unit
    else object ret true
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
  | .call index params writes updates =>
    updateBuffers decl.signature args writes updates
    invoke decl args index params
  | .ret result writes updates =>
    updateBuffers decl.signature args writes updates
    let dst ← localCell (← bodyAt f.body).returnLocal
    if decl.signature.result.aggregate then storeValue dst result
    else put dst (← outputScalar (← cell dst).ty result)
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
