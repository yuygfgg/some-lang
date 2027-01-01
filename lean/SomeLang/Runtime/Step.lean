import SomeLang.Runtime.Intrinsic
import SomeLang.Runtime.Extensions

/-! A pure interpreter over the compiler's fully instantiated MIR. -/

namespace SomeLang.Runtime

def destination? : Op → Option Place
  | .constant _ p | .copy _ p | .move _ p | .borrow _ _ p | .assumedBorrow _ _ _ p
  | .assumedRead _ _ _ p | .construct _ _ p
  | .unary _ _ p | .binary _ _ _ p | .convert _ _ p => some p
  | _ => none

def operation (hooks : Hooks) (op : Op) : Eval Unit := do
  if let some p := destination? op then
    if p.projections.isEmpty then
      if ← prepareDestination (← resolve p) then
        unless ← flush hooks do return
  match op with
  | .storageLive i => updateCell (← localCell i) fun c => { c with live := true }
  | .storageDead i =>
    let id ← localCell i
    scheduleCleanup [id] [.retire id]
  | .checkPlace p => let _ ← resolve p
  | .constant v p => install (← resolve p) (← literal v)
  | .copy p q | .move p q | .assumedRead _ _ p q =>
    let src ← resolve p
    if let .assumedRead claims .. := op then
      for claim in claims do checkSelection claim.kind claim.anchors src
    let dst ← resolve q
    match op with
    | .move .. | .assumedRead _ true .. =>
      moveValue src dst
      vacateTuple p
    | _ => copyValue src dst
  | .borrow mode p q | .assumedBorrow _ mode p q =>
    let src ← resolve p
    if let .assumedBorrow claims .. := op then
      for claim in claims do checkSelection claim.kind claim.anchors src
    let dst ← resolve q
    install dst (.ref (← borrow src mode))
  | .construct tag args p => construct (← resolve p) tag args
  | .unary op v p =>
    let value ← liftFault (Numeric.unary op (← scalar v))
    install (← resolve p) (.scalar value)
  | .binary op a b p =>
    let value ← liftFault (Numeric.binary op (← scalar a) (← scalar b))
    install (← resolve p) (.scalar value)
  | .convert v ty p =>
    let value ← liftFault (Numeric.convert (← scalar v) ty)
    install (← resolve p) (.scalar value)
  | .store i arg => store i arg
  | .drop p _ => dropLocation (← resolve p)
  | .cleanup roots _ => scheduleCleanup (← roots.mapM localCell)
  | .proofStart _ => pure ()
  | .proofAssert site arg =>
    unless ← condition arg do throw (.assertionFailed site)
  -- A destructor suspends the instruction that triggered it. Commit the
  -- new program point only after cleanup and any staged store complete.
  if (← top).work.isEmpty then advance
  else updateTop fun f => { f with work := f.work ++ [.advance] }

def terminator (hooks : Hooks) : Term → Eval Unit
  | .goto next => jump next
  | .branch arg yes no => do
    -- Resolve a symbolic guard before storing a concrete block index.
    if ← condition arg then jump yes else jump no
  | .switchTag p targets => do
    let src ← resolve p
    let .aggregate (some tag) _ ← read src.cell | throw .invalidProjection
    let some next := targets.lookup tag | throw .invalidProjection
    jump next
  | .call target args dst next => do
    match target with
    | .direct body => startCall body args dst next
    | .callable p bodies => callClosure p bodies args dst next
    | _ =>
      if ← prepareDestination (← resolve dst) then
        unless ← flush hooks do return
      match target with
      | .intrinsic op => intrinsic hooks op args dst next
      | _ => hooks.call target args dst next
  | .ret => returnFrame hooks
  | .suspend v next active => hooks.suspend v next active
  | .completeGenerator => hooks.completeGenerator
  | .external decl => Foreign.execute decl
  | .abort => throw (.abort .sourceAbort)
  | .unreachable => throw .unreachable

def transition (hooks : Hooks) : Eval Unit := do
  let f ← top
  unless f.work.isEmpty do
    unless ← flush hooks do return
    -- Cleanup can finish a staged operation or prepare a destination
    -- for the instruction that is still waiting at the same point.
    if (← top).point != f.point then return
  if let some op := (← get).currentOp? then operation hooks op
  else if let some term := (← get).currentTerm? then terminator hooks term
  else throw .invalidPoint
  if (← get).stack.head?.any (fun g => g.id == f.id && !g.work.isEmpty) then
    let _ ← flush hooks

private def enter (args : List Value) : Eval Unit := do
  let p := (← get).program
  let f ← freshFrame p.entry .entry
  let params ← parameters f
  unless params.length == args.length do throw .badArguments
  let mut inputs := []
  for id in params, input in args do
    let c ← cell id
    -- Resolve the concrete shape before branching on symbolic scalar ranges.
    unless c.ty == input.ty && input.matchesLayout p.layouts false do throw .badArguments
    unless decide input.valid do throw .badArguments
    let value ← materialize c.allocation input
    put id value
    if let .ref r := value then
      if r.mode == .exclusive then
        inputs := (r.sequence.map (·.source) |>.getD r.cell) :: inputs
  modify fun s => { s with inputs := inputs.reverse }
  pushFrame f

def init (p : Program) (args : List Value) (world : FFI.World := {}) : Status :=
  match enter args { program := p, world } with
  | .ok (_, s) => .running s
  | .error f => .stopped (.failed ⟨p.entry, 0, 0⟩ f)

def selectTask (s : State) (id : Nat) : Except Fault State :=
  (Extensions.hooks.selectTask id s).map Prod.snd

/-- A step executes a MIR instruction or resumes an interrupted destructor queue.
An explicit choice selects the task for this step. The default order is
round-robin. The frame retains staged work when its task is suspended. -/
def step (s : State) (choice : Option Nat := none) : Status :=
  let selected := match choice with
    | none => Except.ok s
    | some id => selectTask s id
  match selected with
  | .error error => .stopped (.failed s.point error)
  | .ok current =>
    match transition Extensions.hooks current with
    | .error error => .stopped (.failed current.point error)
    | .ok (_, after) =>
      match after.result with
      | some v => .stopped (.returned v after)
      | none =>
        match Extensions.hooks.schedule none after with
        | .ok (_, next) => .running next
        | .error error => .stopped (.failed current.point error)

def run : Nat → Status → Status
  | 0, s => s
  | _ + 1, .stopped out => .stopped out
  | n + 1, .running s => run n (step s)

@[simp] theorem run_stopped (n : Nat) (out : Outcome) :
    run n (.stopped out) = .stopped out := by
  cases n <;> rfl

theorem run_add (n m : Nat) (status : Status) :
    run (n + m) status = run m (run n status) := by
  induction n generalizing status with
  | zero => rw [Nat.zero_add, run]
  | succ n ih =>
    cases status with
    | stopped => simp
    | running => rw [Nat.succ_add, run, run, ih]

def execute (p : Program) (args : List Value) (fuel : Nat) : Status :=
  run fuel (init p args)

end SomeLang.Runtime
