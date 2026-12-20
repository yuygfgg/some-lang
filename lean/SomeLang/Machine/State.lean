import SomeLang.Aggregate

/-!
Execution state for sequential MIR. A frame owns one slot per local.
A suspended caller keeps the call point until the callee returns.
-/

namespace SomeLang

inductive Slot where
  | dead
  | live (value : Option Value)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Slot.vacant : Slot := .live none
abbrev Slot.present (v : Value) : Slot := .live (some v)

/-- Parameter installation can precede the storage-live prologue. -/
def Slot.activate : Slot → Slot
  | .dead => .vacant
  | .live x => .live x

/-- Scope cleanup releases values but preserves slot lifetimes. -/
def Slot.clear : Slot → Slot
  | .dead => .dead
  | .live _ => .vacant

/-- A live value uses the declared layout. A partial move can leave vacant fields. -/
def Slot.fits (layouts : List Layout) (ty : Ty) (s : Slot) : Prop :=
  ∀ v, s = .present v → v.ty = ty ∧ v.valid ∧ v.matchesLayout layouts true = true

structure Frame where
  body : Nat
  block : Nat
  operation : Nat
  locals : List Slot
  deriving Repr, BEq, DecidableEq, Inhabited

def Frame.point (f : Frame) : Point := ⟨f.body, f.block, f.operation⟩

def Frame.jump (f : Frame) (block : Nat) : Frame :=
  { f with block, operation := 0 }

structure Caller where
  frame : Frame
  destination : Nat
  continuation : Nat
  writes : List Loan := []
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  frame : Frame
  stack : List Caller := []
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Outcome where
  | returned (value : Value) (updates : List Slot := [])
  | failed (point : Point) (fault : Fault)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Only a running state can consume another instruction. -/
inductive Status where
  | running (state : State)
  | stopped (outcome : Outcome)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An address relative to another frame is never a function input. -/
def Value.isLocalRef : Value → Bool
  | .borrowed .. => true
  | _ => false

namespace Machine

/-- A callee owns the cells supplied through exclusive parameters until
return. A move or last use of a holder does not discard its backing cell. -/
def stageArgs (layouts : List Layout) (base : Nat) :
    List Value → List Value × List Value
  | [] => ([], [])
  | .unique v :: args =>
    let (params, roots) := stageArgs layouts (base + 1) args
    let region := Region.ofTy layouts ⟨base, []⟩ v.ty
    (.borrowed v.ty ⟨region, .exclusive, []⟩ :: params, v :: roots)
  | .uniqueSlice element fields :: args =>
    let (params, roots) := stageArgs layouts (base + 1) args
    let region := Region.slice ⟨base, []⟩ 0 fields.length
    (.borrowed element ⟨region, .exclusive, []⟩ :: params, .buffer element fields :: roots)
  | v :: args =>
    let (params, roots) := stageArgs layouts base args
    (v :: params, roots)

def prepareArgs (layouts : List Layout) (body : Body) (args : List Value) : List Value :=
  let (params, roots) := stageArgs layouts body.locals.length args
  params ++ roots

/-- Bind arguments to parameter slots in declaration order. -/
def bindArgs : List Local → List Value → Except Fault (List Slot)
  | [], [] => .ok []
  | [], _ :: _ => .error .badArguments
  | decl :: rest, args => do
    match decl.role.isParameter, args with
    | true, [] => throw .badArguments
    | true, v :: vs =>
      if v.ty = decl.ty then return .present v :: (← bindArgs rest vs)
      else throw .typeMismatch
    | _, _ => return .dead :: (← bindArgs rest args)

def enter (id : Nat) (body : Body) (args : List Value)
    (layouts : List Layout := []) (allowVacant := false) : Except Fault Frame := do
  if args.any (·.isLocalRef) then throw .badArguments
  unless args.all (·.matchesLayout layouts allowVacant) do throw .invalidLayout
  let locals ← bindArgs body.executionLocals (prepareArgs layouts body args)
  return ⟨id, body.entry, 0, locals⟩

/-- Separate argument shape checks from parameter installation. -/
theorem enter_eq {id : Nat} {body : Body} {args : List Value} {layouts : List Layout}
    {allowVacant : Bool} {locals : List Slot}
    (closed : ∀ v ∈ args, v.isLocalRef = false)
    (shape : ∀ v ∈ args, v.matchesLayout layouts allowVacant = true)
    (slots : bindArgs body.executionLocals (prepareArgs layouts body args) = .ok locals) :
    enter id body args layouts allowVacant = .ok ⟨id, body.entry, 0, locals⟩ := by
  have hclosed : args.any (·.isLocalRef) = false := by simpa using closed
  have hshape : args.all (·.matchesLayout layouts allowVacant) = true :=
    List.all_eq_true.mpr shape
  simp [enter, hclosed, hshape, slots]
  rfl

end Machine

/-- Start at a selected function. Invalid input stops at the function entry. -/
def init (p : Program) (entry : Nat) (args : List Value) : Status :=
  match p.bodies[entry]? with
  | none => .stopped (.failed ⟨entry, 0, 0⟩ .unknownBody)
  | some body =>
    let point : Point := ⟨entry, body.entry, 0⟩
    if args.all (fun v => decide v.valid) then
      match Machine.enter entry body args p.layouts with
      | .ok frame => .running { frame }
      | .error e => .stopped (.failed point e)
    else .stopped (.failed point .badArguments)

/-- Separate validation of symbolic inputs from reduction of the MIR prologue. -/
theorem init_eq_running {p : Program} {entry : Nat} {args : List Value}
    {body : Body} {frame : Frame} (hbody : p.bodies[entry]? = some body)
    (valid : ∀ v ∈ args, v.valid) (henter : Machine.enter entry body args p.layouts = .ok frame) :
    init p entry args = .running { frame } := by
  have h : args.all (fun v => decide v.valid) = true := by
    exact List.all_eq_true.mpr fun v hv => decide_eq_true (valid v hv)
  simp only [init, hbody, h, henter, ↓reduceIte]

end SomeLang
