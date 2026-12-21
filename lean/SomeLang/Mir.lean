import SomeLang.Float

/-!
Finalized, non-SSA MIR for scalars, inline data and borrowed views. Local
indices belong to a body. Each concrete aggregate type has a program-wide layout.
-/

namespace SomeLang

inductive IntTy where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | usize
  deriving Repr, BEq, DecidableEq, Inhabited

inductive NumTy where
  | int (ty : IntTy)
  | float (ty : FloatTy)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Ty where
  | int (ty : IntTy)
  | float (ty : FloatTy)
  | bool
  | unit
  | never
  | aggregate (layout : Nat)
  | buffer (element : Ty)
  | array (element : Ty)
  | boxed (target : Ty)
  | shared (target : Ty)
  | sharedSlice (element : Ty)
  | exclusive (target : Ty)
  | exclusiveSlice (element : Ty)
  deriving Repr, BEq, DecidableEq, Inhabited

def NumTy.toTy : NumTy → Ty
  | .int t => .int t
  | .float t => .float t

def Ty.num? : Ty → Option NumTy
  | .int t => some (.int t)
  | .float t => some (.float t)
  | _ => none

def Ty.isShared : Ty → Bool
  | .shared _ | .sharedSlice _ => true
  | _ => false

def Ty.isExclusive : Ty → Bool
  | .exclusive _ | .exclusiveSlice _ => true
  | _ => false

def Ty.isRef (ty : Ty) : Bool := ty.isShared || ty.isExclusive

/-- Dynamic sequence storage is private to a callee. -/
def Ty.isInternal : Ty → Bool
  | .buffer _ => true
  | _ => false

def Ty.isHandle : Ty → Bool
  | .array _ | .boxed _ => true
  | _ => false

inductive RefMode where
  | shared | exclusive
  deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq

def RefMode.ty (mode : RefMode) (target : Ty) (slice : Bool) : Ty :=
  match mode, slice with
  | .shared, false => .shared target
  | .shared, true => .sharedSlice target
  | .exclusive, false => .exclusive target
  | .exclusive, true => .exclusiveSlice target

/-- Nominal identities come from the compiler. Members follow declaration order. -/
inductive Layout where
  | tuple (fields : List Ty)
  | inlineArray (element : Ty) (length : Nat)
  | record (definition : Nat) (fields : List (Nat × Ty))
  | enumTy (definition : Nat) (variants : List (Nat × List Ty))
  | callable (environments : List (List Ty))
  deriving Repr, BEq, DecidableEq, Inhabited

def Layout.fieldTypes : Layout → List Ty
  | .tuple fields => fields
  | .inlineArray element _ => [element]
  | .record _ fields => fields.map Prod.snd
  | .enumTy _ variants => variants.flatMap Prod.snd
  | .callable environments => environments.flatten

def Layout.slicePair? : Layout → Option Ty
  | .tuple [.exclusiveSlice a, .exclusiveSlice b] => if a = b then some a else none
  | _ => none

/-- Skip aggregates whose declarations cannot contain a direct loan.
Without layout information every aggregate is a candidate. -/
def Ty.mayHoldLoan (layouts : List Layout) : Ty → Bool
  | .aggregate id => layouts[id]?.all (·.fieldTypes.any Ty.isRef)
  | ty => ty.isRef

def Ty.mayHoldExclusive (layouts : List Layout) : Ty → Bool
  | .aggregate id => layouts[id]?.all (·.fieldTypes.any Ty.isExclusive)
  | ty => ty.isExclusive

/-- A resolved address records actual field positions and element indices
relative to an owning slot in the current frame. -/
structure Address where
  base : Nat
  path : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq

/-- A whole array and a slice both permit delegation of disjoint elements. -/
inductive Region where
  | cell (address : Address)
  | array (address : Address)
  | slice (address : Address) (start length : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited, ReflBEq, LawfulBEq

def Region.isSlice : Region → Bool
  | .slice .. => true
  | _ => false

def Region.address : Region → Address
  | .cell addr | .array addr | .slice addr .. => addr

def Region.ofTy (layouts : List Layout) (addr : Address) : Ty → Region
  | .array _ => .array addr
  | .aggregate id =>
    match layouts[id]? with
    | some (.inlineArray ..) => .array addr
    | _ => .cell addr
  | _ => .cell addr

/-- Keep the nearest parent first. Each descendant retains all ancestors,
even after the original holder goes out of scope. -/
structure Loan where
  region : Region
  mode : RefMode
  parents : List (Region × RefMode) := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Loan.chain (loan : Loan) : List (Region × RefMode) :=
  (loan.region, loan.mode) :: loan.parents

mutual
  inductive Value where
    | int (ty : IntTy) (value : Int)
    | float (ty : FloatTy) (bits : Nat)
    | bool (value : Bool)
    | unit
    | aggregate (layout : Nat) (tag : Option Nat) (fields : Fields)
    | borrowed (target : Ty) (loan : Loan)
    | frozen (value : Value)
    | frozenSlice (element : Ty) (fields : Fields)
    | unique (value : Value)
    | uniqueSlice (element : Ty) (fields : Fields)
    | buffer (element : Ty) (fields : Fields)
    | array (element : Ty) (capacity : Nat) (fields : Fields)
    | boxed (target : Ty) (fields : Fields)
    deriving Repr, BEq, DecidableEq, Inhabited

  /-- Moving a field leaves its position vacant. The other positions stay fixed. -/
  inductive Fields where
    | nil
    | vacant (rest : Fields)
    | present (value : Value) (rest : Fields)
    deriving Repr, BEq, DecidableEq, Inhabited
end

abbrev Value.shared (ty : Ty) (address : Address) : Value :=
  .borrowed ty ⟨.cell address, .shared, []⟩

abbrev Value.sharedSlice (element : Ty) (address : Address) (start length : Nat) : Value :=
  .borrowed element ⟨.slice address start length, .shared, []⟩

def Value.ty : Value → Ty
  | .int ty _ => .int ty
  | .float ty _ => .float ty
  | .bool _ => .bool
  | .unit => .unit
  | .aggregate id .. => .aggregate id
  | .borrowed target loan => loan.mode.ty target loan.region.isSlice
  | .frozen value => .shared value.ty
  | .frozenSlice element _ => .sharedSlice element
  | .unique value => .exclusive value.ty
  | .uniqueSlice element _ => .exclusiveSlice element
  | .buffer element _ => .buffer element
  | .array element .. => .array element
  | .boxed target _ => .boxed target

inductive Projection where
  | field (id : Nat)
  | tupleField (index : Nat)
  | variantPayload (variant index : Nat)
  | index (slot : Nat)
  | indexCursor (slot : Nat)
  | dereference
  | subslice (start stop : Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Place where
  base : Nat
  projections : List Projection := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Place.isView (p : Place) : Bool :=
  p.projections.any fun
    | .dereference | .subslice .. => true
    | _ => false

instance : Coe Nat Place := ⟨fun base => { base }⟩
instance (n : Nat) : OfNat Place n := ⟨{ base := n }⟩

inductive UnaryOp where
  | not | bitNot | neg | plus
  deriving Repr, BEq, DecidableEq, Inhabited

inductive BinaryOp where
  | add | sub | mul | div | remainder
  | bitAnd | bitXor | bitOr | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AbortReason where
  | sourceAbort | arithmeticOverflow | divisionByZero | invalidShift
  | conversionFailure | boundsFailure | allocationFailure | proofAssertion
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Fault where
  | abort (reason : AbortReason)
  | typeMismatch | unknownBody | unknownLocal | invalidPoint | badArguments
  | unreachable | uninitialized | stale | occupied | moved
  | invalidLayout | invalidProjection
  | sharedConflict | exclusiveConflict | suspendedAuthority
  | moveBlockedByLoan | externalSurvivor | unrestored | capacity
  | stalled | invalidIdentity | permissionInvariant | staleReference
  | assertionFailed (site : Nat)
  | foreignContract
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LocalRole where
  | parameter | binding | temporary | returnValue
  | vacantParameter (errTag : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def LocalRole.isParameter : LocalRole → Bool
  | .parameter | .vacantParameter _ => true
  | _ => false

structure Local where
  ty : Ty
  role : LocalRole
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Operand where
  | local (slot : Nat)
  | constant (value : Value)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CleanupReason where
  | scopeExit | assignmentOverwrite | explicitDrop | «break» | «continue»
  | «return» | errorReturn | temporary | lastUse
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Op where
  | storageLive (slot : Nat)
  | storageDead (slot : Nat)
  | checkPlace (place : Place)
  | constant (value : Value) (destination : Place)
  | copy (source destination : Place)
  | move (source destination : Place)
  | borrow (mode : RefMode) (source destination : Place)
  | construct (tag : Option Nat) (fields : List Operand) (destination : Place)
  | unary (op : UnaryOp) (argument : Operand) (destination : Place)
  | binary (op : BinaryOp) (left right : Operand) (destination : Place)
  | convert (argument : Operand) (target : NumTy) (destination : Place)
  | store (destination : Nat) (incoming : Operand)
  | drop (target : Place) (reason : CleanupReason)
  | cleanup (roots : List Nat) (reason : CleanupReason)
  | proofStart (site : Nat)
  | proofAssert (site : Nat) (condition : Operand)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Op.borrowShared := Op.borrow .shared
abbrev Op.borrowExclusive := Op.borrow .exclusive

inductive Intrinsic where
  | array
  | push (array item : Operand)
  | remove (array index : Operand)
  | clear (array : Operand)
  | boxed (arg : Operand)
  | unbox (arg : Operand)
  | splitAt (whole boundary : Operand)
  | parseI64 (arg : Operand) (okTag errTag invalidTag : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Term where
  | goto (target : Nat)
  | branch (condition : Operand) (yes no : Nat)
  | switchTag (value : Place) (targets : List (Nat × Nat))
  | call (body : Nat) (args : List Operand) (destination continuation : Nat)
  | invoke (callee : Place) (targets : List Nat) (args : List Operand) (destination continuation : Nat)
  | bitCast (arg : Operand) (target : NumTy) (destination continuation : Nat)
  | len (arg : Operand) (destination continuation : Nat)
  | intrinsic (op : Intrinsic) (destination continuation : Nat)
  | ret
  | abort
  | unreachable
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Intraprocedural edges include the continuation of a call. -/
def Term.successors : Term → List Nat
  | .goto b => [b]
  | .branch _ yes no => [yes, no]
  | .switchTag _ targets => targets.map Prod.snd
  | .call _ _ _ b | .invoke _ _ _ _ b | .bitCast _ _ _ b | .len _ _ b | .intrinsic _ _ b => [b]
  | .ret | .abort | .unreachable => []

/-- Possible direct call targets in the order of the callable's tags. -/
def Term.callees : Term → List Nat
  | .call id .. => [id]
  | .invoke _ targets .. => targets
  | _ => []

structure Block where
  ops : List Op
  term : Term
  deriving Repr, BEq, DecidableEq, Inhabited

structure Body where
  locals : List Local
  entry : Nat
  returnLocal : Nat
  blocks : List Block
  deriving Repr, BEq, DecidableEq, Inhabited

def Body.hasRefs (b : Body) (layouts : List Layout := []) : Bool :=
  b.locals.any (·.ty.mayHoldLoan layouts)

def Body.hasExclusive (b : Body) (layouts : List Layout := []) : Bool :=
  b.locals.any (·.ty.mayHoldExclusive layouts)

/-- A slice can be the only path to a handle. A frame with scalar data
does not depend on the layouts of unrelated functions in its caller. -/
def Body.hasHandles (b : Body) (layouts : List Layout) : Bool :=
  let data := b.locals.map fun decl => match decl.ty with
    | .buffer t | .exclusive t | .exclusiveSlice t | .shared t | .sharedSlice t => t
    | t => t
  data.any Ty.isHandle ||
    (data.any (fun t => t matches .aggregate _) && layouts.any (·.fieldTypes.any Ty.isHandle))

/-- Backing cells keep each exclusive parameter's return obligation. -/
def Body.backingLocals (b : Body) : List Local :=
  b.locals.filterMap fun d =>
    if d.role.isParameter then
      match d.ty with
      | .exclusive target => some ⟨target, d.role⟩
      | .exclusiveSlice element => some ⟨.buffer element, d.role⟩
      | _ => none
    else none

/-- Append backing slots in parameter order. MIR instructions cannot
name these slots directly. -/
def Body.executionLocals (b : Body) : List Local := b.locals ++ b.backingLocals

/-- Local operations use declarations only. Leave control flow to transition. -/
def Body.forExecution (b : Body) : Body := { b with locals := b.executionLocals, blocks := [] }

structure Program where
  bodies : List Body
  entry : Nat
  layouts : List Layout := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The terminator is at offset `ops.length`. -/
structure Point where
  body : Nat
  block : Nat
  operation : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

end SomeLang
