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

mutual
  inductive Value where
    | int (ty : IntTy) (value : Int)
    | float (ty : FloatTy) (bits : Nat)
    | bool (value : Bool)
    | unit
    | aggregate (layout : Nat) (tag : Option Nat) (fields : Fields)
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

def Value.ty : Value → Ty
  | .int ty _ => .int ty
  | .float ty _ => .float ty
  | .bool _ => .bool
  | .unit => .unit
  | .aggregate id .. => .aggregate id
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

inductive AssumptionKind where
  | disjoint | target | initialized
  deriving Repr, BEq, DecidableEq, Inhabited

structure Assumption where
  kind : AssumptionKind
  anchors : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Fault where
  | abort (reason : AbortReason)
  | typeMismatch | unknownBody | unknownLocal | invalidPoint | badArguments
  | unreachable | uninitialized | occupied | moved
  | invalidLayout | invalidProjection
  | sharedConflict | exclusiveConflict | suspendedAuthority
  | moveBlockedByLoan | externalSurvivor | capacity
  | stalled | invalidIdentity | permissionInvariant | staleReference
  | assertionFailed (site : Nat)
  | foreignContract
  | falseAssumption (kind : AssumptionKind)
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
  | assumedBorrow (claims : List Assumption) (mode : RefMode) (source destination : Place)
  | assumedRead (claims : List Assumption) (take : Bool) (source destination : Place)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Op.borrowShared := Op.borrow .shared
abbrev Op.borrowExclusive := Op.borrow .exclusive

/-- The terminator is at offset `ops.length`. -/
structure Point where
  body : Nat
  block : Nat
  operation : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

end SomeLang
