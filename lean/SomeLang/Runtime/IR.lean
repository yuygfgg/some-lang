import SomeLang.FFI.Basic

/-! The runtime uses one graph for calls, generators and tasks. The
front end resolves all type arguments and supplies nominal prelude tags.
Execution, proof obligations and call contracts share these bodies. -/

namespace SomeLang.Runtime

/-- Each resource has its own layout index, including distinct generator types. -/
inductive Resource where
  | generator (body : Nat)
  | matrix (element : Ty)
  | rowView (element : Ty)
  | atomic (element : Ty)
  | shared (element : Ty)
  | claim (element : Ty)
  | task (result : Ty)
  | taskGroup
  /-- A type identity behind an indirect edge with no value constructor in
  this program. The empty layout rejects values. The resource entry keeps
  the type out of independently quantified input domains. -/
  | typeOnly
  | foreignHandle
  deriving Repr, BEq, Inhabited

structure Tags where
  optionSome : Nat
  optionNone : Nat
  resultOk : Nat
  resultErr : Nat
  parseInvalid : Nat
  layoutSourceMismatch : Nat
  layoutMismatch : Nat
  layoutIncompleteCoverage : Nat
  deriving Repr, BEq, Inhabited

inductive Intrinsic where
  | array | len | push | remove | clear | boxed | unbox
  | ffiIsNull
  | matrixFromValues | matrixRows | rowCount | columnCount | splitRows | takeRow
  | appendRows | tryRowLayout | elementMut | recombineRows
  | bitCast | parseI64 | abort | splitAt | recombineSlices
  | strided | stridedMut | stridedLen | stridedStride | stridedSelect | stridedSelectMut
  | stridedSlice | stridedSliceMut | splitStrided | lanesMut | laneCount | splitLane
  | atomicNew | atomicLoad | atomicStore | atomicExchange | atomicCompareExchange
  | atomicFetchAdd | atomicFetchSub
  | taskGroupNew | taskGroupWait | requestCancel | cancelRequested
  | sharedNew | sharedRetain | sharedTryClaim | claimMut | sharedPublish | sharedRelease
  | appendBytes
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Target where
  | direct (body : Nat)
  | callable (callee : Place) (targets : List Nat)
  | intrinsic (op : Intrinsic)
  | generatorConstructor (body : Nat)
  | generatorResume (frame : Place)
  | spawn (targets : List Nat)
  | spawnIn (targets : List Nat)
  | join
  deriving Repr, BEq, Inhabited

/-- The external symbol identifies a C binding. The callback table maps
argument positions to concrete bodies in closure tag order. -/
structure Foreign where
  symbol : String
  signature : FFI.Signature
  callbacks : List (Nat × List Nat)
  deriving Repr, BEq, Inhabited

inductive Term where
  | external (decl : Foreign)
  | goto (target : Nat)
  | branch (condition : Operand) (yes no : Nat)
  | switchTag (value : Place) (targets : List (Nat × Nat))
  | call (target : Target) (args : List Operand) (destination continuation : Nat)
  | ret
  | suspend (yielded : Operand) (continuation : Nat) (active : List Nat)
  | completeGenerator
  | abort
  | unreachable
  deriving Repr, BEq, Inhabited

structure Block where
  ops : List Op
  term : Term
  deriving Repr, BEq, Inhabited

structure Body where
  locals : List Local
  entry : Nat
  returnLocal : Nat
  blocks : List Block
  deriving Repr, BEq, Inhabited

structure Program where
  bodies : List Body
  entry : Nat
  layouts : List Layout
  destructors : List (Ty × Nat) := []
  resources : List (Nat × Resource) := []
  tags : Tags := default
  deriving Repr, BEq, Inhabited

def Program.resource? (p : Program) : Ty → Option Resource
  | .aggregate id => p.resources.lookup id
  | _ => none

end SomeLang.Runtime

namespace SomeLang

export Runtime (Program Body Block Term)

end SomeLang
