import Lean
import SomeLang.Runtime.State

/-!
A reduced runtime state can retain projections of every previous state.
If alternative branches share this prefix, the kernel can replay it many times.
These continuations force the concrete parts of a state in one reduction.
The result is only a candidate. Use it only after kernel conversion.
-/

namespace SomeLang.Proof

/-- Propose a new value for an integer slot at a checkpoint. The caller
still has to prove that execution reaches the entire proposed state. -/
def Checkpoint.setInt (s : Runtime.State) (slot : Nat) (ty : IntTy) (x : Int) : Runtime.State := Id.run do
  let some frame := s.stack.head? | return s
  let some id := frame.locals[slot]? | return s
  let some c := s.cells.get? id | return s
  return { s with cells := s.cells.insert id { c with value := some (.scalar (.int ty x)) } }

namespace External
open Lean Meta SomeLang.Runtime
open NatIndex (Force)

namespace Snapshot

-- The kernel must unfold these definitions, including the continuation
-- passed to the quotient eliminator in NatIndex.snapshot.
set_option linter.defProp false
variable {α : Type} {β : Prop}

private def number : Force Nat β
  | 0, k => k 0
  | n + 1, k => k n.succ

private def flag : Force Bool β
  | true, k => k true
  | false, k => k false

private def integer : Force Int β
  | .ofNat n, k => number n fun v => k (.ofNat v)
  | .negSucc n, k => number n fun v => k (.negSucc v)

private def optional (f : Force α β) : Force (Option α) β
  | none, k => k none
  | some a, k => f a fun x => k (some x)

private def list (f : Force α β) : Force (List α) β
  | [], k => k []
  | a :: as, k => f a fun x => list f as fun xs => k (x :: xs)

private def array (f : Force α β) (xs : Array α) (k : Array α → β) : β :=
  list f xs.toList fun ys => k ⟨ys⟩

private def byte (x : UInt8) (k : UInt8 → β) : β :=
  number x.toNat fun n => k n.toUInt8

private def ty : Force Ty β
  | .int t, k => k (.int t)
  | .float t, k => k (.float t)
  | .bool, k => k .bool
  | .unit, k => k .unit
  | .never, k => k .never
  | .aggregate n, k => number n fun i => k (.aggregate i)
  | .buffer t, k => ty t fun t => k (.buffer t)
  | .array t, k => ty t fun t => k (.array t)
  | .boxed t, k => ty t fun t => k (.boxed t)
  | .shared t, k => ty t fun t => k (.shared t)
  | .exclusive t, k => ty t fun t => k (.exclusive t)
  | .sharedSlice t, k => ty t fun t => k (.sharedSlice t)
  | .exclusiveSlice t, k => ty t fun t => k (.exclusiveSlice t)

-- A symbolic input or comparison has no concrete sign or truth value.
-- Keep its expression and force the surrounding cell and allocation.
private def scalar (symbolic : Bool) : Force Value β
  | .int t n, k => if symbolic then k (.int t n) else integer n fun x => k (.int t x)
  | .float t n, k => number n fun x => k (.float t x)
  | .bool b, k => if symbolic then k (.bool b) else flag b fun v => k (.bool v)
  | .unit, k => k .unit
  | v, k => k v

private def mode : Force RefMode β
  | .shared, k => k .shared
  | .exclusive, k => k .exclusive

private def sequence (s : Sequence) (k : Sequence → β) : β :=
  number s.allocation fun a => number s.source fun src =>
  array number s.elements fun xs => number s.start fun i => number s.length fun n =>
  ty s.element fun t => number s.descriptor fun d =>
  number s.stride fun step => optional number s.lanes fun lanes =>
  k ⟨a, src, xs, i, n, t, d, step, lanes⟩

private def reference (r : Reference) (k : Reference → β) : β :=
  number r.cell fun id => number r.allocation fun a => mode r.mode fun m =>
  list number r.authority fun auth => number r.holder fun h =>
  optional sequence r.sequence fun view => k ⟨id, a, m, auth, h, view⟩

private def datum (symbolic : Bool) : Force Datum β
  | .scalar v, k => scalar symbolic v fun x => k (.scalar x)
  | .pointer id, k => number id fun n => k (.pointer n)
  | .aggregate tag fields, k =>
    optional number tag fun t => list number fields fun xs => k (.aggregate t xs)
  | .array alloc descr capacity xs, k =>
    number alloc fun a => number descr fun d => number capacity fun c =>
    array number xs fun ys => k (.array a d c ys)
  | .boxed id, k => number id fun n => k (.boxed n)
  | .ref r, k => reference r fun v => k (.ref v)
  | .handle kind id, k => number id fun n => k (.handle kind n)

private def cell (symbolic : Bool) (c : Cell) (k : Cell → β) : β :=
  number c.allocation fun a => ty c.ty fun t => flag c.live fun live =>
  optional (datum symbolic) c.value fun v => k ⟨a, t, live, v⟩

-- A different insertion order can give a different tree shape. The
-- conversion check below rejects such a candidate.
private def members (m : Std.TreeSet Nat) (k : Std.TreeSet Nat → β) : β :=
  list number m.toList fun xs => k (Std.TreeSet.ofList xs)

private def grant (g : Grant) (k : Grant → β) : β :=
  number g.id fun id => mode g.mode fun m =>
  list number g.target fun t => list number g.addresses fun a =>
  list number g.parents fun p => list number g.holders fun h =>
  flag g.sequence fun s => flag g.captures fun c => k ⟨id, m, t, a, p, h, s, c⟩

private def literal : Force (Array UInt8 × Sequence) β
  | (bytes, view), k => array byte bytes fun xs => sequence view fun v => k (xs, v)

mutual
  private def data : Force FFI.Data β
    | .unit, k => k .unit
    | .callback, k => k .callback
    | .bool b, k => flag b fun x => k (.bool x)
    | .int n, k => integer n fun x => k (.int x)
    | .float n, k => number n fun x => k (.float x)
    | .handle n, k => number n fun x => k (.handle x)
    | .bytes bs, k => list byte bs fun xs => k (.bytes xs)
    | .record fs, k => dataList fs fun xs => k (.record xs)
    | .array es, k => dataList es fun xs => k (.array xs)
    | .slice es, k => dataList es fun xs => k (.slice xs)

  private def dataList : Force (List FFI.Data) β
    | [], k => k []
    | a :: as, k => data a fun x => dataList as fun xs => k (x :: xs)
end

private def record : Force FFI.Record β
  | ⟨symbol, args, result⟩, k =>
    list data args fun xs => data result fun v => k ⟨symbol, xs, v⟩

private def resume : Force Resume β
  | .entry, k => k .entry
  | .caller dst next, k => number dst fun d => number next fun n => k (.caller d n)
  | .callback, k => k .callback
  | .cleanup id, k => number id fun i => k (.cleanup i)
  | .generator id dst next, k =>
    number id fun i => number dst fun d => number next fun n => k (.generator i d n)
  | .task id, k => number id fun i => k (.task i)

private def frame (f : Frame) (k : Frame → β) : β :=
  number f.id fun id => number f.body fun body =>
  number f.block fun block => number f.operation fun op =>
  array number f.locals fun locals => resume f.resume fun ret =>
  list (fun x emit => emit x) f.work fun work => list data f.replies fun replies =>
  k ⟨id, body, block, op, locals, ret, work, replies⟩

private inductive Candidate : Prop where
  | state (s : Runtime.State)

private def build (symbolic : Bool) (p : Runtime.Program) (w : FFI.World) (s : Runtime.State) : Candidate :=
  number s.world.cursor fun cursor => list record s.world.history fun history =>
  NatIndex.snapshot (cell symbolic) s.cells fun cells =>
  NatIndex.snapshot members s.allocations fun allocations =>
  list frame s.stack fun stack => list literal s.byteConstants fun byteConstants =>
  list grant s.loans fun loans =>
  number s.nextCell fun nextCell => number s.nextAllocation fun nextAllocation =>
  number s.nextActivation fun nextActivation => number s.nextHolder fun nextHolder =>
  number s.nextLoan fun nextLoan => optional (datum symbolic) s.result fun result =>
  list number s.inputs fun inputs =>
  Extra.casesOn s.extra fun nextHandle generators matrices views atomics packages
    current tasks ready groups outstanding =>
  let extra := { nextHandle, generators, matrices, views, atomics, packages, current, tasks,
                 ready, groups, outstanding : Extra }
  .state { program := p, world := { w with cursor, history }, cells, allocations, stack,
           byteConstants, loans, nextCell, nextAllocation, nextActivation, nextHolder,
           nextLoan, extra, result, inputs }

private def reify? (env : Environment) (ctx : LocalContext) (reify s : Expr) : Option Expr := do
  let .ok out := Kernel.whnf env ctx (mkApp reify s) | none
  let_expr Candidate.state candidate := out | none
  let candidate := ShareCommon.shareCommon candidate
  let .ok true := Kernel.isDefEq env ctx candidate s | none
  return candidate

/-- Keep symbolic cell values while removing the execution prefix from a
loop header. Every iteration must compare against this same state. -/
def checkpoint? (p w s : Expr) : MetaM (Option Expr) := do
  let reify := mkApp3 (mkConst ``build) (toExpr true) p w
  return reify? (← getEnv) (← getLCtx) reify s

open Elab Term in
/-- Store an evaluated checkpoint in a library definition. The extracted
state must be definitionally equal to the complete proposed state. The
call theorem still has to prove that the runtime reaches the checkpoint. -/
elab "mir_checkpoint " program:term:arg state:term:arg : term => do
  let p ← Term.elabTermEnsuringType program (mkConst ``Runtime.Program)
  let s ← Term.elabTermEnsuringType state (mkConst ``Runtime.State)
  Term.synthesizeSyntheticMVarsNoPostponing
  let reify := mkApp3 (mkConst ``build) (toExpr false) (← instantiateMVars p) (mkConst ``FFI.World.empty)
  let some result := reify? (← getEnv) (← getLCtx) reify (← instantiateMVars s)
    | throwError "expected a concrete checkpoint for the given program in the default foreign world"
  return result

/-- A continuation can contain the caller's state and the callee's
state. Replace only complete states, never the projections inside a state.
The kernel must confirm every replacement in the current context. -/
def compact (p w scan : Expr) (symbolic : Bool) : MetaM Expr := do
  let size ← scan.numObjs
  -- Symbolic guards share their store across several reductions. Concrete
  -- external calls usually benefit only from a longer shared prefix.
  let threshold := if symbolic then 4096 else 8192
  if size < threshold then return scan
  let fields := (← getConstInfoCtor ``Runtime.State.mk).numFields
  let env ← getEnv
  let ctx ← getLCtx
  let reify := mkApp3 (mkConst ``build) (toExpr symbolic) p w
  let states ← IO.mkRef ({} : Std.HashMap Expr Expr)
  scan.forEach' fun s => do
    unless s.isAppOfArity ``Runtime.State.mk fields && !s.hasLooseBVars do return true
    let some candidate := reify? env ctx reify s | return false
    states.modify (·.insert s candidate)
    return false
  let table ← states.get
  if table.isEmpty then return scan
  let smaller := ShareCommon.shareCommon (scan.replace (table[·]?))
  return if (← smaller.numObjs) < size then smaller else scan

end Snapshot
end External
end SomeLang.Proof
