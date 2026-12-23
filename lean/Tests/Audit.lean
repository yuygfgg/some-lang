import Examples
import SomeLang.Std.Algorithm.Auto.sort_by
import SomeLang.Std.Algorithm.Auto.stable_sort_by

open Lean

-- Count only named contracts. The kernel also generates auxiliary theorems.
private def contract (decl : ConstantInfo) : Bool :=
  let conclusion := decl.type.getForallBody.consumeMData
  let direct := [`SomeLang.Proof.Returns, `SomeLang.Proof.Aborts,
    `SomeLang.Proof.Total, `SomeLang.Proof.Safe].any conclusion.isAppOf
  let witness := match conclusion with
    | .app fn (.lam _ _ body _) =>
      fn.isAppOf ``Exists && body.isAppOf ``And && body.appArg!.isAppOf `SomeLang.Proof.Returns
    | _ => false
  !decl.name.isInternal && (direct || witness)

-- Check transitive dependencies under the current native decision policy.
run_cmd do
  let env ← getEnv
  let mut examples : Nat := 0
  let mut contracts : Nat := 0
  let mut declarations : Nat := 0
  for (name, decl) in env.constants do
    unless decl.isTheorem do continue
    let some i := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[i]!
    unless (`SomeLang).isPrefixOf moduleName || (`Examples).isPrefixOf moduleName do continue
    Elab.Command.liftCoreM <| SomeLang.Audit.checkTheorem name
    declarations := declarations + 1
    unless contract decl do continue
    if (`SomeLang.Examples.Contracts).isPrefixOf name then
      contracts := contracts + 1
    else if (`SomeLang.Examples).isPrefixOf name then
      examples := examples + 1
  if examples == 0 then throwError "no example proofs found"
  if contracts == 0 then throwError "no example contracts for library functions found"
  logInfo m!"Checked {declarations} theorem declarations. Public MIR contracts for library functions = {contracts}, for other examples = {examples}."

open SomeLang SomeLang.Proof

#check_mir_proof SomeLang.Examples.Manual.keep_correct :
  ∀ n : Int, IntTy.i64.inRange n →
    Returns SomeLang.Examples.Manual.keep [.int .i64 n] (.int .i64 n)

#check_mir_proof SomeLang.Examples.Count.count_correct :
  ∀ n : Int, IntTy.i64.inRange n →
    Returns SomeLang.Examples.Count.count [.int .i64 n] (.int .i64 (max n 0))

#check_mir_proof SomeLang.Examples.Count.drain_nonnegative :
  ∀ n : Int, IntTy.i64.inRange n → 0 ≤ n →
    Returns SomeLang.Examples.Count.drain [.int .i64 n] (.int .i64 0)

#check_mir_proof SomeLang.Examples.Count.Marked.all_inputs :
  Runtime.AssertionHolds SomeLang.Examples.Count.checkedCount 0

open SomeLang.Examples.Contracts

#check_mir_proof Ascii.lower_correct :
  ∀ x : Int, IntTy.u8.inRange x → Returns Ascii.lower [.int .u8 x] (.int .u8 (Ascii.toLower x))

#check_mir_proof Bytes.equalBytes_correct :
  ∀ (xs ys : List UInt8) (fuel : Nat), Bytes.checkedEqual xs ys fuel = true →
    Returns Bytes.equalBytes [.bytes xs, .bytes ys] (.bool (Bytes.sameBytes xs ys))

open SomeLang.Examples.Contracts.Algorithm

#check_mir_proof Sort.pairFrames_valid : Pair.Frames.Valid Sort.pairFrames
#check_mir_proof StableSort.pairFrames_valid : Pair.Frames.Valid StableSort.pairFrames
#check_mir_proof pair_ordered : Runtime.AssertionHolds Sort.anyPair 0
#check_mir_proof last_at_least_first : Runtime.AssertionHolds checkLast 0
#check_mir_proof StableSort.pair_stable : Runtime.AssertionHolds StableSort.taggedPair 0

#check_mir_proof Sort.depthLimit_correct :
  ∀ n : Int, IntTy.usize.inRange n →
    Returns Sort.depthLimit [.int .usize n] (.int .usize (2 * n.toNat.log2))

#check_mir_proof Sort.Model.ipnsort_correct :
  ∀ (kind : Sort.Model.PartitionKind) (xs : List UInt8),
    Sort.Model.ipnsort kind xs = Sort.sorted xs

#check_mir_proof Sort.checked_order_sound :
  ∀ (xs : List UInt8) (fuel : Nat), Sort.checked_order xs fuel = true →
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (· ≤ ·)) ∧
      Returns Sort.order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
        [.present (.buffer (.int .u8) (.bytes ys))]

#check_mir_proof Sort.Move.checked_order_sound :
  ∀ (xs : List UInt8) (fuel : Nat), Sort.Move.checked_order xs fuel = true →
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (· ≤ ·)) ∧
      Returns Sort.Move.order [Sort.Move.arrayValue xs] (Sort.Move.arrayValue ys)

open SomeLang.Std.Algorithm

#check_mir_proof StableSort.nodePower_correct :
  ∀ lo mid hi n : Int, IntTy.usize.inRange n → (0 ≤ lo ∧ lo < mid ∧ mid < hi ∧ hi ≤ n) →
    Returns StableSort.nodePower [.int .usize lo, .int .usize mid, .int .usize hi, .int .usize n]
      (.int .usize (StableSort.firstDifference n (lo + mid) (mid + hi)))

#check_mir_proof StableSort.powerSort_correct :
  ∀ {α : Type} (f : α → Nat) (xs : List α),
    OrderedBy f (StableSort.powerSort f xs) ∧ Preserves f xs (StableSort.powerSort f xs)

#check_mir_proof StableSort.checked_order_sound :
  ∀ (xs : List UInt8) (fuel : Nat), StableSort.checked_order xs fuel = true →
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (fun a b => a.toNat / 16 ≤ b.toNat / 16) ∧
      (∀ k, ys.filter (fun a => a.toNat / 16 == k) = xs.filter (fun a => a.toNat / 16 == k)) ∧
      OriginalIndices StableSort.key xs ys) ∧
      Returns StableSort.order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
        [.present (.buffer (.int .u8) (.bytes ys))]

#check_mir_proof sort_by_checked :
  Runtime.Assertion.Summary (checkSort integerKey false 2048 depthLimitChunk) (Effect integerKey false)

#check_mir_proof stable_sort_by_checked :
  Runtime.Assertion.Summary (checkSort integerKey true 4096 nodePowerChunk) (Effect integerKey true)
