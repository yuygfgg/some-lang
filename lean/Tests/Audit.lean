import Examples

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

-- Check transitive dependencies. This rejects sorry, custom axioms and
-- compiler-assisted proofs, even when a dependency uses one indirectly.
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

open SomeLang SomeLang.Proof SomeLang.Examples.Count

#check_mir_proof count_correct :
  ∀ n : Int, IntTy.i64.inRange n → Returns count [.int .i64 n] (.int .i64 (max n 0))

open SomeLang.Examples.Contracts

#check_mir_proof Ascii.lower_correct :
  ∀ x : Int, IntTy.u8.inRange x → ∀ layouts : List Layout,
    Returns {Ascii.lower with layouts} [.int .u8 x] (.int .u8 (Ascii.toLower x))

#check_mir_proof Bytes.equalBytes_correct :
  ∀ xs ys : List UInt8, IntTy.usize.inRange xs.length →
    IntTy.usize.inRange ys.length → ∀ layouts : List Layout,
    Returns {Bytes.equalBytes with layouts} [.bytes xs, .bytes ys] (.bool (Bytes.sameBytes xs ys))

open SomeLang.Examples.Contracts.Algorithm.Sort

#check_mir_proof order_correct :
  ∀ xs : List UInt8, IntTy.usize.inRange xs.length →
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes (xs.mergeSort (fun a b => decide (a ≤ b)))))]
