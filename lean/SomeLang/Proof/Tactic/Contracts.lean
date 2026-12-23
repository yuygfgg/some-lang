import SomeLang.Audit
import SomeLang.Proof.Assertion.External
import SomeLang.Proof.Result
import SomeLang.Proof.Law
import SomeLang.Proof.Tactic.Reduction
import SomeLang.Runtime.Assertion.Evaluation
import SomeLang.Runtime.Assertion.Frame
import SomeLang.Proof.Selection
import SomeLang.Source
import Lean.ScopedEnvExtension

/-!
Index theorems from the current Lean environment. A result theorem can
close a matching entry goal. Only a theorem about calls in the actual
runtime can supply a step in the middle of a program.
-/

namespace SomeLang.Proof.VCG
open Lean Meta Elab Tactic Runtime.Assertion

private inductive Key where
  | entry (kind program : Name)
  | call (source : String)
  | law
  deriving BEq, Hashable, Inhabited

private abbrev Registry := Std.HashMap Key (List Name)

private initialize contracts : SimpleScopedEnvExtension (Key × Name) Registry ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun table (key, name) =>
      let bucket := table.getD key []
      if bucket.contains name then table else table.insert key (name :: bucket)
    entryDecl? := some Prod.snd
  }

def resultGoal (type : Expr) : Bool :=
  [``Returns, ``Aborts, ``Total, ``Safe].any type.isAppOf

def externalGoal (type : Expr) : Bool :=
  [``Runtime.AssertionHoldsWith, ``Runtime.RequireHoldsWith, ``Runtime.ReachHoldsWith,
    ``Runtime.SelectedHoldsWith].any type.isAppOf

def assertionType (type : Expr) : Bool :=
  externalGoal type || [``Runtime.AssertionHoldsAt, ``Runtime.AssertionHolds,
    ``Runtime.RequireHoldsAt, ``Runtime.ReachHoldsAt, ``Runtime.SelectedHoldsAt].any type.isAppOf

/-- Expand a compiler-generated assertion label without unfolding the
program, its state, or the external quantifier. -/
def contractTarget (type : Expr) : MetaM Expr := do
  let type := type.consumeMData
  unless type.isConst do return type
  return (← unfoldDefinition? type).getD type

-- A witness contract can supply both the return and the updated
-- arguments. The program and its input must precede the witness.
private def entry? (type : Expr) : Option (Name × Name) := do
  let kind ← type.getAppFn.constName?
  let statement ← if kind == ``Exists then do
    let .lam _ _ body _ := type.appArg! | none
    let_expr And _ result := body.consumeMData | none
    let result := result.consumeMData
    guard (result.isAppOf ``Returns)
    let args := result.getAppArgs
    guard (!(args[0]!.hasLooseBVars || args[1]!.hasLooseBVars))
    pure result
  else do
    guard (resultGoal type || assertionType type)
    pure type
  let program := statement.getAppArgs[0]!.consumeMData
  -- AssertionHolds abbreviates AssertionHoldsAt for the entry body.
  let kind := if kind == ``Runtime.AssertionHolds then ``Runtime.AssertionHoldsAt else kind
  return (kind, program.constName?.getD .anonymous)

def callBuilder? (type : Expr) : Option Name :=
  if type.isAppOf ``Summary then some ``Rule.ofSummary
  else if type.isAppOf ``TerminalSummary then some ``Rule.ofTerminal
  else if type.isAppOf ``FrameSummary then some ``Rule.ofFrame
  else none

/-- A qualified source name can narrow either an entry theorem or a
summary to programs that contain the corresponding SDK function. -/
def namedContract (type : Expr) :=
  (callBuilder? type.consumeMData).isSome || assertionType type.getForallBody.consumeMData

-- An explicit theorem can certify one exported law or a conjunction of laws.
partial def lawGoal (env : Environment) (target : Expr) : Bool :=
  match_expr target.consumeMData with
  | And p q => lawGoal env p && lawGoal env q
  | _ => target.getAppFn.constName?.any (Law.exports.getState env).contains

/-- Find the program supplied as part of a type or operation argument. -/
def lawProgram? (claim : Expr) : Option Expr := do
  let owner ← claim.find? fun e =>
    e.isAppOfArity ``Law.Operation.mk 4 || e.isAppOfArity ``Law.TypeBinding.mk 3
  owner.getAppArgs[0]?

private def checkContract (name : Name) (source : Option String) : MetaM Key := do
  let info ← getConstInfo name
  unless info.isTheorem do throwError "[some_contract] requires a theorem"
  Audit.checkTheorem name
  if let some label := source then
    unless !label.isEmpty && info.levelParams.isEmpty && namedContract info.type do
      throwError "a named [some_contract] requires an assertion, Summary, FrameSummary or TerminalSummary theorem"
    return .call label
  forallTelescope (← contractTarget info.type) fun _ result => do
    let target ← contractTarget result
    if lawGoal (← getEnv) target then return .law
    let some (kind, program) := entry? target
      | throwError "expected an entry contract, a law or an assertion. Use [some_contract \"name\"] for a call summary"
    return .entry kind program

syntax (name := someContractAttr) "some_contract" (ppSpace str)? : attr

initialize registerBuiltinAttribute {
  name := `someContractAttr
  descr := "make a kernel-checked program theorem available to some_auto"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    let `(attr| some_contract $[$source:str]?) := stx | throwError "invalid some_contract"
    ensureAttrDeclIsPublic `some_contract name kind
    let key ← (checkContract name (source.map TSyntax.getString)).run'
    contracts.add (key, name) kind
}

/-- Enumerate checked summaries for the editor snapshot. Restore each
bucket from oldest to newest to retain its application order. -/
def registeredCalls (env : Environment) : Array (String × Name) := Id.run do
  let mut result := #[]
  for (key, names) in contracts.getState env do
    let .call source := key | continue
    for name in names.reverse do result := result.push (source, name)
  return result

def restoreCall (source : String) (name : Name) : CoreM Unit := do
  let key ← (checkContract name (some source)).run'
  contracts.add (key, name) .local

def registeredLaws (env : Environment) : List Name :=
  (contracts.getState env).getD .law []

def restoreLaw (name : Name) : CoreM Unit := do
  let .law ← (checkContract name none).run' | throwError "expected a law proof at {name}"
  contracts.add (.law, name) .local

-- A compiler-generated theorem may state a label rather than exposing
-- the quantifiers. Expose this single alias before reducible matching.
private def revealStatement (proof : Expr) : MetaM Expr := do
  let type ← inferType proof
  if !type.isConst then return proof
  mkExpectedTypeHint proof (← contractTarget type)

-- A source composition is one conjunction as a conclusion, but it supplies
-- separate hypotheses in a conditional goal. Keep all original parameters
-- and premises when making a projection available to the solver.
private partial def lawMembers (proof type : Expr) : List Expr :=
  match_expr type.consumeMData with
  | And p q =>
    lawMembers (mkApp3 (mkConst ``And.left) p q proof) p ++
    lawMembers (mkApp3 (mkConst ``And.right) p q proof) q
  | _ => [proof]

private def projections (proof : Expr) : MetaM (List Expr) := do
  let type ← contractTarget (← inferType proof)
  unless type.getForallBody.consumeMData.isAppOf ``And do return []
  forallTelescope type fun xs conclusion => do
    unless lawGoal (← getEnv) conclusion do return []
    (lawMembers (mkAppN proof xs) conclusion).mapM (mkLambdaFVars xs ·)

-- Separate source declarations can bind the same program under different
-- names. Match the literal program once, keeping the operation indices,
-- callback environments and foreign bindings in the statement.
private def alignLaw (graph : Expr) (proof : Expr) : MetaM Expr := do
  let type ← contractTarget (← inferType proof)
  let some original := lawProgram? type | return proof
  if original == graph then return proof
  let env ← getEnv
  let .const old [] := original | return proof
  let .const current [] := graph | return proof
  let some (.defnInfo a) := env.find? old | return proof
  let some (.defnInfo b) := env.find? current | return proof
  unless a.type.isConstOf ``Runtime.Program && a.type == b.type && a.value == b.value do
    return proof
  mkExpectedTypeHint proof (type.replace fun e => if e == original then some graph else none)

-- A law assumption has the code and its bindings as arguments. Use only
-- matching theorems and local facts. Unfolding an unrelated program to test
-- a candidate would be expensive and can start a fresh simulation.
private def solveLaws (g : MVarId) (target : Expr) (explicit : Array Expr := #[]) : TacticM Bool := do
  let env ← getEnv
  unless lawGoal env target do return false
  let names := registeredLaws env
  let saved ← Tactic.saveState
  let closed ← observing? <| withoutRecover do
    let goal ← g.change target
    let lemmas ← names.mapM fun n => do revealStatement (← mkConstWithFreshMVarLevels n)
    let mut rules := explicit.toList ++ lemmas
    let mut localRules := (← getLocalHyps).toList
    if let some graph := lawProgram? target then
      rules ← rules.mapM fun h => do alignLaw graph h
      localRules ← localRules.mapM fun h => do alignLaw graph h
    let members ← (rules ++ localRules).flatMapM fun h => do projections h
    let candidates := rules ++ members ++ [mkConst ``And.intro]
    let [] ← Meta.SolveByElim.solveByElim {
      transparency := .reducible, maxDepth := 16, exfalso := false, symm := false,
      intro := false, constructor := false
    } (candidates.map pure) (fun _ => pure localRules) [goal] | failure
    guard !(← instantiateMVars (mkMVar g)).hasMVar
  if closed.isSome then return true
  saved.restore
  return false

-- Evaluate only the expression at this dispatch. The kernel checks that
-- the value used in the equality is the result of the actual instructions.
def solveVisit (goal : MVarId) (fuel : Nat) : TacticM (List MVarId) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Runtime.Assertion.Accepted body site state choice := target
    | throwError "expected an assertion visit"
  let request := mkApp5 (mkConst ``Runtime.Assertion.valueAt) body site state choice (toExpr fuel)
  let_expr Option.some _ value := (← External.reduce request)
    | throwError "no single result for this visit within {fuel} steps. Check the start and scheduling choices"
  let value ← External.compact value
  let computed ← mkEqRefl (← mkAppM ``Option.some #[value])
  let iff := mkAppN (mkConst ``Runtime.Assertion.accepted_iff_value)
    #[body, site, toExpr fuel, state, choice, value, computed]
  let eq ← mkFreshExprSyntheticOpaqueMVar (External.boolEq value (mkConst ``Bool.true))
  goal.assign (← mkAppM ``Iff.mpr #[iff, eq])
  solve eq.mvarId! (← `(tactic| first | rfl | omega | grind | skip))

-- A library can leave a caller's continuation open. Introduce its
-- arguments, then check the actual remaining instructions. The supplied
-- state includes the world and each pending assertion.
private def resumeCaller (g : MVarId) (type : Expr) (fuel : Nat) : TacticM Unit := do
  Inspection.requireVerification
  let (_, next) ← g.introNP type.getForallArity
  next.withContext do
    let_expr Continuation body site pending s := (← next.getType).consumeMData
      | throwError "expected a caller continuation"
    let resume := mkApp5 (mkConst ``Continuation.ofScan) body site (toExpr fuel) pending s
    let [scan] ← next.apply resume | failure
    let p := mkApp (mkConst ``Runtime.State.program) s
    let w := mkApp (mkConst ``Runtime.State.world) s
    let [] ← Tactic.run scan (External.verifyScan p w false true) | failure

private def premise (g : MVarId) (fuel : Nat) : TacticM Unit := g.withContext do
  let type := (← instantiateMVars (← g.getType)).consumeMData
  if ← solveLaws g type then return
  let conclusion := type.getForallBody.consumeMData
  if conclusion.isAppOf ``Continuation then return ← resumeCaller g type fuel
  if conclusion.isAppOf ``Accepted then
    let (_, visit) ← g.introNP type.getForallArity
    let [] ← solveVisit visit fuel | failure
    return
  -- A program or a state can contain thousands of constructors. Compare
  -- closed data directly, without unfolding the execution in a solver.
  if let some (ty, lhs, rhs) := type.eq? then
    if !type.hasMVar && (ty.find? fun e => e.isConstOf ``Runtime.Program ||
        e.isConstOf ``Runtime.State || e.isConstOf ``FFI.Implementation).isSome then
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs then
        return ← g.assign (← mkEqRefl rhs)
      unless type.hasFVar do failure
  let [] ← solve g (← `(tactic| first | assumption | rfl | omega | grind | skip)) | failure

-- Source labels are constructor data emitted by the compiler. Inspect
-- only the names. Do not reduce the program or its instruction tables.
private def bodyNames (program : Expr) : MetaM (List String) := do
  let env ← getEnv
  let some src := program.find? (fun e => e.constName?.any fun n => env.contains (n ++ `sources))
    | return []
  let mut xs := mkConst (src.constName?.get! ++ `sources)
  let mut names := []
  repeat
    let_expr List.cons _ info rest := (← whnf xs) | break
    let some name := getStringValue? (← whnf (mkApp (mkConst ``Compiler.BodyInfo.name) info))
      | break
    names := name :: names
    xs := rest
  return names.reverse

-- Restore the original goal even when the final premise of a candidate
-- fails. No other candidate can inherit a partial instantiation.
def tryEntry (goal : MVarId) (target : Expr) (explicit : Array Expr) (fuel : Nat) : TacticM Bool := do
  let mut candidates := explicit
  if let some (kind, program) := entry? target then
    let table := contracts.getState (← getEnv)
    let localNames := if program.isAnonymous then [] else table.getD (.entry kind program) []
    for name in localNames ++ table.getD (.entry kind .anonymous) [] do
      candidates := candidates.push (← mkConstWithFreshMVarLevels name)
    if assertionType target && !table.isEmpty then
      for source in (← bodyNames target.getAppArgs[0]!).eraseDups do
        for name in table.getD (.call source) [] do
          if assertionType (← getConstInfo name).type.getForallBody.consumeMData then
            Inspection.requireVerification
            candidates := candidates.push (mkConst name)
  for candidate in candidates do
    if (callBuilder? (← inferType candidate)).isSome then continue
    let saved ← Tactic.saveState
    let ok ← observing? <| withoutRecover do
      -- Do not unfold an interpreter to match two different programs.
      let named ← goal.change target
      let proof ← revealStatement candidate
      let remaining ← withReducible <| named.apply proof
      for g in remaining do
        unless ← g.isAssigned do premise g fuel
      guard !(← instantiateMVars (mkMVar goal)).hasMVar
    if ok.isSome then
      trace[some_auto] "applied {candidate}"
      return true
    saved.restore
    trace[some_auto] "declined {candidate}"
  solveLaws goal target explicit

structure CallRules where
  supplied : List Expr := []
  registered : List Expr := []

def CallRules.all (rules : CallRules) : List Expr := rules.supplied ++ rules.registered

/-- Try the supplied rules first. An opaque explicit checker must not
block the registered ones. -/
def CallRules.alternatives (rules : CallRules) : List (List Expr) :=
  match rules.supplied, rules.registered with
  | [], [] => []
  | [], xs | xs, [] => [xs]
  | xs, ys => [xs, xs ++ ys, ys]

def callRules (program : Expr) (explicit : Array Expr) : TacticM CallRules := do
  let mut supplied := #[]
  for h in explicit do
    if let some build := callBuilder? (← inferType h) then
      trace[some_auto] "trying explicit call summary {h}"
      supplied := supplied.push (← mkAppM build #[h, toExpr (none : Option Nat)])
  let mut registered := #[]
  let table := contracts.getState (← getEnv)
  unless table.isEmpty do
    for (source, i) in (← bodyNames program).zipIdx do
      for name in table.getD (.call source) [] do
        trace[some_auto] "candidate {name} for {source} (body {i})"
        let some build := callBuilder? (← getConstInfo name).type.consumeMData | continue
        registered := registered.push (← mkAppM build #[mkConst name, toExpr (some i)])
  return ⟨supplied.toList, registered.toList⟩

end SomeLang.Proof.VCG
