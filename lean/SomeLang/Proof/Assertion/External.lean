import Lean
import SomeLang.Runtime.Assertion.Cycle
import SomeLang.Numeric.Lemmas
import SomeLang.Proof.Assertion.Snapshot
import SomeLang.Proof.Inspection

/-!
Prove the runtime scan for an arbitrary external environment. Reducing
a concrete prefix in the kernel avoids expanding the heap into a tactic
goal. At a symbolic branch keep the continuation and check both sides.
Every split constructs an ordinary proof term for the original equation.
-/

namespace SomeLang.Proof.External
open Lean Elab Meta Tactic Runtime.Assertion

-- The reduced machine states in a scan share their prefixes. Abstracting a
-- free oracle under every branch would copy these prefixes at each binder
-- depth. Use a closed term that selects a counterexample if one exists.
private noncomputable def witness (statement : FFI.Oracle → Prop) : FFI.Oracle :=
  Classical.epsilon fun oracle => ¬ statement oracle

private theorem all (statement : FFI.Oracle → Prop)
    (proof : statement (witness statement)) : ∀ oracle, statement oracle := by
  intro oracle
  apply Classical.byContradiction
  intro fail
  have bad : ∃ other, ¬ statement other := ⟨oracle, fail⟩
  exact Classical.epsilon_spec bad proof

noncomputable def counterexample (p : Runtime.Program) (body site : Nat)
    (bindings : FFI.Bindings) : FFI.Oracle :=
  witness fun oracle => Runtime.AssertionHoldsAt p body site { bindings, oracle }

theorem allOracles {p : Runtime.Program} {body site : Nat} {bindings : FFI.Bindings}
    (proof : Runtime.AssertionHoldsAt p body site
      { bindings, oracle := counterexample p body site bindings }) :
    Runtime.AssertionHoldsWith p body site bindings :=
  all (fun oracle => Runtime.AssertionHoldsAt p body site { bindings, oracle }) proof

/-- Use the same closed-oracle argument for assertions, preconditions and reachability. -/
def specializeOracle : TacticM Unit := withMainContext do
  let .forallE name ty body info ← whnf (← getMainTarget)
    | throwError "expected a proof for every external oracle"
  let statement := Expr.lam name ty body info
  let chosen := mkApp (mkConst ``witness) statement
  let proof ← mkFreshExprSyntheticOpaqueMVar (body.instantiate1 chosen)
  (← getMainGoal).assign (mkApp2 (mkConst ``all) statement proof)
  replaceMainGoal [proof.mvarId!]

private theorem onBool (b : Bool) (k : (x : Bool) → b = x → Option Issue)
    (yes : ∀ h, k true h = none) (no : ∀ h, k false h = none) : k b rfl = none := by
  cases b
  · exact no rfl
  · exact yes rfl

private theorem known (b val : Bool) (k : (x : Bool) → b = x → Option Issue)
    (h : b = val) (p : k val h = none) : k b rfl = none := by cases h; exact p

private theorem reflects (p : Prop) (d : Decidable p) (b : Bool) (h : @decide p d = b) :
    Bool.Reflects b p := by cases h; exact d.reflects_decide

private theorem onProgress (tag : FFI.Progress) (k : FFI.Progress → Option Issue)
    (a : k .respond = none) (b : k .stop = none) (c : k .wait = none) : k tag = none := by
  cases tag <;> assumption

def reduce (v : Expr) : MetaM Expr := do
  let .ok r := Kernel.whnf (← getEnv) (← getLCtx) v
    | throwError "cannot reduce the runtime scan. Use a smaller proof segment or a hand-written invariant"
  return r

def boolEq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a b

/-- A stuck recursor exposes the next choice through its major premise.
Keep the other arguments intact. Abstracting a decision also transports
the proof that the decision agrees with its proposition. -/
partial def nextChoice (e : Expr) (plug : Expr → Expr := id) :
    MetaM (Name × Expr × Expr) := withIncRecDepth do
  let fn := e.getAppFn
  let some (.recInfo info) := (← getEnv).find? (fn.constName?.getD .anonymous)
    | throwError "cannot split the next symbolic runtime operation. Supply a proof in Lean"
  let i := info.getMajorIdx
  let args := e.getAppArgs
  let some choice := args[i]? | throwError "incomplete runtime operation"
  let rebuild := fun value => plug (mkAppN fn (args.set! i value))
  if fn.isConstOf ``FFI.Progress.rec then
    let k := mkLambda `progress .default (mkConst ``FFI.Progress) (rebuild (mkBVar 0))
    return (``FFI.Progress, choice, k)
  unless fn.isConstOf ``Bool.rec do return ← nextChoice (← reduce choice) rebuild
  let mut branch := args.set! i (mkBVar 1)
  if choice.isAppOf ``Decidable.decide && args[i+1]?.any
      (fun arg => arg.isAppOf ``Decidable.reflects_decide || arg.isAppOf ``reflects) then
    let h := mkApp4 (mkConst ``reflects) choice.getAppArgs[0]! choice.appArg! (mkBVar 1) (mkBVar 0)
    branch := branch.set! (i+1) h
  let body := mkLambda `eq .default (boolEq choice (mkBVar 0)) (plug (mkAppN fn branch))
  return (``Bool, choice, mkLambda `choice .default (mkConst ``Bool) body)

/-- Remove the state carried by a result pair and the execution prefix
carried by the sample index. This leaves arithmetic over oracle values
for the path solver. Cache shared subexpressions during traversal.
All replacements must be definitionally equal. -/
def compact (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let pair ← reduce e.appArg!
      if pair.isAppOf ``Prod.mk then
        return .visit pair.getAppArgs[if e.isAppOf ``Prod.fst then 2 else 3]!
    if e.isAppOfArity ``Numeric.adapt 2 then
      let actual ← reduce e
      if ← isConstructorApp actual then return .visit actual
    -- Reduce a function field of a named record, such as an ordering key.
    -- Cached SDK terms can lack the elaborator's matcher metadata.
    if let .app (.const proj _) (.const ..) := e then
      if let some (.defnInfo decl) := (← getEnv).find? proj then
        if decl.value.isLambda && decl.value.bindingBody!.isProj then
          let field ← reduce e
          if field.isLambda then
            return .done (← lambdaTelescope field fun xs body => do
              mkLambdaFVars xs (← reduce body))
    if e.isAppOfArity ``FFI.Oracle.sample 2 then
      return .done (mkApp2 e.getAppFn (← reduce e.getAppArgs[0]!) (← reduce e.appArg!))
    if e.isAppOf ``FFI.World.cursor then return .done (← reduce e)
    if e.isAppOfArity ``List.length 2 then
      let n ← reduce e
      if n.rawNatLit?.isSome then return .done n
    if !e.isApp || e.isAppOf ``Runtime.State.mk || e.isAppOf ``witness || e.isAppOf ``counterexample then
      return .done e
    return .continue (some e))

private def fromWord? (b : Expr) : Option (Expr × Expr) := do
  let_expr Decidable.decide prop d := b | none
  let_expr IntTy.inRange _ x := prop | none
  let_expr IntTy.fromBits ty bits := x | none
  let h := mkApp2 (mkConst ``IntTy.fromBits_inRange) ty bits
  return (prop, mkApp3 (mkConst ``decide_eq_true) prop d h)

private def impossible? : TacticM (Option Expr) := do
  let goal ← mkFreshExprMVar (mkConst ``False)
  observing? <| withoutRecover do
    let solve ← `(tactic| first
      | (simp_all <;> first | omega | split at * <;> (try simp_all) <;> omega)
      | (try simp +decide [Value.valid, Value.ty, Value.matchesLayout,
          Numeric.adapt, IntTy.width, IntTy.signed, IntTy.minValue] at *)
        <;> first | omega | grind)
    let [] ← evalTacticAt solve goal.mvarId! | failure
    instantiateMVars goal

private def empty : Expr := mkApp (mkConst ``Option.none [0]) (mkConst ``Issue)
private def resultType : Expr := mkApp (mkConst ``Option [0]) (mkConst ``Issue)

private def pathDescription (facts : List (Expr × Expr × Expr)) : TacticM MessageData := do
  withLocalDeclD `oracle (mkConst ``FFI.Oracle) fun oracle => do
    let mut path := m!""
    for (condition, result, _) in facts.reverse do
      let formula := condition.replace fun e =>
        if e.isAppOfArity ``FFI.Oracle.sample 2 then
          some (mkApp2 e.getAppFn oracle e.appArg!)
        else none
      -- A stuck projection can retain the whole interpreter store.
      if (← formula.numObjs) > 512 then continue
      path := path ++ m!"\n  {← ppExpr formula} = {result}"
    return path

-- Keep an arbitrary negative reply symbolic. Enumerate the small
-- nonnegative part so it can drive indexing, slicing and a retry loop.
private def through (k : Int → Option Issue) : Nat → Prop
  | 0 => k 0 = none
  | n + 1 => k (.ofNat (n + 1)) = none ∧ through k n

private theorem through.atIndex (k : Int → Option Issue) {n : Nat}
    (h : through k n) : ∀ j ≤ n, k (.ofNat j) = none := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h
  | succ n ih =>
    intro j hj
    rw [through] at h
    by_cases top : j = n + 1
    · exact top.symm ▸ h.1
    · exact ih h.2 j (by omega)

private theorem onBounded (sample : FFI.Sample) (lower upper : Nat) (k : Int → Option Issue)
    (negative : k (sample.between (.negSucc lower) (-1)) = none)
    (nonnegative : through k upper) :
    k (sample.between (.negSucc lower) upper) = none := by
  let n := sample.between (.negSucc lower) upper
  by_cases neg : n < 0
  · have eq : sample.between (.negSucc lower) (-1) = n := by
      unfold n FFI.Sample.between at *
      omega
    rw [eq] at negative
    exact negative
  · have bound : n ≤ upper := by unfold n FFI.Sample.between; omega
    have h := through.atIndex k nonnegative n.toNat (by omega)
    have cast : Int.ofNat n.toNat = n := (show ↑n.toNat = n by omega)
    rw [cast] at h
    exact h

private def eqNone (scan : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) resultType scan empty

namespace History

private noncomputable def counterexample (k : List FFI.Record → Option Issue) : List FFI.Record :=
  Classical.epsilon fun records => k records ≠ none

private theorem all (k : List FFI.Record → Option Issue)
    (ok : k (counterexample k) = none) (records : List FFI.Record) : k records = none := by
  apply Classical.byContradiction
  intro bad
  have fail : ∃ past, k past ≠ none := ⟨records, bad⟩
  exact Classical.epsilon_spec fail ok

private def abstractHistory? (scan : Expr) : MetaM (Option (Expr × Expr)) := do
  let some world := scan.find? (fun e => e.isAppOfArity ``FFI.World.mk 4 &&
      e.appArg!.isAppOf ``List.cons && !e.appArg!.hasLooseBVars)
    | return none
  let records := world.appArg!
  let key ← withLocalDeclD `past (mkApp (mkConst ``List [0]) (mkConst ``FFI.Record)) fun past => do
    mkLambdaFVars #[past] (scan.replace fun x => if x == records then some past else none)
  return some (key, records)

-- Wait for the kernel before using a candidate. A history-dependent
-- shadow can make a generalization fail even on a valid concrete path.
private def checked? (type proof : Expr) : TacticM (Option Expr) :=
  observing? <| withoutRecover <|
    withOptions (fun o => Elab.async.set (debug.skipKernelTC.set o false) false) do
      mkAuxTheorem type proof

/-- A reply can determine the remaining execution. In that case the
kernel can certify the equation in one reduction. Reuse its theorem
when checking the parent branch. A stuck equation needs more search. -/
def close? (scan : Expr) : TacticM (Option Expr) := do
  let proof ← mkEqRefl empty
  let some (key, records) ← abstractHistory? scan | return ← checked? (eqNone scan) proof
  let general := mkApp2 (mkConst ``all) key proof
  return (← checked? (← inferType general) general).map (mkApp · records)

/-- Two paths can reach the same call with different past replies.
Reuse a closed proof only if it still checks for every history. -/
def prove (cache : IO.Ref (Std.HashMap Expr Expr)) (scan : Expr) (build : TacticM Expr) :
    TacticM Expr := do
  let localProof := fun p => mkAuxTheorem (eqNone scan) p
  if scan.hasFVar || scan.hasMVar then return ← localProof (← build)
  let some (key, records) ← abstractHistory? scan | return ← localProof (← build)
  if let some theoremRef := (← cache.get)[key]? then return mkApp theoremRef records
  let proof ← build
  if proof.hasMVar || proof.hasFVar then return ← localProof proof
  let chosen := mkApp (mkConst ``counterexample) key
  let replaced := proof.replace fun x => if x == records then some chosen else none
  let general := mkApp2 (mkConst ``all) key replaced
  let some theoremRef ← checked? (← inferType general) general | return ← localProof proof
  cache.modify (·.insert key theoremRef)
  return mkApp theoremRef records

end History

private structure Search where
  program : Expr
  world : Expr
  symbolic : Bool
  split : Bool
  branches : IO.Ref Nat
  histories : IO.Ref (Std.HashMap Expr Expr)
  compacted : Bool := false

private def bounded? (search : Search) (choice k : Expr) (verify : Expr → TacticM Expr) :
    TacticM (Option Expr) := do
  let_expr Decidable.decide prop _ := choice | return none
  let_expr IntTy.inRange _ x := prop | return none
  let_expr FFI.Sample.between sample low high := x | return none
  let_expr Int.negSucc lower := (← reduce low) | return none
  let_expr Int.ofNat upper := (← reduce high) | return none
  let some cap := (← reduce upper).rawNatLit? | return none
  -- Do not enumerate a full word or an unbounded tree of retries.
  if cap > 8 then return none
  Inspection.requireVerification
  let left ← search.branches.get
  if left < cap + 2 then
    throwError "too many bounded external replies. Supply a proof in Lean"
  search.branches.set (left - (cap + 2))
  -- Restore the current decision before abstracting the reply. The
  -- continuation can refer to that reply in more than one operand.
  let actual := k.beta #[choice, ← mkEqRefl choice]
  let body ← withLocalDeclD `reply (mkConst ``Int) fun z => do
    let path := actual.replace fun e => if e == x then some z else none
    mkLambdaFVars #[z] path
  let sample ← compact sample
  let low := mkApp (mkConst ``Int.negSucc) (← reduce lower)
  let clipped := mkApp3 (mkConst ``FFI.Sample.between) sample low (toExpr (-1 : Int))
  let negative ← verify (body.beta #[clipped])
  let mut good ← verify (body.beta #[toExpr (0 : Int)])
  for n in [:cap] do
    let step := body.beta #[toExpr (Int.ofNat (n + 1))]
    let rest := mkApp2 (mkConst ``through) body (mkRawNatLit n)
    good := mkApp4 (mkConst ``And.intro) (eqNone step) rest (← verify step) good
  return some (mkApp6 (mkConst ``onBounded) sample lower (mkRawNatLit cap) body negative good)

-- A summary can test a decidable proposition through a named predicate.
-- Expose the proposition without unfolding the interpreter in the goal.
private def exposeDecision (b : Expr) : MetaM Expr := do
  let_expr Decidable.decide prop _ := b | return b
  let_expr Eq _ test _ := prop | return b
  if test.isAppOf ``Decidable.decide then return b
  let some checked ← unfoldDefinition? test | return b
  unless checked.isAppOf ``Decidable.decide do return b
  return b.replace fun e => if e == test then some checked else none

/-- Prove a symbolic guard from the current path. -/
def guardValue? (b : Expr) : TacticM (Option (Expr × Expr)) := do
  let predicate ← exposeDecision b
  -- A summary can compare whole sequences. Only try congruence and
  -- case splitting after exposing a predicate behind such a check.
  let solve ← if predicate == b then `(tactic| omega) else `(tactic| first | omega | grind)
  for v in [mkConst ``Bool.true, mkConst ``Bool.false] do
    let attempt ← observing? <| withoutRecover do
      let test ← mkFreshExprSyntheticOpaqueMVar (boolEq predicate v)
      let [] ← evalTacticAt (← `(tactic| first
        | assumption
        | (try simp +decide [Value.valid, Fields.valid, Fields.ofList, IntTy.inRange,
            IntTy.width, IntTy.signed, IntTy.minValue, IntTy.maxValue, List.Perm.swap,
            List.filter_cons] at *)
          <;> $solve:tactic)) test.mvarId! | failure
      instantiateMVars test
    if let some proof := attempt then return some (v, proof)
  return none

private partial def checkPath (search : Search) (scan : Expr) (facts : List (Expr × Expr × Expr)) :
    TacticM Expr := withIncRecDepth do
  checkSystem "external assertion scan"
  if search.compacted && !search.symbolic && !Inspection.active (← getEnv) then
    if let some proof ← History.close? scan then return proof
  let value ← reduce scan
  if value.isAppOf ``Option.none then return mkApp2 (mkConst ``Eq.refl [1]) resultType empty
  if value.isAppOf ``Option.some then
    let issue := value.appArg!
    if !facts.isEmpty then
      if let some h ← impossible? then
        let eq := mkApp3 (mkConst ``Eq [1]) resultType value empty
        return mkApp2 (mkConst ``False.elim [0]) eq h
    let reason ← reduce issue
    if reason.isAppOf ``Issue.exhausted then
      throwError "a symbolic path reached the step bound. Increase `mir_assert fuel n` or supply a proof in Lean"
    let path ← pathDescription facts
    if reason.isAppOf ``Issue.failed then
      let fault ← reduce reason.appArg!
      if fault.isConstOf ``Fault.foreignContract then
        throwError "invalid foreign shadow result, buffer write or callback during assertion evaluation{path}"
      throwError "could not prove the assertion for all inputs and external replies ({← ppExpr fault}). \
        A call during evaluation must also finish.{path}"
    throwError "could not prove the assertion for all inputs and external replies ({← ppExpr reason})"
  let visit := checkPath search
  let (kind, choice, k) ← nextChoice value
  if kind == ``FFI.Progress then
    unless search.split do failure
    let smaller ← Snapshot.compact search.program search.world value search.symbolic
    let compressed := smaller != value
    let (_, tag, cont) ← if compressed then nextChoice smaller else pure (kind, choice, k)
    let search := { search with compacted := search.compacted || compressed }
    let branch := fun tag => checkPath search (cont.beta #[mkConst tag]) facts
    let build : TacticM Expr := do
      return mkApp5 (mkConst ``onProgress) tag cont (← branch ``FFI.Progress.respond)
        (← branch ``FFI.Progress.stop) (← branch ``FFI.Progress.wait)
    -- Check each subtree separately. The kernel can release its
    -- reduction cache before starting the next external interaction.
    if compressed then return ← History.prove search.histories smaller build
    return ← build
  if search.compacted then
    if let some h ← bounded? search choice k (visit · facts) then return h
  let k ← if search.symbolic then Snapshot.compact search.program search.world k true else pure k
  let b ← compact choice
  let use := fun v h => do
    let proof ← visit (k.beta #[v, h]) facts
    return mkApp5 (mkConst ``known) b v k h proof
  for (old, v, h) in facts do
    -- Comparing two different integer widths by conversion can unfold
    -- their full numeric bounds. A cache miss only repeats a branch check.
    if old == b then return ← use v h
  if let some (range, h) := fromWord? b then
    let val := mkConst ``Bool.true
    let proof ← withLocalDeclD `valid range fun bound => do
      let sub ← visit (k.beta #[val, h]) ((b, val, h) :: facts)
      mkLambdaFVars #[bound] sub
    let valid := mkApp3 (mkConst ``of_decide_eq_true) range b.appArg! h
    return mkApp5 (mkConst ``known) b val k h (mkApp proof valid)
  let bounded := search.compacted && (b.find? (·.isAppOf ``FFI.Sample.between)).isSome
  if bounded || search.symbolic then
    if let some (v, proof) ← guardValue? b then return ← use v proof
  unless search.split do failure
  let branch := fun v => withLocalDeclD `path (boolEq b v) fun h => do
    let next := k.beta #[v, h]
    if bounded then
      if let some contradiction ← impossible? then
        let proof := mkApp2 (mkConst ``False.elim [0]) (eqNone next) contradiction
        return ← mkLambdaFVars #[h] proof
    let proof ← visit next ((b, v, h) :: facts)
    mkLambdaFVars #[h] proof
  return mkApp4 (mkConst ``onBool) b k (← branch (mkConst ``Bool.true))
    (← branch (mkConst ``Bool.false))

private def finish (search : Search) : TacticM Unit := do
  let goal ← getMainGoal
  let expected ← instantiateMVars (← getMainTarget)
  let_expr Eq _ lhs _ := expected | throwError "expected a runtime scan equation"
  let proof ← checkPath search lhs []
  -- Check the large term once here. The caller uses the small theorem,
  -- and the host replays this declaration with the rest of the file.
  let checked ← withOptions (fun o => Elab.async.set (debug.skipKernelTC.set o false) false) do
    mkAuxTheorem expected proof
  goal.assign checked
  replaceMainGoal []

-- Give the finite foreign-reply search its own budget. A symbolic
-- input scan without an external oracle keeps the caller's limits.
def verifyScan (program world : Expr) (external symbolic : Bool) (split := true) :
    TacticM Unit := withMainContext do
  let search : Search := {
    program, world, symbolic, split
    branches := ← IO.mkRef 64
    histories := ← IO.mkRef {} }
  unless external do return ← finish search
  let atLeast := fun (x minimum : Nat) => if x == 0 then x else max x minimum
  withTheReader Core.Context (fun ctx =>
    let opts := maxRecDepth.set ctx.options (atLeast (maxRecDepth.get ctx.options) 4096)
    let opts := maxHeartbeats.set opts (atLeast (maxHeartbeats.get opts) 6000000)
    { ctx.setOptions opts with
      maxRecDepth := atLeast ctx.maxRecDepth 4096
      maxHeartbeats := atLeast ctx.maxHeartbeats (Core.getMaxHeartbeats opts) }) do
    finish search

end SomeLang.Proof.External
