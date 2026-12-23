import SomeLang.Proof.Assertion.Inputs
import SomeLang.Proof.Tactic.Execute

/-!
Propose an induction variable from a repeated branch. Prove the entry,
a complete iteration and the exit on symbolic inputs. The sample run
supplies no premises to these proofs.
-/

namespace SomeLang.Proof.Loop
open SomeLang.Runtime SomeLang.Runtime.Assertion

private theorem counted (p : Program) (body site : Nat) (world : FFI.World) (args : List Value)
    (head : Int → State) (start stride : Int) (before more fuel : Nat)
    (enter : fromEntry p body site world before args = some ([], head start))
    (next : ∀ i, (if stride < 0 then i ≤ start else start ≤ i) →
      approach body site (more + 1) [] (head i) = some ([], head (i + stride)) ∨
      scan body site fuel [] (.running (head i)) = none) :
    ∃ s, init p args world = .running s ∧ Visits body site s := by
  refine Visits.fromEntry enter ⟨?_, by simp⟩
  let inv := fun s => ∃ i, (if stride < 0 then i ≤ start else start ≤ i) ∧ s = head i
  apply Visits.ofLoop inv ⟨start, by split <;> omega, rfl⟩
  rintro _ ⟨i, valid, rfl⟩
  rcases next i valid with step | done
  · refine .inr ⟨more, _, step, i + stride, ?_, rfl⟩
    by_cases neg : stride < 0 <;> simp [neg] at valid ⊢ <;> omega
  · exact .inl (Continuation.ofScan done).1

-- A return contract also requires termination. Each iteration must keep
-- the counter between its start and its specified result. A nonzero
-- stride then decreases the distance to that result.
private def within (start finish stride i : Int) : Prop :=
  stride ≠ 0 ∧ if stride < 0 then finish ≤ i ∧ i ≤ start else start ≤ i ∧ i ≤ finish

private theorem returning (p : Program) (args : List Value) (t : IntTy) (finish : Int)
    (updates : List Slot) (head : Int → State) (start stride : Int) (before more fuel : Nat)
    (entry : within start finish stride start ∧ Runtime.execute p args before = .running (head start))
    (next : ∀ i, within start finish stride i →
      (within start finish stride (i + stride) ∧
        Runtime.run (more + 1) (.running (head i)) = .running (head (i + stride))) ∨
      (i = finish ∧ (Runtime.run fuel (.running (head i))).observe =
        .stopped (.returned (.int t i) updates))) : Returns p args (.int t finish) updates := by
  let rec complete (i : Int) (valid : within start finish stride i) :
      ∃ k, (Runtime.run k (.running (head i))).observe =
        .stopped (.returned (.int t finish) updates) := by
    rcases next i valid with ⟨bound, step⟩ | ⟨done, result⟩
    · obtain ⟨k, h⟩ := complete (i + stride) bound
      exact ⟨more + 1 + k, by rw [Runtime.run_add, step, h]⟩
    · exact ⟨fuel, by rw [result, done]⟩
  termination_by (i - finish).natAbs
  decreasing_by
    by_cases neg : stride < 0 <;> simp [within, neg] at bound valid <;> omega
  obtain ⟨initial, enter⟩ := entry
  obtain ⟨k, result⟩ := complete start initial
  unfold Runtime.execute at enter
  exact ⟨before + k, by rw [SomeLang.execute, Runtime.execute, Runtime.run_add, enter, result]⟩

private theorem casesOn (p : Prop) (b : Bool)
    (yes : b = true → p) (no : b = false → p) : p := by
  cases b
  · exact no rfl
  · exact yes rfl

private structure Plan where
  setup : Nat
  test : Nat
  more : Nat
  slot : Nat
  stride : Int

private def counter? (b : Body) (s t : State) : Option (Nat × Int) := do
  for (decl, i) in b.locals.zipIdx do
    unless decl.role == .binding || decl.role == .parameter do continue
    let .ok (.live (some (.int _ x))) := s.observeLocal i | continue
    let .ok (.live (some (.int _ y))) := t.observeLocal i | continue
    if x != y then return (i, y - x)
  none

private def observe (p : Program) (b : Body) (args : List Value) (fuel : Nat) : Option Plan := do
  let .running first := init p args | none
  let mut s := first
  let mut seen : List (Nat × Nat × State) := []
  for n in [:fuel] do
    let pc := s.point
    if pc.body == p.entry && s.stack.length == 1 && (s.currentTerm? matches some (.branch ..)) then
      if let some (before, prev) := seen.lookup pc.block then
        let (slot, stride) ← counter? b prev s
        return ⟨before - pc.operation, pc.operation, n - before - 1, slot, stride⟩
      seen := (pc.block, n, s) :: seen
    let .running t := step s | none
    s := t
  none

private def suggest (p : Program) (body fuel : Nat) : Option Plan := do
  guard (body == p.entry)
  let b ← p.bodies[body]?
  let types := parameterTypes p
  guard (!types.isEmpty && b.blocks.zipIdx.any fun (block, index) =>
    match block.term with
    | .goto target => target ≤ index && b.blocks[target]?.any (·.term matches .branch ..)
    | _ => false)
  -- Distinct inputs expose ranges such as [lo, hi). If the loop does
  -- not run, try the type endpoints to cross a constant threshold.
  let samples : List (IntTy → Nat → Int) := [
    fun _ i => Int.ofNat (i + 1), fun t _ => t.maxValue, fun t _ => t.minValue]
  for sample in samples do
    let args ← types.zipIdx.mapM fun (ty, i) => do
      let .int t := ty | none
      return Value.int t (sample t i)
    if let some plan := observe p b args fuel then return plan
  none

-- Substitute the counter in the actual symbolic state on entry to the
-- test block. Recompute all temporaries used by its branch.
private def header (s : State) (slot : Nat) (ty : IntTy) (test : Nat) (i : Int) : State := Id.run do
  let .running atBranch := Runtime.run test (.running (Checkpoint.setInt s slot ty i)) | return s
  return atBranch

open Lean Meta Elab Tactic

-- Reduce the initialization guards to obtain a candidate. The entry
-- premise checks this prefix again with the proposed header.
private partial def prefixState (action : Expr) : TacticM Expr := withIncRecDepth do
  let value ← External.reduce action
  if value.isAppOf ``Status.running then return value.appArg!
  if value.isAppOf ``Option.some then
    let pair := value.appArg!
    let_expr Prod.mk _ _ _ state := ← External.reduce pair | failure
    return state
  let (kind, choice, k) ← External.nextChoice value
  guard (kind == ``Bool)
  let some (v, h) ← Path.guardValue? (← External.compact choice) | failure
  prefixState (k.beta #[v, h])

private def verify (goal : MVarId) (rule : Expr) : TacticM Unit := do
  let [enter, next] ← goal.apply rule | failure
  -- Expose the direction as a plain inequality for the range solver.
  let [step] ← evalTacticAt (← `(tactic|
    (intro i bound; (try unfold within at bound); simp +decide at bound))) next | failure
  step.withContext do
    let type ← step.getType
    let_expr Or advance _ := type | failure
    -- Each segment of a return proof also checks a counter bound or
    -- the equality between the final counter and the requested result.
    let (equation, check) ← match_expr advance with
      | And _ eq => pure (eq, ← `(tactic|
          (constructor
           · (try unfold within) <;> (try simp +decide at *) <;> omega
           · mir_step)))
      | _ => pure (advance, ← `(tactic| mir_step))
    let [] ← evalTacticAt check enter | failure
    let_expr Eq _ lhs _ := equation | failure
    let (kind, choice, _) ← External.nextChoice (← External.reduce lhs)
    guard (kind == ``Bool)
    let split := mkApp2 (mkConst ``casesOn) type (← External.compact choice)
    for branch in ← step.apply split do
      let [] ← evalTacticAt (← `(tactic|
        (intro; first | (left; $check:tactic) | (right; $check:tactic)))) branch | failure

-- Both rules use the same symbolic prefix and the same complete header.
private def specialize (rule p world plan : Expr) (fuel : Nat) (beginAt : Expr → Expr) :
    TacticM Expr := do
  let_expr Plan.mk setup test more slot stride := plan | failure
  let setup ← External.reduce setup
  let test ← External.reduce test
  let slot ← External.reduce slot
  let more ← External.reduce more
  let stride ← External.reduce stride
  let initial ← prefixState (beginAt setup)
  let some s ← External.Snapshot.checkpoint? p world initial | failure
  let_expr Except.ok _ _ val := ← External.reduce (mkApp2 (mkConst ``State.observeLocal) s slot)
    | failure
  let_expr Slot.live v := ← External.reduce val | failure
  let_expr Option.some _ scalar := ← External.reduce v | failure
  let_expr Value.int ty start := ← External.reduce scalar | failure
  let head := mkApp4 (mkConst ``header) s slot ty test
  let before := mkApp2 (mkConst ``Nat.add) setup test
  return mkAppN rule #[head, ← External.compact start, stride, before, more, toExpr fuel]

private def tryLoop (goal : MVarId) (p body : Expr) (fuel : Nat)
    (prove : MVarId → Expr → TacticM Unit) : TacticM Bool := do
  let request := mkApp3 (mkConst ``suggest) p body (toExpr fuel)
  let .ok result := Kernel.whnf (← getEnv) (← getLCtx) request | return false
  let_expr Option.some _ plan := result | return false
  Inspection.requireVerification
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (withoutRecover do
    let type ← goal.getType
    let proof ← mkFreshExprSyntheticOpaqueMVar type
    prove proof.mvarId! (← External.reduce plan)
    let checked ← withOptions (fun o => Elab.async.set (debug.skipKernelTC.set o false) false) do
      mkAuxTheorem type (← instantiateMVars proof)
    goal.assign checked
    trace[some_auto] "proved all loop iterations by induction"
    return true) fun _ => do
      saved.restore
      trace[some_auto] "could not verify the proposed loop invariant"
      return false

def tryAssertion (goal : MVarId) (p body site world : Expr) (fuel : Nat) : TacticM Bool :=
  tryLoop goal p body fuel fun root plan => do
    let input ← Inputs.enter root (mkApp4 (mkConst ``ofInputs) p body site world) ``Exists
    input.withContext do
      let_expr Exists _ pred := ← input.getType | failure
      let_expr And started _ := pred.bindingBody! | failure
      let_expr Eq _ first _ := started | failure
      let_expr Runtime.init _ args _ := first | failure
      let rule := mkApp5 (mkConst ``counted) p body site world args
      verify input (← specialize rule p world plan fuel fun n =>
        mkApp6 (mkConst ``fromEntry) p body site world n args)

def tryReturn (goal : MVarId) (target : Expr) (fuel : Nat) : TacticM Bool := do
  let_expr Returns p args value updates := target | return false
  unless args.hasFVar do return false
  let_expr Value.int ty finish := value | return false
  tryLoop goal p (mkApp (mkConst ``Program.entry) p) fuel fun root plan => do
    let rule := mkApp5 (mkConst ``returning) p args ty finish updates
    verify root (← specialize rule p (mkConst ``FFI.World.empty) plan fuel fun n =>
      mkApp3 (mkConst ``Runtime.execute) p args n)

end SomeLang.Proof.Loop
