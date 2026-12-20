import SomeLang.Proof.Tactic

/-!
Check one cutpoint at a time. A large loop nest can keep its entry and
each transition in separate theorems. All phases use the same plan.
-/

namespace SomeLang.Proof

open Lean Elab Tactic Meta VCG

-- Expose the selected invariant before the evaluator sees the frame.
-- A joined plan can use a different logical state type at each cut.
private def phaseBody (goal : MVarId) : TacticM MVarId := do
  let (_, old) ← goal.intro1P
  old.withContext do
    let .forallE name inv body info ← whnf (← old.getType)
      | throwError "expected a cutpoint invariant"
    let exposed ← old.change (.forallE name (← whnf inv) body info)
    let [loop] ← evalTacticAt (← `(tactic| (intro h; try simp at h))) exposed
      | throwError "cannot introduce the cutpoint invariant"
    return loop

/-- Verify a `Plan.entry` or a specialized `Plan.transition`. The optional
call contracts use the same syntax and semantics as `mir_vcg`. -/
syntax "mir_vcg_phase" (" using " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| mir_vcg_phase $[using [$specs:term,*]]?) => withMainContext do
  let target := (← getMainTarget).consumeMData
  let entry := target.isAppOf ``Plan.entry
  unless entry || target.isAppOf ``Plan.transition do
    throwError "expected Plan.entry or Plan.transition"
  let #[ty, plan, program, first, last] := target.getAppArgs
    | throwError "expected a complete phase specification"
  let rules ← match specs with
    | some supplied => compileRules program supplied.getElems
    | none => pure #[]
  let env ← getEnv
  let source := program.find? (fun e => e.constName?.any fun n => env.contains (n ++ `sources))
  let name := (source.bind (·.constName?)).getD .anonymous
  let plan ← whnf plan
  let goal ← (← getMainGoal).change (mkApp5 target.getAppFn ty plan program first last)
  if entry then
    let start ← checkCoverage name program plan goal
    replaceMainGoal (← verifyEntry name rules start)
  else
    replaceMainGoal (← verifySegment name rules (← phaseBody goal))

end SomeLang.Proof
