import Examples.Contracts.Algorithm.Sort.Pair

/-!
Two wrappers construct and sort the same pair. Each wrapper resumes at
its own assertion. The budget only needs to cover the caller's suffix.
-/

namespace SomeLang.Examples.Contracts.Algorithm
open SomeLang.Proof

some_lang checkLast from "../../../Tests/assertions/other_pair.lang" function "check_last"

@[some_contract] theorem pair_ordered : Runtime.AssertionHoldsAt Sort.anyPair 0 0 := by
  some_auto fuel 24

theorem last_at_least_first : Runtime.AssertionHoldsAt checkLast 0 0 := by
  some_auto fuel 24

run_cmd Lean.Elab.Command.liftCoreM do
  for name in [``pair_ordered, ``last_at_least_first] do
    let .thmInfo proof ← Lean.getConstInfo name | throwError "missing assertion proof"
    unless proof.value.getUsedConstants.contains ``Sort.throughPair do
      throwError "expected both callers to use the same sort proof"

-- A changed suffix can be false even when the sort proof still applies.
-- Equal bytes disprove a strict comparison.
private def strict : Program :=
  Sort.pairFrames.link <| (Pair.suffix Sort.anyPair).map fun block =>
    { block with ops := block.ops.map fun
      | .binary .le x y dst => .binary .lt x y dst
      | op => op }

private def tied := Sort.pairFrames.stay (Pair.suffix strict) {} 7 7

open SomeLang.Runtime SomeLang.Runtime.Assertion in
private theorem strict_fails_on_ties : ¬ Runtime.AssertionHoldsAt strict 0 0 := by
  fail_if_success
    have : Runtime.AssertionHoldsAt strict 0 0 := by some_auto fuel 24 using [Sort.throughPair]
  intro result
  have args : Arguments strict (Pair.args 7 7) := by
    refine ⟨rfl, ?_⟩
    intro v inside
    simp only [Pair.args, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact ⟨by decide +kernel, rfl⟩
  have prepared : Runtime.run Sort.pairFrames.steps (Runtime.init strict (Pair.args 7 7)) =
      .running (Sort.pairFrames.before (Pair.suffix strict) {} 7 7) := by mir_step
  have call := Sort.pairFrames_valid.run ⟨Pair.suffix strict, {}, 7, 7, 0⟩
  simp only [Pair.Frames.Runs] at call
  obtain ⟨n, moved⟩ := call.silent.exists_run
  have reached : Runtime.run (Sort.pairFrames.steps + n) (Runtime.init strict (Pair.args 7 7)) =
      .running tied := by
    rw [Runtime.run_add, prepared, moved]
    rfl
  have comparison : valueAt 0 0 tied none 11 = some false := by mir_step
  exact Bool.false_ne_true ((accepted_iff_value comparison).mp (result.atRun args reached))

end SomeLang.Examples.Contracts.Algorithm
