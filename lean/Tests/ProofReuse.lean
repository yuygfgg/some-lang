import Examples.Reuse
import Examples.Count
import Examples.Contracts.Algorithm.Sorting

/-! Check proof dependencies as well as the resulting propositions. -/

namespace ProofReuse
open Lean SomeLang SomeLang.Proof SomeLang.Examples

private def uses (name expected : Name) : CoreM Unit := do
  let .thmInfo proof ← getConstInfo name | throwError "expected a theorem, got {name}"
  unless proof.value.getUsedConstants.contains expected do
    throwError "{name} does not use {expected}"

theorem checkedLoop : Runtime.AssertionHoldsAt Count.checkedCount Count.checkedCount.entry 0 := by
  some_auto fuel 0

-- A negative counter never reaches zero. A return proof needs the
-- nonnegative premise even if the sample execution terminates.
set_option someLang.proof.smtBudgetMs 0 in
example (n : Int) (_valid : IntTy.i64.inRange n) : True := by
  fail_if_success
    have : Returns Count.drain [.int .i64 n] (.int .i64 0) := by some_auto fuel 64
  trivial

run_cmd Elab.Command.liftCoreM do
  uses ``Reuse.keep_byte ``Manual.keep_correct
  uses ``Reuse.lower_digit ``Contracts.Ascii.lower_correct
  uses ``checkedLoop ``Count.Marked.all_inputs

-- A candidate with a false premise must leave the goal unchanged.
private theorem impossible (_ : False) :
    Returns Manual.keep [.int .i64 1] (.int .i64 777) := by contradiction

example : Returns Manual.keep [.int .i64 1] (.int .i64 1) := by
  fail_if_success
    have : Returns Manual.keep [.int .i64 1] (.int .i64 777) := by some_auto fuel 0 using [impossible]
  some_auto fuel 0 using [Manual.keep_correct]

-- A proof for the same argument and result on a different graph cannot
-- justify a call, even when the two entry signatures match.
private def other : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .constant (.int .i64 7) 1], .ret⟩] }]

example : Returns other [.int .i64 3] (.int .i64 7) := by
  fail_if_success
    have : Returns other [.int .i64 3] (.int .i64 3) := by some_auto using [Manual.keep_correct]
  some_auto

open SomeLang.Examples.Contracts.Algorithm

theorem depth (n : Int) (valid : IntTy.usize.inRange n) :
    Returns Sort.depthLimit [.int .usize n] (.int .usize (2 * n.toNat.log2)) := by
  some_auto fuel 0

theorem power (lo mid hi n : Int) (size : IntTy.usize.inRange n)
    (inside : 0 ≤ lo ∧ lo < mid ∧ mid < hi ∧ hi ≤ n) :
    Returns StableSort.nodePower [.int .usize lo, .int .usize mid, .int .usize hi, .int .usize n]
      (.int .usize (StableSort.firstDifference n (lo + mid) (mid + hi))) := by
  some_auto fuel 0

-- Let the goal select a witness theorem from the imported sorting
-- contracts. The input certificate fixes the otherwise unknown fuel.
theorem byte_order (xs : List UInt8) (n : Nat) (ok : Sort.checked_order xs n = true) :
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (· ≤ ·)) ∧
      Returns Sort.order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
        [.present (.buffer (.int .u8) (.bytes ys))] := by
  some_auto fuel 0

run_cmd Elab.Command.liftCoreM do
  uses ``depth ``Sort.depthLimit_correct
  uses ``power ``StableSort.nodePower_correct
  uses ``byte_order ``Sort.checked_order_sound

end ProofReuse
