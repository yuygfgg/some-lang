import SomeLang

/-!
Time a range proof and a nonlinear path refutation on the same MIR.
The assertion checks a product during the initial invocation.
-/

namespace SomeLang.Bench.SMT
open SomeLang.Runtime SomeLang.Proof

private def consecutive (lower : Int) : Program where
  entry := 0
  layouts := []
  bodies := [{
    locals := [⟨.int .i8, .parameter⟩, ⟨.bool, .temporary⟩, ⟨.bool, .temporary⟩,
      ⟨.int .i8, .temporary⟩, ⟨.int .i8, .temporary⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 6
    blocks := [
      ⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4, .storageLive 5, .storageLive 6,
        .binary .lt (.constant (.int .i8 (-11))) (.local 0) 1], .branch (.local 1) 1 3⟩,
      ⟨[.binary .lt (.local 0) (.constant (.int .i8 11)) 2], .branch (.local 2) 2 3⟩,
      ⟨[.proofStart 0, .binary .add (.local 0) (.constant (.int .i8 1)) 3,
        .binary .mul (.local 0) (.local 3) 4,
        .binary .le (.constant (.int .i8 lower)) (.local 4) 5,
        .proofAssert 0 (.local 5)], .ret⟩,
      ⟨[], .ret⟩]
  }]

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option trace.some_auto true
set_option crush.profile true

-- Independent interval endpoints suffice to prove the weak lower bound.
set_option someLang.proof.smtBudgetMs 0 in
#time theorem range : AssertionHolds (consecutive (-110)) 0 := by some_auto

-- No integer lies strictly between -1 and 0.
#time theorem nonnegative : AssertionHolds (consecutive 0) 0 := by some_auto

#check_mir_proof range : AssertionHolds (consecutive (-110)) 0
#check_mir_proof nonnegative : AssertionHolds (consecutive 0) 0

-- The solver must leave a real failure reachable at zero.
example : True := by
  fail_if_success have : AssertionHolds (consecutive 1) 0 := by some_auto
  trivial

example : Assertion.inspectWith (.none 0 0) (consecutive 1) 32 {} [.int .i8 0] =
    some (.failed (.assertionFailed 0)) := by decide +kernel

end SomeLang.Bench.SMT
