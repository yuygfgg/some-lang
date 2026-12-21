import Examples.Contracts.Algorithm.Sort.State

/-! Detect the longest initial run and preserve its direction. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Main

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem start (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    (plan xs).entry sortBy (input xs) (post xs) := by
  unfold input compareBytes
  mir_vcg_phase using [less_correct]
  · have short : (xs.length : Int) < 2 := by assumption
    exact congrArg Fields.bytes (sorted_tiny (by omega))
  · exact initial_run xs

theorem scan (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (i : Int) (flag : Bool) :
    (plan xs).transition sortBy (post xs) (.inl (i, flag)) := by
  mir_vcg_phase using [less_correct]
  all_goals
    have more : 0 ≤ i ∧ i < (xs.length : Int) := by assumption
    first
    | refine ⟨by omega, by omega, ?_⟩
      rw [show (i + 1).toNat = i.toNat + 1 by omega]
      exact Run.advance (by grind) (by omega) (by grind)
    | right
      have current : Run xs i.toNat flag := by grind
      exact current.interrupted (by omega) (by omega) (by grind)

end SomeLang.Examples.Contracts.Algorithm.Sort.Main
