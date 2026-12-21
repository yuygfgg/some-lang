import Examples.Contracts.Algorithm.StableSort.Route
import Examples.Contracts.Algorithm.StableSort.Apply

/-! The destination scan and the cycle exchanges implement a left-first
merge. The workspace returns to the identity permutation. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

namespace Model

def mergeRuns (xs : List UInt8) (ds : List Nat) (mid : Nat) : List UInt8 × List Nat :=
  applyDestinations xs (mergeDestinations xs ds mid)

theorem mergeRuns_correct {xs : List UInt8} {ds : List Nat} {mid : Nat}
    (len : ds.length = xs.length) (inside : mid ≤ xs.length) :
    mergeRuns xs ds mid = (combine xs mid, List.range xs.length) := by
  rw [mergeRuns, applyDestinations_correct (mergeDestinations_correct len inside), combine_length]

end Model
end SomeLang.Examples.Contracts.Algorithm.StableSort
