import Examples.Contracts.Algorithm.StableSort.Order
import SomeLang.Std.Algorithm.Stability

/-! Specialize the generic ordering and stability properties to tagged bytes. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

export SomeLang.Std.Algorithm (OrderedBy Preserves normalizeDescending stableMerge orderedMerge
  reference_correct indexedSort indexedSort_correct)

abbrev Ordered := OrderedBy key
abbrev Stable := Preserves key

theorem combine_correct {data : List UInt8} {mid : Nat} (l : Ordered (data.take mid))
    (r : Ordered (data.drop mid)) :
    Ordered (combine data mid) ∧ Stable data (combine data mid) := by
  refine ⟨orderedMerge l r, ?_⟩
  simpa only [List.take_append_drop, Stable, combine] using stableMerge (ys := data.drop mid) l

end SomeLang.Examples.Contracts.Algorithm.StableSort
