import Examples.Contracts.Algorithm.StableSort.Tree

/-!
Ordering and every equal-key subsequence determine the complete result.
This gives an independent specification for all natural merge schedules.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

variable {α : Type} {f : α → Nat} {xs ys : List α}

theorem MergeTree.canonical (tree : MergeTree f xs ys) :
    ys = xs.mergeSort (fun a b => decide (f a ≤ f b)) :=
  (SomeLang.Std.Algorithm.eq_reference_iff f xs ys).mpr tree.correct

theorem powerSort_eq_mergeSort (f : α → Nat) (xs : List α) :
    powerSort f xs = xs.mergeSort (fun a b => decide (f a ≤ f b)) :=
  (powerSort_tree f xs).canonical

end SomeLang.Examples.Contracts.Algorithm.StableSort
