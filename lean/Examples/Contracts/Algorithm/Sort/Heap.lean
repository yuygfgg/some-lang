import Examples.Contracts.Algorithm.Sort.Base

/-!
The fallback returns its comparator and permutes the slice. The final
insertion pass of sort_by can use this guarantee without a heap invariant.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

open SomeLang.Proof
open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm

private abbrev Heap := Int × Int × List UInt8

private def bounds (xs : List UInt8) (s : Heap) : Prop :=
  let (stop, start, ys) := s
  0 ≤ stop ∧ stop ≤ xs.length ∧ 0 ≤ start ∧ start ≤ stop ∧
    ys.length = xs.length ∧ ys.Perm xs

private def values (s : Heap) : List Value :=
  let (stop, start, ys) := s
  [.uniqueSlice (.int .u8) (.bytes ys), compareBytes, .int .usize stop, .int .usize start]

-- Each outer iteration reduces end + start. A sift moves to a larger
-- index, so it cannot take more than one full slice of steps.
private def outerRank (s : Heap) : Nat :=
  let (stop, start, _) := s
  2^64 * (stop + start).toNat

private def sift (xs : List UInt8) : Plan (Heap ⊕ Heap × Int) :=
  Plan.join
    (Plan.loop order.functions.heap_sort.loop0 values (bounds xs) outerRank)
    (Plan.loop order.functions.heap_sort.loop1
      (fun s => values s.1 ++ [.int .usize s.2])
      (fun s => bounds xs s.1 ∧ 0 ≤ s.2 ∧ s.2 < s.1.1)
      (fun s => outerRank s.1 + (s.1.1 - s.2).toNat))

attribute [local simp] bounds outerRank

private def heapPost (xs : List UInt8) (out : Outcome) : Prop :=
  ∃ ys : List UInt8, out = .returned compareBytes [.present (.buffer (.int .u8) (.bytes ys))] ∧
    ys.Perm xs

private theorem afterSwap {i j : Nat} {xs ys : List UInt8}
    (eq : ys.Perm xs) (hi : i < ys.length) (hj : j < ys.length) :
    (swapAt ys i j).Perm xs := (swapAt_perm hi hj).trans eq

set_option maxRecDepth 4096

private theorem start (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    (sift xs).entry heapSort [.uniqueSlice (.int .u8) (.bytes xs), compareBytes] (heapPost xs) := by
  unfold compareBytes
  mir_vcg_phase

set_option maxHeartbeats 500000 in
private theorem outer (xs ys : List UInt8) (size : IntTy.usize.inRange xs.length) (stop lo : Int) :
    (sift xs).transition heapSort (heapPost xs) (.inl (stop, lo, ys)) := by
  mir_vcg_phase using [swap_correct]
  all_goals repeat' apply And.intro
  all_goals first | omega | (apply afterSwap <;> first | omega | grind)

set_option maxHeartbeats 1100000 in
private theorem inner (xs ys : List UInt8) (size : IntTy.usize.inRange xs.length) (stop lo root : Int) :
    (sift xs).transition heapSort (heapPost xs) (.inr ((stop, lo, ys), root)) := by
  mir_vcg_phase using [less_correct, swap_correct]
  all_goals repeat' apply And.intro
  all_goals first | omega | (apply afterSwap <;> first | omega | grind)

theorem heapSort_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    ∃ ys : List UInt8, ys.Perm xs ∧
      Returns heapSort [.uniqueSlice (.int .u8) (.bytes xs), compareBytes] compareBytes
        [.present (.buffer (.int .u8) (.bytes ys))] := by
  apply Returns.exists_of_total
  refine (sift xs).phases (start xs size) ?_
  rintro (⟨stop, lo, ys⟩ | ⟨⟨stop, lo, ys⟩, root⟩)
  · exact outer xs ys size stop lo
  · exact inner xs ys size stop lo root

end SomeLang.Examples.Contracts.Algorithm.Sort
