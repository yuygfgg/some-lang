import Examples.Contracts.Algorithm.Reverse

/-! One instantiation of the sorting routines and their unsigned comparator. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

open SomeLang.Proof

-- ../sort.lang:3:8
-- fn order(data: &mut [u8]) -> void
some_lang order from "../sort.lang" function "order"

-- ../../../../../std/algorithm/algorithm.lang:124:8
-- fn sort_by<T: swap>(data: &mut [T], @less: fn(&T, &T) -> bool) -> void
def sortBy : Program := {order with entry := order.functions.sort_by}

-- ../../../../../std/algorithm/algorithm.lang:58:1
-- fn partition_runs<T: swap>(data: &mut [T], @lo: usize, @hi: usize, @depth: usize, small: usize, @less: fn(&T, &T) -> bool) -> fn(&T, &T) -> bool
def partitionRuns : Program := {order with entry := order.functions.partition_runs}

-- ../../../../../std/algorithm/algorithm.lang:32:1
-- fn heap_sort<T: swap>(data: &mut [T], @less: fn(&T, &T) -> bool) -> fn(&T, &T) -> bool
def heapSort : Program := {order with entry := order.functions.heap_sort}

def less : Program := {order with entry := order.functions.closure0}

def compareBytes : Value :=
  .aggregate order.functions.closure0.layout (some order.functions.closure0.tag) .nil

theorem less_correct (a b : Int) (ha : IntTy.u8.inRange a) (hb : IntTy.u8.inRange b) :
    Returns less [.unique compareBytes, .frozen (.int .u8 a), .frozen (.int .u8 b)]
      (.bool (decide (a < b))) [.present compareBytes] := by
  unfold compareBytes
  mir_vcg

theorem swapAt_perm {xs : List UInt8} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (swapAt xs i j).Perm xs := by
  have step := Array.swap_perm (xs := xs.toArray) (i := i) (j := j)
    (by simpa using hi) (by simpa using hj)
  simpa [swapAt, hi, hj] using Array.perm_iff_toList_perm.mp step

end SomeLang.Examples.Contracts.Algorithm.Sort
