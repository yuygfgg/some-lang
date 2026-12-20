import SomeLang.Std.Algorithm.Reverse

/-! One instantiation of the sorting routines and their unsigned comparator. -/

namespace SomeLang.Std.Algorithm.Sort

open SomeLang.Proof

some_lang order from "../sort.lang" function "order"

def sortBy : Program := {order with entry := order.functions.sort_by}
def partitionRuns : Program := {order with entry := order.functions.partition_runs}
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

end SomeLang.Std.Algorithm.Sort
