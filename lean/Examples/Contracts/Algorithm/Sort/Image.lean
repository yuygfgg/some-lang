import SomeLang.Compiler

/-! Capture the standard unsigned comparator and its concrete sort graph. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

some_lang order from "../sort.lang" function "order"

-- All entries refer to the same captured graph and closure layout.
def sortBy : Runtime.Program := {order with entry := order.functions.sort_by}
def depthLimit : Runtime.Program := {order with entry := order.functions.depth_limit}
def quickSort : Runtime.Program := {order with entry := order.functions.quick_sort}
def choosePivot : Runtime.Program := {order with entry := order.functions.choose_pivot}
def median3 : Runtime.Program := {order with entry := order.functions.median3}
def partitionBy : Runtime.Program := {order with entry := order.functions.partition}
def insertionSort : Runtime.Program := {order with entry := order.functions.insertion_sort}
def heapSort : Runtime.Program := {order with entry := order.functions.heap_sort}
def less : Runtime.Program := {order with entry := order.functions.closure0}

def compareBytes : Value :=
  .aggregate order.functions.closure0.layout (some order.functions.closure0.tag) .nil

/-- The pivot, partition and sample routines all return an index and the comparator. -/
def indexResult (i : Int) : Value :=
  .aggregate order.functions.partition.resultLayout none (.ofList [.int .usize i, compareBytes])

end SomeLang.Examples.Contracts.Algorithm.Sort
