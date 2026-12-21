import SomeLang.Compiler

/-! Capture the owner-moving specialization with noncopyable records. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Move

some_lang order from "../../move.lang" function "move_order"

def sortBy : Runtime.Program := {order with entry := order.functions.sort_by}
def less : Runtime.Program := {order with entry := order.functions.closure0}
def swap : Runtime.Program := {order with entry := order.functions.swap}
def exchange : Runtime.Program := {order with entry := order.functions.exchange}
def partitionBy : Runtime.Program := {order with entry := order.functions.partition}

def compareBytes : Value :=
  .aggregate order.functions.closure0.layout (some order.functions.closure0.tag) .nil

def indexResult (i : Int) : Value :=
  .aggregate order.functions.partition.resultLayout none (.ofList [.int .usize i, compareBytes])

def recordTy : Ty := .aggregate order.layouts.Record

def record (x : Int) : Value :=
  .aggregate order.layouts.Record none (.present (.int .u8 x) .nil)

def records (xs : List UInt8) : Fields :=
  .ofList (xs.map fun x => record x.toNat)

end SomeLang.Examples.Contracts.Algorithm.Sort.Move
