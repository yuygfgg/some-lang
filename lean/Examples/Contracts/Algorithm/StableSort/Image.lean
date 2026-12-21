import SomeLang.Compiler

/-! The high nibble supplies the key. The low nibble distinguishes equal keys. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

some_lang order from "../stable.lang" function "stable_order"

def stableSortBy : Runtime.Program := {order with entry := order.functions.stable_sort_by}
def normalizeRun : Runtime.Program := {order with entry := order.functions.normalize_run}
def mergeDestinations : Runtime.Program := {order with entry := order.functions.merge_destinations}
def applyDestinations : Runtime.Program := {order with entry := order.functions.apply_destinations}
def mergeRuns : Runtime.Program := {order with entry := order.functions.merge_runs}
def powerTree : Runtime.Program := {order with entry := order.functions.power_tree}
def nodePower : Runtime.Program := {order with entry := order.functions.node_power}
def less : Runtime.Program := {order with entry := order.functions.closure0}
def compareBytes : Value :=
  .aggregate order.functions.closure0.layout (some order.functions.closure0.tag) .nil

end SomeLang.Examples.Contracts.Algorithm.StableSort
