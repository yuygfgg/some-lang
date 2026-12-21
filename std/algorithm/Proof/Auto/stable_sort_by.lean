import SomeLang.Std.Algorithm.Calls
import SomeLang.Std.Algorithm.NodePower

namespace SomeLang.Std.Algorithm
open Runtime.Assertion

@[some_contract "algorithm::stable_sort_by"]
theorem stable_sort_by_checked :
    Summary (checkSort integerKey true 4096 nodePowerChunk) (Effect integerKey true) :=
  checkedSort integerKey 4096 true nodePowerChunk

end SomeLang.Std.Algorithm
