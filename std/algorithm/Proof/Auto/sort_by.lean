import SomeLang.Std.Algorithm.Calls
import SomeLang.Std.Algorithm.DepthLimit

namespace SomeLang.Std.Algorithm
open Runtime.Assertion

@[some_contract "algorithm::sort_by"]
theorem sort_by_checked :
    Summary (checkSort integerKey false 2048 depthLimitChunk) (Effect integerKey false) :=
  checkedSort integerKey 2048 false depthLimitChunk

end SomeLang.Std.Algorithm
