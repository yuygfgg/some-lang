import SomeLang.Compiler
import SomeLang.Proof

/-!
The first function moves a field out of a record before matching the tag.
The second constructs a tuple and matches an `Option` value. Both proofs
quantify over the full range of their signed arguments.
-/

namespace SomeLang.Examples.Variants

open SomeLang.Proof

some_lang applyUpdate from "variants.lang" function "apply_update"
some_lang minimum from "variants.lang" function "minimum"

theorem applyUpdate_correct (current proposed : Int)
    (hc : IntTy.i64.inRange current) (hp : IntTy.i64.inRange proposed) :
    Returns applyUpdate [.int .i64 current, .int .i64 proposed]
      (.int .i64 (if proposed ≥ 0 then proposed else current)) := by
  mir_vcg

theorem minimum_correct (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Returns minimum [.int .i64 x, .int .i64 y] (.int .i64 (min x y)) := by
  mir_vcg

end SomeLang.Examples.Variants
