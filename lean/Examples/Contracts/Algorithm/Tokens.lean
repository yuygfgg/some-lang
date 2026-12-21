import SomeLang.Compiler
import SomeLang.Proof

/-!
The standard swap operation moves two noncopyable records through the
disjoint views returned by split_at. The wrapper exposes their payloads.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Tokens
open SomeLang.Proof

-- swap.lang:7:8
-- fn swap_tokens(a: i64, b: i64, i: usize, j: usize) -> (i64, i64)
some_lang swapTokens from "swap.lang" function "swap_tokens"

-- The noncopyable specialization reborrows two disjoint cells. The
-- exchange function moves both records and restores them in reverse order.
def token (x : Int) : Value :=
  .aggregate swapTokens.layouts.Token none (.present (.int .i64 x) .nil)

def pair (x y : Int) : Value :=
  .aggregate swapTokens.resultLayout none (.ofList [.int .i64 x, .int .i64 y])

-- ../../../../std/algorithm/algorithm.lang:10:1
-- fn exchange<T>(left: &mut T, right: &mut T) -> void
theorem exchange_correct (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Returns {swapTokens with entry := swapTokens.functions.exchange}
      [.unique (token x), .unique (token y)] .unit [.present (token y), .present (token x)] := by
  unfold token
  mir_vcg

theorem swapTokens_correct (x y i j : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hi : 0 ≤ i ∧ i < 2) (hj : 0 ≤ j ∧ j < 2) :
    Returns swapTokens [.int .i64 x, .int .i64 y, .int .usize i, .int .usize j]
      (if i = j then pair x y else pair y x) := by
  have left : i = 0 ∨ i = 1 := by omega
  have right : j = 0 ∨ j = 1 := by omega
  rcases left with rfl | rfl <;> rcases right with rfl | rfl <;>
    mir_vcg using [exchange_correct]

-- A split at the array length yields an empty suffix. A split past
-- the end fails the boundary check. Equal indices also require a read.
theorem swapTokens_outside (x y i j : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hi : IntTy.usize.inRange i) (hj : IntTy.usize.inRange j)
    (outside : 2 ≤ i ∨ 2 ≤ j) :
    Aborts swapTokens [.int .i64 x, .int .i64 y, .int .usize i, .int .usize j] .boundsFailure := by
  mir_vcg

end SomeLang.Examples.Contracts.Algorithm.Tokens
