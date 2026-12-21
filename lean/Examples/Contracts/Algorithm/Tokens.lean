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

-- fn exchange<T>(left: &mut T, right: &mut T) -> void
theorem exchange_correct (x y : Int) (hx : IntTy.i64.inRange x) (hy : IntTy.i64.inRange y) :
    Returns {swapTokens with entry := swapTokens.functions.exchange}
      [.unique (token x), .unique (token y)] .unit [.present (token y), .present (token x)] := by
  unfold token
  mir_vcg

-- A split at the end permits an empty suffix. A read at that index
-- must still fail. Exercise both argument orders and the equal-index case.
open Lean in
run_cmd do
  for i in [:4] do
    for j in [:4] do
      let result := execute swapTokens [.int .i64 5, .int .i64 9, .int .usize i, .int .usize j] 512
      if i < 2 && j < 2 then
        let expected := if i == j then pair 5 9 else pair 9 5
        unless result == .stopped (.returned expected) do
          throwError "wrong exchange at {i}, {j}"
      else
        unless result matches .stopped (.failed _ (.abort .boundsFailure)) do
          throwError "expected bounds failure at {i}, {j}"

end SomeLang.Examples.Contracts.Algorithm.Tokens
