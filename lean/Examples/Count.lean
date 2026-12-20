import SomeLang.Compiler
import SomeLang.Proof

/-!
The compiler labels the loop headers of the checked MIR in `count.lang`.
Only the original argument and the mutable binding need logical names.
-/

namespace SomeLang.Examples.Count

open SomeLang.Proof

-- count.lang:1:1
-- fn count(n: i64) -> i64
some_lang count from "count.lang" function "count"

-- count.lang:9:1
-- fn count_twice(n: i64) -> i64
some_lang countTwice from "count.lang" function "count_twice"

-- count.lang:14:1
-- fn drain(n: i64) -> i64
some_lang drain from "count.lang" function "drain"

-- count.lang:22:1
-- fn recursive(n: i64) -> i64
some_lang recursive from "count.lang" function "recursive"

-- count.lang:27:1
-- fn nested(n: i64) -> i64
some_lang nested from "count.lang" function "nested"

def counting (n : Int) : Plan Int :=
  Plan.named count.loop0
    (fun i => [(count.locals.i, .int .i64 i), (count.locals.n, .int .i64 n)])
    (fun i => 0 ≤ i ∧ i ≤ max n 0)
    (fun i => (max n 0 - i).toNat)

theorem count_correct (n : Int) (hn : IntTy.i64.inRange n) :
    Returns count [.int .i64 n] (.int .i64 (max n 0)) := by
  mir_vcg (counting n)

-- Check the complete body after assigning its index in the caller.
theorem count_in_caller (n : Int) (hn : IntTy.i64.inRange n) :
    Returns {countTwice with entry := countTwice.functions.count}
      [.int .i64 n] (.int .i64 (max n 0)) := by
  exact (count_correct n hn).reuse

theorem countTwice_correct (n : Int) (hn : IntTy.i64.inRange n) :
    Returns countTwice [.int .i64 n] (.int .i64 (max n 0)) := by
  mir_vcg using [count_correct]

-- Negative inputs can run forever. No rank is necessary to show that
-- every finite execution that stops returns zero.
theorem drain_safe (n : Int) (hn : IntTy.i64.inRange n) :
    Safe drain [.int .i64 n] (fun o => o = .returned (.int .i64 0)) := by
  mir_vcg (Plan.loop drain.loop0
    (fun i => [.int .i64 n, .int .i64 i])
    IntTy.i64.inRange)

theorem drain_returns (n : Int) (hn : IntTy.i64.inRange n) (nonneg : 0 ≤ n) :
    Returns drain [.int .i64 n] (.int .i64 0) := by
  mir_vcg (Plan.loop drain.loop0
    (fun i => [.int .i64 n, .int .i64 i])
    (fun i => 0 ≤ i ∧ i ≤ n)
    Int.toNat)

-- For negative inputs the loop preserves its initial value. Every finite
-- prefix must still be running because no stop satisfies False.
theorem drain_negative (n : Int) (hn : IntTy.i64.inRange n) (negative : n < 0) (fuel : Nat) :
    ∃ s, execute drain [.int .i64 n] fuel = .running s := by
  have ongoing : Safe drain [.int .i64 n] (fun _ => False) := by
    mir_vcg (Plan.named drain.loop0
      (fun _ : Unit => [(drain.locals.i, .int .i64 n), (drain.locals.n, .int .i64 n)])
      (fun _ => True))
  cases result : execute drain [.int .i64 n] fuel with
  | running state => exact ⟨state, rfl⟩
  | stopped outcome => exact False.elim (ongoing.result result)

-- A recursive call may use the induction hypothesis only after proving
-- that its own input has a smaller measure.
theorem recursive_correct (n : Int) (hn : IntTy.i64.inRange n) :
    Returns recursive [.int .i64 n] (.int .i64 (max n 0)) := by
  generalize remaining : n.toNat = k
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    have smaller (m : Int) (hm : IntTy.i64.inRange m) (progress : m.toNat < k) :
        Returns recursive [.int .i64 m] (.int .i64 (max m 0)) :=
      ih m.toNat progress m hm rfl
    mir_vcg using [smaller]

-- The outer and inner loops have different state parameters. Four rank
-- units cover entry into the inner loop, two increments, and one exit.
def nestedCounting (n : Int) : Plan (Int ⊕ (Int × Int)) :=
  let outer := Plan.loop nested.loop0
    (fun i => [.int .i64 n, .int .i64 i, .int .i64 0])
    (fun i => 0 ≤ i ∧ i ≤ max n 0)
    (fun i => 4 * (max n 0 - i).toNat + 3)
  let inner := Plan.loop nested.loop1
    (fun ij : Int × Int => [.int .i64 n, .int .i64 ij.1, .int .i64 ij.2])
    (fun ij => 0 ≤ ij.1 ∧ ij.1 < n ∧ 0 ≤ ij.2 ∧ ij.2 ≤ 2)
    (fun ij => 4 * (max n 0 - ij.1).toNat + (2 - ij.2).toNat)
  outer.join inner

theorem nested_correct (n : Int) (hn : IntTy.i64.inRange n) :
    Returns nested [.int .i64 n] (.int .i64 (max n 0)) := by
  mir_vcg (nestedCounting n)

end SomeLang.Examples.Count
