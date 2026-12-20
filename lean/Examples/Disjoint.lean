import SomeLang.Compiler
import SomeLang.Machine.Loans.Lemmas
import SomeLang.Proof

/-!
Swap the two outer elements through simultaneous exclusive borrows.
Returning the whole array also checks that both loans have ended.
-/

namespace SomeLang.Examples.Disjoint
open SomeLang.Proof

-- disjoint.lang:1:1
-- fn swap_ends(a: i64, b: i64, c: i64) -> [i64; 3]
some_lang swapEnds from "disjoint.lang" function "swap_ends"

def triple (x y z : Int) : Value :=
  .aggregate swapEnds.resultLayout none (.ofList [.int .i64 x, .int .i64 y, .int .i64 z])

/-- The two exclusive views can coexist at any split point. -/
theorem adjacent_borrows (array : Address) (left right : Nat) :
    Machine.loanConflict ⟨.slice array 0 left, .exclusive, []⟩
      (.slice array left right) .exclusive none true = none := by
  apply Machine.borrow_disjoint
  simpa using Machine.adjacent_slices array 0 left right

theorem swapEnds_correct (x y z : Int) (hx : IntTy.i64.inRange x)
    (hy : IntTy.i64.inRange y) (hz : IntTy.i64.inRange z) :
    Returns swapEnds [.int .i64 x, .int .i64 y, .int .i64 z] (triple z y x) := by
  mir_vcg

end SomeLang.Examples.Disjoint
