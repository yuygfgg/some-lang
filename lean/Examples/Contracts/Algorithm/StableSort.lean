import Examples.Contracts.Algorithm.StableSort.Canonical
import Examples.Contracts.Algorithm.StableSort.Image
import Examples.Contracts.Algorithm.StableSort.RuntimePower
import Examples.Contracts.Algorithm.StableSort.TreeState
import Examples.Contracts.Algorithm.StableSort.Workspace
import SomeLang.Proof.Result

/-!
The generic list algorithm sorts by any natural-valued key. The captured
byte comparator uses the high nibble as a key and the low nibble as a tag.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort
open SomeLang.Proof

/-- A certificate succeeds only on a complete return with the expected
exclusive update. A timeout or an unreadable result fails the check. -/
def checked_order (xs : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute order [.uniqueSlice (.int .u8) (.bytes xs)] fuel).observe =
    .stopped (.returned .unit [.present (.buffer (.int .u8) (.bytes (powerSort key xs)))]))

/-- Keep the model output reducible for proofs about concrete inputs. -/
theorem checked_order_model (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes (powerSort key xs)))] :=
  ⟨fuel, of_decide_eq_true ok⟩

theorem checked_order_exact (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes
        (xs.mergeSort (fun a b => decide (key a ≤ key b)))))] := by
  rw [← powerSort_eq_mergeSort]
  exact checked_order_model xs fuel ok

/-- For the checked input the runtime returns an ordered permutation.
Every key retains the original sequence of complete records. -/
theorem checked_order_sound (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (fun a b => key a ≤ key b) ∧
      (∀ k, ys.filter (fun a => key a == k) = xs.filter (fun a => key a == k)) ∧
      SomeLang.Std.Algorithm.OriginalIndices key xs ys) ∧
      Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
        [.present (.buffer (.int .u8) (.bytes ys))] := by
  obtain ⟨ordered, keep⟩ := reference_correct key xs
  exact ⟨_, ⟨keep.perm, ordered, keep.stable, keep.originalIndices ordered⟩,
    checked_order_exact xs fuel ok⟩

end SomeLang.Examples.Contracts.Algorithm.StableSort
