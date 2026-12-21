import Examples.Contracts.Algorithm.Sort.Image
import Examples.Contracts.Algorithm.Sort.Move
import Examples.Contracts.Algorithm.Sort.RuntimeDepth
import Examples.Contracts.Algorithm.Sort.Scan
import SomeLang.Proof.Result

/-!
The list algorithm is correct for all inputs. Each execution certificate
checks a concrete input and fuel bound against the captured runtime graph.
-/

namespace SomeLang.Examples.Contracts.Algorithm.Sort
open SomeLang.Proof

/-- Compare the actual exclusive update with the forward partition model. -/
def checked_order (xs : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute order [.uniqueSlice (.int .u8) (.bytes xs)] fuel).observe =
    .stopped (.returned .unit [.present (.buffer (.int .u8) (.bytes (Model.ipnsort .lomuto xs)))]))

/-- Keep the model output reducible for proofs about concrete inputs. -/
theorem checked_order_model (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes (Model.ipnsort .lomuto xs)))] :=
  ⟨fuel, of_decide_eq_true ok⟩

theorem checked_order_exact (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes (sorted xs)))] := by
  rw [← Model.ipnsort_correct .lomuto]
  exact checked_order_model xs fuel ok

theorem checked_order_sound (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (· ≤ ·)) ∧
      Returns order [.uniqueSlice (.int .u8) (.bytes xs)] .unit
        [.present (.buffer (.int .u8) (.bytes ys))] :=
  ⟨sorted xs, sorted_correct xs, checked_order_exact xs fuel ok⟩

namespace Move

def arrayValue (xs : List UInt8) : Value := .array recordTy xs.length (records xs)

/-- The owner-moving specialization returns a complete owned array. -/
def checked_order (xs : List UInt8) (fuel : Nat) : Bool :=
  decide ((Runtime.execute order [arrayValue xs] fuel).observe =
    .stopped (.returned (arrayValue (Model.ipnsort .hoare xs))))

theorem checked_order_model (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [arrayValue xs] (arrayValue (Model.ipnsort .hoare xs)) :=
  ⟨fuel, of_decide_eq_true ok⟩

theorem checked_order_exact (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    Returns order [arrayValue xs] (arrayValue (sorted xs)) := by
  rw [← Model.ipnsort_correct .hoare]
  exact checked_order_model xs fuel ok

theorem checked_order_sound (xs : List UInt8) (fuel : Nat) (ok : checked_order xs fuel = true) :
    ∃ ys : List UInt8, (ys.Perm xs ∧ ys.Pairwise (· ≤ ·)) ∧
      Returns order [arrayValue xs] (arrayValue ys) :=
  ⟨sorted xs, sorted_correct xs, checked_order_exact xs fuel ok⟩

end Move
end SomeLang.Examples.Contracts.Algorithm.Sort
