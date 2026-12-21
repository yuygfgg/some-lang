import Examples.Contracts.Algorithm.Sort.State

/-! Handle a complete run or transfer to partitioning or insertion. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort.Main

open SomeLang.Proof
open scoped SomeLang.ByteUpdates

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem complete (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (flag : Bool) :
    (plan xs).transition sortBy (post xs) (.inr (.inl (xs.length, flag))) := by
  mir_vcg_phase using [reverse_correct]
  · have run : Run xs xs.length true := by grind
    exact congrArg Fields.bytes (run_sorted (List.reverse_perm _) run.reverse)
  · exact congrArg Fields.bytes (run_sorted (.refl xs) (by grind))

private theorem large (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (i : Int) (flag : Bool)
    (early : i ≠ xs.length) (gt : 16 < xs.length) :
    (plan xs).transition sortBy (post xs) (.inr (.inl (i, flag))) := by
  mir_vcg_phase

@[local cbv_eval, local simp] private theorem reversed_length (xs : List UInt8) (n : Nat) :
    (byteOverwrite xs 0 (byteSlice xs 0 n).reverse).length = xs.length :=
  (byteOverwrite_perm (List.reverse_perm _)).length_eq

private theorem small (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (i : Int) (flag : Bool)
    (early : i ≠ xs.length) (le : xs.length ≤ 16) :
    (plan xs).transition sortBy (post xs) (.inr (.inl (i, flag))) := by
  mir_vcg_phase using [reverse_correct]
  have run : Run xs i.toNat true := by grind
  have bounds : 0 ≤ i ∧ i ≤ (xs.length : Int) := by assumption
  exact ⟨by omega, byteOverwrite_perm (List.reverse_perm _), run.reversePrefix (by omega)⟩

theorem finish (xs : List UInt8) (size : IntTy.usize.inRange xs.length) (i : Int) (flag : Bool) :
    (plan xs).transition sortBy (post xs) (.inr (.inl (i, flag))) := by
  by_cases whole : i = xs.length
  · subst i
    exact complete xs size flag
  by_cases limit : xs.length ≤ 16
  · exact small xs size i flag whole limit
  · exact large xs size i flag whole (by omega)

end SomeLang.Examples.Contracts.Algorithm.Sort.Main
