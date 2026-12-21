import Examples.Reuse

/-!
Check that the downstream proofs use the library contracts. A proof by
inlining would establish the same statement without testing reuse.
-/

namespace ProofReuse

open Lean SomeLang SomeLang.Proof SomeLang.Examples.Contracts SomeLang.Examples.Reuse

private def uses (name : Name) (expected : List Name) : CoreM Unit := do
  let .thmInfo proof ← getConstInfo name | throwError "expected a theorem, got {name}"
  let dependencies := proof.value.getUsedConstants
  for lemma in expected do
    unless dependencies.contains lemma do
      throwError "{name} does not use {lemma}"

run_cmd Elab.Command.liftCoreM do
  uses ``matches_correct [``Ascii.equalCase_correct, ``Bytes.equalBytes_correct]
  uses ``flip_correct [``Algorithm.reverse_correct, ``Ascii.lower_correct, ``Ascii.isDigit_correct]
  uses ``exchange_correct [``Algorithm.swap_correct]
  uses ``exchange_outside [``Algorithm.swap_outside]
  uses ``findText_correct [``Bytes.findBytes_correct]

-- A user can also select a callee explicitly. The source theorem comes
-- from a generic wrapper. The destination has an extra tuple layout.
example (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns {Examples.Reuse.flip with entry := Examples.Reuse.flip.functions.reverse}
      [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))] :=
  (Algorithm.reverse_correct xs size Examples.Reuse.flip.layouts).restrict.reuse

open scoped SomeLang.ByteUpdates SomeLang.Examples.Contracts.Algorithm SomeLang.Examples.Contracts.Ascii

-- Forget the precise order and keep only the permutation guarantee.
-- The caller must still prove the length check before writing the slice.
private theorem reversePerm (xs : List UInt8) (size : IntTy.usize.inRange xs.length)
    (layouts : List Layout := Algorithm.reverse.layouts) :
    ∃ ys, ys.Perm xs ∧ Returns {Algorithm.reverse with layouts}
      [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes ys))] :=
  ⟨xs.reverse, List.reverse_perm xs, Algorithm.reverse_correct xs size layouts⟩

private theorem flipPerm (xs : List UInt8) (b : Int) (size : IntTy.usize.inRange xs.length)
    (byte : IntTy.u8.inRange b) :
    ∃ ys, ys.Perm xs ∧ Returns Examples.Reuse.flip [.uniqueSlice (.int .u8) (.bytes xs), .int .u8 b]
      (output b) [.present (.buffer (.int .u8) (.bytes ys))] := by
  unfold output
  mir_vcg using [reversePerm, Ascii.lower_correct, Ascii.isDigit_correct]

run_cmd Elab.Command.liftCoreM do
  uses ``flipPerm [``reversePerm, ``Invoke.witness]

end ProofReuse
