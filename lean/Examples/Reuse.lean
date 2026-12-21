import Examples.Contracts.Ascii.Scalar
import Examples.Manual

/-!
Use imported entry theorems with new hypotheses. At zero fuel the
interpreter cannot supply a return value. The proofs rely on the
registered theorems and establish their premises in the caller.
-/

namespace SomeLang.Examples.Reuse
open SomeLang.Proof SomeLang.Examples.Contracts

theorem keep_byte (x : Int) (byte : IntTy.u8.inRange x) :
    Returns Manual.keep [.int .i64 x] (.int .i64 x) := by
  have fits : IntTy.i64.inRange x := by simp at *; omega
  some_auto fuel 0

theorem lower_digit (x : Int) (digit : 48 ≤ x ∧ x ≤ 57) :
    Returns Ascii.lower [.int .u8 x] (.int .u8 x) := by
  have fits : IntTy.u8.inRange x := by simp; omega
  have unchanged : Ascii.toLower x = x := by simp [Ascii.toLower]; omega
  suffices h : Returns Ascii.lower [.int .u8 x] (.int .u8 (Ascii.toLower x)) by
    rwa [unchanged] at h
  some_auto fuel 0

-- This caller has its own body numbers and its own heap. Its execution
-- cannot use a theorem about an isolated entry as a call transition.
some_lang client from "reuse.lang" function "main"
#guard execute client [] 10000 == .stopped (.returned .unit)

end SomeLang.Examples.Reuse
