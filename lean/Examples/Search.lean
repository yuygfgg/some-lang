import SomeLang.Compiler
import SomeLang.Proof
import SomeLang.Bytes

/-!
Search immutable byte slices. Each input length must fit usize. The
single-byte search agrees with List.idxOf?.
-/

namespace SomeLang.Examples.Search
open SomeLang SomeLang.Proof

-- search.lang:3:1
-- fn first_byte(data: &[u8], target: u8) -> Option<usize>
some_lang firstByte from "search.lang" function "first_byte"

/-- Encode Lean's first occurrence with the result layout of first_byte. -/
def firstResult (data : List UInt8) (target : UInt8) : Value :=
  match data.idxOf? target with
  | some i => .aggregate firstByte.resultLayout (some firstByte.tags.Option.Some)
      (.present (.int .usize i) .nil)
  | none => .aggregate firstByte.resultLayout (some firstByte.tags.Option.None) .nil

def Missed (data : List UInt8) (target : UInt8) (n : Nat) : Prop :=
  ∀ i, i < n → byteAt data i ≠ target.toNat

private theorem at_eq {data : List UInt8} {target : UInt8} {i : Nat} (inside : i < data.length) :
    byteAt data i = target.toNat ↔ data[i] = target := by
  simp [byteAt, inside, Int.ofNat_inj, UInt8.toNat_inj]

theorem found {data : List UInt8} {target : UInt8} {i : Nat}
    (inside : i < data.length) (before : Missed data target i)
    (hit : byteAt data i = target.toNat) : data.idxOf? target = some i := by
  refine List.idxOf?_eq_some_iff.mpr ⟨inside, (at_eq inside).mp hit, ?_⟩
  intro j earlier same
  exact before j earlier ((at_eq (by omega)).mpr same)

theorem absent {data : List UInt8} {target : UInt8}
    (all : Missed data target data.length) : data.idxOf? target = none := by
  apply List.idxOf?_eq_none_iff.mpr
  intro mem
  obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp mem
  exact all i inside ((at_eq inside).mpr same)

theorem empty (target : Int) (fits : IntTy.u8.inRange target) :
    Returns firstByte [.bytes [], .int .u8 target] (firstResult [] 0) := by
  mir_vcg

open Lean in
run_cmd do
  for xs in [[], [0, 0, 0], [99, 97, 99, 97, 111], [255, 128, 255]] do
    for b in [(0 : UInt8), 97, 98, 99, 128, 255] do
      let result := execute firstByte [.bytes xs, .int .u8 b.toNat] 512
      unless result == .stopped (.returned (firstResult xs b)) do
        throwError "unexpected first occurrence of {b} in {xs}"

end SomeLang.Examples.Search
