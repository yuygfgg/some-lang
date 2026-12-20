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

private theorem found {data : List UInt8} {target : UInt8} {i : Nat}
    (inside : i < data.length) (before : Missed data target i)
    (hit : byteAt data i = target.toNat) : data.idxOf? target = some i := by
  refine List.idxOf?_eq_some_iff.mpr ⟨inside, (at_eq inside).mp hit, ?_⟩
  intro j earlier same
  exact before j earlier ((at_eq (by omega)).mpr same)

private theorem absent {data : List UInt8} {target : UInt8}
    (all : Missed data target data.length) : data.idxOf? target = none := by
  apply List.idxOf?_eq_none_iff.mpr
  intro mem
  obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp mem
  exact all i inside ((at_eq inside).mpr same)

attribute [local cbv_opaque] firstResult Missed UInt8.toNat

def searching (data : List UInt8) (target : UInt8) : Plan Int :=
  Plan.named firstByte.loop0
    (fun i => [(firstByte.locals.i, .int .usize i),
               (firstByte.locals.data, .bytes data),
               (firstByte.locals.target, .int .u8 target.toNat)])
    (fun i => 0 ≤ i ∧ i ≤ data.length ∧ Missed data target i.toNat)
    (fun i => data.length - i.toNat)

theorem firstByte_correct (data : List UInt8) (target : UInt8)
    (size : IntTy.usize.inRange data.length) :
    Returns firstByte [.bytes data, .int .u8 target.toNat] (firstResult data target) := by
  have byteBound := UInt8.toNat_lt target
  mir_vcg (searching data target) with cursor
  · simp [Missed]
  · have active : 0 ≤ cursor ∧ cursor < data.length := by assumption
    have inside := (Int.toNat_lt active.1).mpr active.2
    have hit : data.idxOf? target = some cursor.toNat := found inside (by grind) (by assumption)
    simp only [firstResult, hit, Int.toNat_of_nonneg active.1]
    rfl
  · grind [Missed]
  · have miss : data.idxOf? target = none := absent (by grind [Missed])
    rw [firstResult, miss]
    rfl

end SomeLang.Examples.Search
