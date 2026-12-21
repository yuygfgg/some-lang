import SomeLang.Bytes

/-!
The high nibble is the comparison key. The low nibble identifies distinguishable
records with the same key. Stability compares the complete records for each key.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

def key (x : UInt8) : Nat := x.toNat / 16

def combine (xs : List UInt8) (mid : Nat) : List UInt8 :=
  (xs.take mid).merge (xs.drop mid) (fun a b => decide (key a ≤ key b))

theorem combine_perm (xs : List UInt8) (mid : Nat) : (combine xs mid).Perm xs := by
  unfold combine
  apply (List.merge_perm_append _).trans
  simp

@[simp] theorem combine_length (xs : List UInt8) (mid : Nat) :
    (combine xs mid).length = xs.length := (combine_perm xs mid).length_eq

end SomeLang.Examples.Contracts.Algorithm.StableSort
