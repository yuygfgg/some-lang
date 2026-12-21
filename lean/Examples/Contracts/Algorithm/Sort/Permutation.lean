import SomeLang.Bytes.Mutate

/-! Permuting a borrowed subrange preserves the full buffer's multiset. -/

namespace SomeLang.Examples.Contracts.Algorithm.Sort

theorem byteOverwrite_perm {xs ys : List UInt8} {start len : Nat}
    (h : ys.Perm (byteSlice xs start len)) : (byteOverwrite xs start ys).Perm xs := by
  have part : byteSlice xs start len = (xs.drop start).take ys.length := by
    rw [h.length_eq, byteSlice, List.take_eq_take_iff, List.length_take]
    omega
  rw [part] at h
  have result := (h.append_right ((xs.drop start).drop ys.length)).append_left (xs.take start)
  rw [byteOverwrite, List.append_assoc, ← List.drop_drop]
  simpa only [List.take_append_drop] using result

end SomeLang.Examples.Contracts.Algorithm.Sort
