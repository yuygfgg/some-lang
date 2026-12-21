import Examples.Contracts.Algorithm.Reverse
import Examples.Contracts.Algorithm.StableSort.Destinations

/-!
The data and destination buffers move together. A position becomes final
when it maps to itself. Each swap makes at least one new position final.
-/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

namespace Cycles

private def Fixed (ds : List Nat) (i : Nat) : Prop :=
  ∀ k, k < i → indexAt ds k = k

private def pending (ds : List Nat) : Nat :=
  (List.range ds.length).countP fun k => indexAt ds k != k

private def exchange (ds : List Nat) (i j : Nat) :=
  (ds.set i (indexAt ds j)).set j (indexAt ds i)

variable {xs ys : List UInt8} {ds : List Nat} {i j : Nat}

private theorem target (arranged : Destinations xs ds ys) (hi : i < xs.length) :
    indexAt ds i < xs.length := by
  apply List.mem_range.mp
  apply arranged.perm.mem_iff.mp
  have inside : i < ds.length := by rwa [arranged.length]
  simp [indexAt, inside]

private theorem readExchange (hi : i < ds.length) (hj : j < ds.length) (k : Nat) :
    indexAt (exchange ds i j) k =
      if j = k then indexAt ds i else if i = k then indexAt ds j else indexAt ds k := by
  simp [exchange, indexAt, List.getElem?_set, hi, hj]
  split
  · rfl
  split <;> rfl

private theorem swapBoth (arranged : Destinations xs ds ys)
    (hi : i < xs.length) (hj : j < xs.length) :
    Destinations (swapAt xs i j) (exchange ds i j) ys := by
  have a : i < ds.length := by rwa [arranged.length]
  have b : j < ds.length := by rwa [arranged.length]
  constructor
  · rw [swapAt_length]
    apply List.Perm.trans _ arranged.perm
    have step := Array.swap_perm (xs := ds.toArray) (i := i) (j := j)
      (by simpa using a) (by simpa using b)
    simpa [exchange, indexAt, a, b] using Array.perm_iff_toList_perm.mp step
  · simpa using arranged.size
  · intro k hk
    rw [swapAt_length] at hk
    rw [get_swap xs i j k hi hj, readExchange a b]
    split
    · exact arranged.get i hi
    split
    · exact arranged.get j hj
    · exact arranged.get k hk

private theorem preserves (hi : i < ds.length) (hj : indexAt ds i < ds.length)
    (move : indexAt ds i ≠ i) (k : Nat) (fixed : indexAt ds k = k) :
    indexAt (exchange ds i (indexAt ds i)) k = k := by
  rw [readExchange hi hj]
  grind

-- Split the range at the newly fixed position. Neither part gains a mismatch.
private theorem fewer {p q : Nat → Bool} {l : List Nat}
    (mono : ∀ k, p k → q k) (inList : j ∈ l) (before : q j) (after : ¬ p j) :
    l.countP p < l.countP q := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem inList
  rw [List.countP_append, List.countP_append, List.countP_cons_of_pos before,
    List.countP_cons_of_neg after]
  exact Nat.lt_succ_of_le (Nat.add_le_add
    (List.countP_mono_left (fun k _ => mono k))
    (List.countP_mono_left (fun k _ => mono k)))

private theorem decreases (arranged : Destinations xs ds ys)
    (hi : i < ds.length) (hj : indexAt ds i < ds.length) (move : indexAt ds i ≠ i) :
    pending (exchange ds i (indexAt ds i)) < pending ds := by
  have distinct := arranged.perm.nodup_iff.mpr List.nodup_range
  have before : indexAt ds (indexAt ds i) ≠ indexAt ds i :=
    fun eq => move ((List.Nodup.getD_inj hj hi distinct).mp eq)
  unfold pending
  rw [show (exchange ds i (indexAt ds i)).length = ds.length by simp [exchange]]
  refine fewer ?_ (List.mem_range.mpr hj) (by simpa using before) ?_
  · intro k
    simp only [bne_iff_ne]
    exact mt (preserves hi hj move k)
  · simp [readExchange hi hj]

private theorem done (arranged : Destinations xs ds ys) (fixed : Fixed ds ys.length) :
    xs = ys ∧ ds = List.range ys.length := by
  have sy := arranged.size
  constructor
  · apply List.ext_getElem?
    intro k
    by_cases inside : k < xs.length
    · rw [arranged.get k inside, fixed k (by omega)]
    · simp [List.getElem?_eq_none (by omega : xs.length ≤ k),
        List.getElem?_eq_none (by omega : ys.length ≤ k)]
  · apply List.ext_getElem (by rw [arranged.length, List.length_range, sy])
    intro k hk _
    rw [List.getElem_range]
    simpa [indexAt, hk] using fixed k (by rwa [sy, ← arranged.length])

/-- Each iteration fixes a destination or advances past a fixed one.
At most twice the number of positions are needed for a permutation. -/
def applyLoop (xs : List UInt8) (ds : List Nat) (i : Nat) : Nat → List UInt8 × List Nat
  | 0 => (xs, ds)
  | fuel + 1 =>
    if i < xs.length then
      let j := indexAt ds i
      if j = i then applyLoop xs ds (i + 1) fuel
      else applyLoop (swapAt xs i j) (exchange ds i j) i fuel
    else (xs, ds)

private theorem applyLoop_correct (arranged : Destinations xs ds ys)
    (fixed : Fixed ds i) (fuel : Nat) (enough : pending ds + (xs.length - i) ≤ fuel) :
    applyLoop xs ds i fuel = (ys, List.range ys.length) := by
  induction fuel generalizing xs ds i with
  | zero =>
    rw [applyLoop]
    have size := arranged.size
    obtain ⟨input, table⟩ := done arranged (fun k hk => fixed k (by omega))
    rw [input, table]
  | succ fuel ih =>
    rw [applyLoop]
    split
    · rename_i hi
      have size := arranged.length
      dsimp only
      split
      · rename_i same
        refine ih arranged ?_ (by omega)
        intro k hk
        by_cases eq : k = i
        · exact eq.symm ▸ same
        · exact fixed k (by omega)
      · rename_i move
        have hj := target arranged hi
        have a : i < ds.length := by omega
        have b : indexAt ds i < ds.length := by omega
        have fewer := decreases arranged a b move
        refine ih (swapBoth arranged hi hj)
          (fun k hk => preserves a b move k (fixed k hk)) ?_
        rw [swapAt_length]
        omega
    · have size := arranged.size
      obtain ⟨input, table⟩ := done arranged (fun k hk => fixed k (by omega))
      rw [input, table]

end Cycles

namespace Model

def applyDestinations (xs : List UInt8) (ds : List Nat) : List UInt8 × List Nat :=
  Cycles.applyLoop xs ds 0 (2 * xs.length)

theorem applyDestinations_correct {xs ys : List UInt8} {ds : List Nat}
    (arranged : Destinations xs ds ys) :
    applyDestinations xs ds = (ys, List.range ys.length) := by
  apply Cycles.applyLoop_correct arranged (fun _ _ => by omega)
  have bound : Cycles.pending ds ≤ ds.length := by
    unfold Cycles.pending
    exact Nat.le_trans List.countP_le_length (by simp)
  rw [arranged.length] at bound
  omega

end Model
end SomeLang.Examples.Contracts.Algorithm.StableSort
