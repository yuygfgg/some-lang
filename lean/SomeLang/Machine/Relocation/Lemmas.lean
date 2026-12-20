import SomeLang.Machine.Relocation
import SomeLang.Machine.State.Lemmas

/-! Moving an owner preserves the contents and types of its loans. -/

namespace SomeLang.Machine

theorem Relocation.address_append (move : Relocation) (path : List Nat) :
    move.address ⟨move.source.base, move.source.path ++ path⟩ =
      ⟨move.destination.base, move.destination.path ++ path⟩ := by
  unfold Relocation.address
  split
  · simp
  · rename_i missing
    apply False.elim
    apply missing
    change (move.source.base == move.source.base &&
      move.source.path.isPrefixOf (move.source.path ++ path)) = true
    simp

theorem fieldAt_append (v : Value) (first rest : List Nat) :
    fieldAt v (first ++ rest) = (fieldAt v first >>= fun value => fieldAt value rest) := by
  induction first generalizing v with
  | nil => rfl
  | cons i path ih =>
    rw [List.cons_append, fieldAt, fieldAt]
    cases h : elements v with
    | error => rfl
    | ok fields =>
      simp only [bind, Except.bind]
      split <;> try rfl
      split <;> try rfl
      exact ih _

theorem readAt_append (xs : Slots) (addr : Address) (path : List Nat) :
    readAt xs ⟨addr.base, addr.path ++ path⟩ =
      (readAt xs addr >>= fun value => fieldAt value path) := by
  unfold readAt
  cases read xs addr.base with
  | error => rfl
  | ok value => exact fieldAt_append value addr.path path

/-- Any path in the moved value has the same observation under its new
owner. This includes errors from empty or absent fields. -/
theorem Relocation.readAt_eq {before after : Slots} {move : Relocation} {value : Value}
    (source : readAt before move.source = .ok value)
    (destination : readAt after move.destination = .ok value) (path : List Nat) :
    readAt after (move.address ⟨move.source.base, move.source.path ++ path⟩) =
      readAt before ⟨move.source.base, move.source.path ++ path⟩ := by
  rw [address_append, readAt_append after move.destination, destination,
    readAt_append before move.source, source]

@[simp] theorem Relocation.region_isSlice (move : Relocation) (r : Region) :
    (move.region r).isSlice = r.isSlice := by
  unfold Relocation.region
  split
  · cases r <;> rfl
  · rfl

theorem Relocation.region_inline {move : Relocation} {r : Region}
    (fixed : move.followsRegion r = false) : move.region r = r := by
  simp [Relocation.region, fixed]

@[simp] theorem Relocation.loan_ty (move : Relocation) (ty : Ty) (l : Loan) :
    (Value.borrowed ty (move.loan l)).ty = (Value.borrowed ty l).ty := by
  simp [Value.ty, Relocation.loan]

theorem Relocation.loan_chain (move : Relocation) (l : Loan) :
    (move.loan l).chain = l.chain.map (fun (r, mode) => (move.region r, mode)) := by
  rfl

private theorem fieldLoans_mapFields (f : Loan → Option Loan) (xs : Fields) :
    fieldLoans (mapFields f xs) = (fieldLoans xs).filterMap f := by
  cases xs with
  | nil => rfl
  | vacant rest => exact fieldLoans_mapFields f rest
  | present v rest =>
    have ih := fieldLoans_mapFields f rest
    cases v with
    | borrowed ty l =>
      cases h : f l <;> simp [mapFields, mapDescriptor, h, Fields.cons, fieldLoans, ih]
    | _ => exact ih

/-- Filtering one descriptor leaves all other holders in the same slot intact. -/
theorem heldLoans_mapHolder (f : Loan → Option Loan) (s : Slot) :
    heldLoans (mapHolder f s) = (heldLoans s).filterMap f := by
  rcases s with _ | (_ | v)
  · rfl
  · rfl
  cases v with
  | borrowed ty l =>
    cases h : f l <;> simp [mapHolder, mapDescriptor, h, heldLoans]
  | aggregate => exact fieldLoans_mapFields _ _
  | _ => rfl

theorem relocate_descriptors (moves : Relocations) (s : Slot) :
    heldLoans (relocateSlot moves s) = (heldLoans s).map (relocated moves) := by
  rw [relocateSlot, heldLoans_mapHolder]
  exact congrFun (List.filterMap_eq_map (f := relocated moves)) (heldLoans s)

theorem relocation_descriptors {xs : Slots} {i : Nat} {s : Slot}
    (atSlot : xs[i]? = some s) (moves : Relocations) (via : Option Loan) :
    (relocationHolders xs moves via)[i]?.map heldLoans =
      some ((heldLoans s).filter fun loan =>
        !(moves.any (·.follows loan) && !via.any (fun p => suspends p loan .exclusive false))) := by
  cases moves with
  | nil =>
    simp only [relocationHolders, List.isEmpty_nil, ↓reduceIte, atSlot, Option.map_some]
    exact congrArg some (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons m rest =>
    simp only [relocationHolders, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_map, atSlot, Option.map_some, heldLoans_mapHolder]
    congr 1
    induction heldLoans s with
    | nil => rfl
    | cons loan tail ih =>
      cases h : ((m :: rest).any (·.follows loan) &&
          !via.any (fun p => suspends p loan .exclusive false)) <;>
        simp only [List.filterMap_cons, List.filter_cons, h, ih] <;> rfl

theorem pinned_descriptors {xs : Slots} {i : Nat} {s : Slot}
    (atSlot : xs[i]? = some s) (moves : Relocations) :
    (pinnedHolders xs moves)[i]?.map heldLoans =
      some ((heldLoans s).filter fun loan => !moves.any (·.follows loan)) := by
  simpa [pinnedHolders] using relocation_descriptors atSlot moves none

/-- An address-preserving move cannot restore suspended write authority. -/
theorem suspended_descriptors {xs : Slots} {i : Nat} {s : Slot} {parent child : Loan}
    (atSlot : xs[i]? = some s) (held : child ∈ heldLoans s)
    (blocked : suspends parent child .exclusive false = true) (moves : Relocations) :
    ∃ retained, (relocationHolders xs moves (some parent))[i]? = some retained ∧
      child ∈ heldLoans retained := by
  obtain ⟨retained, atIndex, loans⟩ :=
    Option.map_eq_some_iff.mp (relocation_descriptors atSlot moves (some parent))
  exact ⟨retained, atIndex, by simp [loans, held, blocked]⟩

theorem relocate_holder {moves : Relocations} {move : Relocation}
    {xs : Slots} {i : Nat} {ty : Ty} {loan : Loan}
    (holder : xs[i]? = some (.present (.borrowed ty loan)))
    (selected : moves.find? (·.follows loan) = some move) :
    (relocate xs moves)[i]? = some (.present (.borrowed ty (move.loan loan))) := by
  cases moves with
  | nil => contradiction
  | cons m rest =>
    change (xs.map (relocateSlot (m :: rest)))[i]? = _
    rw [List.getElem?_map, holder]
    simp only [Option.map_some, relocateSlot, Slot.present, mapHolder, mapDescriptor,
      relocated, selected]

@[simp] theorem relocated_ty (moves : Relocations) (ty : Ty) (l : Loan) :
    (Value.borrowed ty (relocated moves l)).ty = (Value.borrowed ty l).ty := by
  unfold relocated
  split <;> simp

private theorem descriptor_typed (moves : Relocations) (v : Value) (layouts : List Layout) :
    ∃ w, mapDescriptor (fun l => some (relocated moves l)) v = some w ∧
      w.ty = v.ty ∧ w.valid = v.valid ∧
      w.matchesLayout layouts true = v.matchesLayout layouts true := by
  cases v with
  | borrowed ty l => exact ⟨_, rfl, relocated_ty moves ty l, rfl, rfl⟩
  | _ => exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem mapFields_typed (moves : Relocations) (fields : Fields) (layouts : List Layout) :
    let mapped := mapFields (fun l => some (relocated moves l)) fields
    mapped.length = fields.length ∧ mapped.valid = fields.valid ∧
      ∀ tys, mapped.matchesLayout tys layouts true = fields.matchesLayout tys layouts true := by
  cases fields with
  | nil => exact ⟨rfl, rfl, fun _ => rfl⟩
  | vacant rest =>
    obtain ⟨len, valid, shape⟩ := mapFields_typed moves rest layouts
    refine ⟨congrArg Nat.succ len, valid, ?_⟩
    intro tys
    cases tys <;> simp only [mapFields, Fields.matchesLayout, shape]
  | present v rest =>
    obtain ⟨len, valid, shape⟩ := mapFields_typed moves rest layouts
    obtain ⟨w, map, ty, ok, layout⟩ := descriptor_typed moves v layouts
    simp only [mapFields, map, Fields.cons, Fields.length, len, Fields.valid, ok, valid,
      true_and]
    intro tys
    cases tys <;> simp only [Fields.matchesLayout, ty, layout, shape]

theorem relocate_typed {layouts : List Layout} {decls : List Local} {xs : Slots}
    (typed : TypedSlots layouts decls xs) (moves : Relocations) :
    TypedSlots layouts decls (relocate xs moves) := by
  unfold relocate
  split
  · exact typed
  refine ⟨by simp [typed.length], ?_⟩
  intro i v hv
  rw [List.getElem?_map] at hv
  obtain ⟨s, hs, hv⟩ := Option.map_eq_some_iff.mp hv
  rcases s with _ | (_ | w)
  · contradiction
  · cases hv
  have old := typed.value hs
  cases w with
  | aggregate id tag fields =>
    cases hv
    obtain ⟨len, valid, shape⟩ := mapFields_typed moves fields layouts
    refine ⟨valid.mpr old.1, ?_, old.2.2⟩
    simpa only [Value.matchesLayout, len, shape] using old.2.1
  | borrowed ty l =>
    cases hv
    exact ⟨True.intro, rfl, by rw [relocated_ty]; exact old.2.2⟩
  | _ => cases hv; exact old

end SomeLang.Machine
