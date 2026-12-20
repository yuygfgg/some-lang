import SomeLang.Machine.State

/-!
Each slot corresponds to a declaration. An occupied slot has the declared
type and every nested field matches its layout and numeric range.
-/

namespace SomeLang

structure TypedSlots (layouts : List Layout) (decls : List Local) (xs : List Slot) : Prop where
  length : xs.length = decls.length
  value : ∀ {i : Nat} {v : Value}, xs[i]? = some (.present v) →
    v.valid ∧ v.matchesLayout layouts true = true ∧ decls[i]?.map Local.ty = some v.ty

variable {layouts : List Layout}

namespace TypedSlots

variable {decls : List Local} {xs : List Slot} {x : Slot} {i : Nat} {d : Local}

theorem set (h : TypedSlots layouts decls xs)
    (new : ∀ v, x = .present v →
      v.valid ∧ v.matchesLayout layouts true = true ∧ decls[i]?.map Local.ty = some v.ty) :
    TypedSlots layouts decls (xs.set i x) := by
  refine ⟨by simp [h.length], ?_⟩
  intro j v atSlot
  rw [List.getElem?_set] at atSlot
  split at atSlot
  · subst j
    split at atSlot
    · exact new v (Option.some.inj atSlot)
    · contradiction
  · exact h.value atSlot

theorem vacate (h : TypedSlots layouts decls xs) (i : Nat) :
    TypedSlots layouts decls (xs.set i .vacant) :=
  h.set (by intro _ hv; cases hv)

/-- Removing the same prefix from slots and declarations preserves typing. -/
theorem drop (h : TypedSlots layouts decls xs) (n : Nat) :
    TypedSlots layouts (decls.drop n) (xs.drop n) := by
  refine ⟨by simp [h.length], ?_⟩
  intro i v slot
  rw [List.getElem?_drop] at slot ⊢
  exact h.value slot

theorem cons (h : TypedSlots layouts decls xs) (head : x.fits layouts d.ty) :
    TypedSlots layouts (d :: decls) (x :: xs) := by
  refine ⟨by simp [h.length], ?_⟩
  intro j v atSlot
  cases j with
  | zero =>
    obtain ⟨ty, valid, shape⟩ := head v (Option.some.inj atSlot)
    exact ⟨valid, shape, congrArg some ty.symm⟩
  | succ j => exact h.value atSlot

theorem fits (h : TypedSlots layouts decls xs) (decl : decls[i]? = some d)
    (atSlot : xs[i]? = some x) : x.fits layouts d.ty := by
  rintro v rfl
  obtain ⟨valid, shape, ty⟩ := h.value atSlot
  rw [decl] at ty
  exact ⟨(Option.some.inj ty).symm, valid, shape⟩

theorem update (h : TypedSlots layouts decls xs) (decl : decls[i]? = some d)
    (valid : x.fits layouts d.ty) : TypedSlots layouts decls (xs.set i x) := by
  apply h.set
  intro v hv
  obtain ⟨ty, ok, shape⟩ := valid v hv
  exact ⟨ok, shape, by rw [decl, ty]; rfl⟩

end TypedSlots

end SomeLang
