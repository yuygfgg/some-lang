import SomeLang.Machine.Projection
import SomeLang.Aggregate.Lemmas

/-!
A projected edit changes only a member of the active layout. If the edit
preserves the declared type, rebuilding the ancestors preserves it too.
-/

namespace SomeLang.Machine

theorem bind_ok {α β : Type} {x : Except Fault α} {f : α → Except Fault β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {α : Type} {x y : α} :
    (pure x : Except Fault α) = .ok y ↔ x = y := by
  exact ⟨Except.ok.inj, congrArg Except.ok⟩

private theorem parts_typed {layouts : List Layout} {id : Nat} {layout : Layout}
    {s : Slot} {tag : Option Nat} {fields : Fields}
    (entry : layouts[id]? = some layout) (valid : s.fits layouts (.aggregate id))
    (h : parts layout id s = .ok (tag, fields)) :
    fields.valid ∧ ∃ tys, layout.members tag = some tys ∧
      fields.matchesLayout tys layouts true = true := by
  cases s with
  | dead => contradiction
  | live val =>
    cases val with
    | none =>
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      cases zero : layout.members none with
      | none => simp [zero] at h
      | some tys =>
        simp only [zero, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Fields.empty_valid _, tys, zero, Fields.empty_typed tys layouts⟩
    | some value =>
      cases value with
      | aggregate actual key fs =>
        obtain ⟨same, valid, shape⟩ := valid _ rfl
        cases Ty.aggregate.inj same
        simp [parts] at h
        obtain ⟨rfl, rfl⟩ := h
        cases m : layout.checkedMembers key fs.length with
        | none => simp [Value.matchesLayout, entry, m] at shape
        | some tys =>
          simp [Value.matchesLayout, entry, m] at shape
          exact ⟨valid, tys, Layout.members_of_checked m, shape⟩
      | _ => contradiction

/-- Opening a container fixes its member types. Repacking a valid field
list of those types recovers the original slot invariant. -/
theorem components_typed {layouts : List Layout} {ty : Ty} {s : Slot} {root : Components}
    (valid : s.fits layouts ty) (h : components layouts ty s = .ok root) :
    root.fields.valid ∧ ∃ tys, root.layout.members root.tag = some tys ∧
      root.fields.matchesLayout tys layouts true = true ∧
      ∀ fields : Fields, fields.valid → fields.matchesLayout tys layouts true = true →
        (Slot.present (root.pack fields)).fits layouts ty := by
  cases ty with
  | aggregate id =>
    simp only [components] at h
    split at h <;> try contradiction
    rename_i layout entry
    obtain ⟨⟨tag, fields⟩, hp, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    obtain ⟨good, tys, members, typed⟩ := parts_typed entry valid hp
    refine ⟨good, tys, members, typed, ?_⟩
    intro after ok shape v hv
    cases hv
    have m := Layout.checkedMembers_of_length members (Fields.length_of_match shape)
    refine ⟨rfl, ok, ?_⟩
    simpa only [Value.matchesLayout, entry, Option.bind_some, m] using shape
  | buffer element | array element =>
    simp only [components] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases pure_ok.mp h
    obtain ⟨same, good, shape⟩ := valid _ rfl
    simp only [Value.ty] at same
    cases same
    simp only [Value.matchesLayout, Bool.and_eq_true] at shape
    refine ⟨good, _, rfl, shape.2, ?_⟩
    intro after ok typed v hv
    cases hv
    refine ⟨rfl, ok, ?_⟩
    have equal := Fields.length_of_match typed
    rw [List.length_replicate] at equal
    simp only [Value.matchesLayout, Bool.and_eq_true, equal]
    exact ⟨shape.1, typed⟩
  | boxed target =>
    simp only [components] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases pure_ok.mp h
    obtain ⟨same, good, shape⟩ := valid _ rfl
    cases Ty.boxed.inj same
    simp only [Value.matchesLayout, Bool.and_eq_true] at shape
    refine ⟨good, _, rfl, shape.2, ?_⟩
    intro after ok typed v hv
    cases hv
    refine ⟨rfl, ok, ?_⟩
    simp only [Value.matchesLayout, Bool.and_eq_true]
    exact ⟨shape.1, typed⟩
  | _ => contradiction

/-- Lift an edit's postcondition and slot invariant through a projection path. -/
theorem walk_typed {α β : Type} {layouts : List Layout}
    {locate : Locator β} {edit : Edit α}
    {path : List β} {ty : Ty} {s s' : Slot} {a : α} {post : α → Prop}
    (correct : ∀ {l : Layout} {tag proj tys i member}, l.members tag = some tys →
      locate l tag proj = .ok (i, member) → tys[i]? = some member)
    (valid : s.fits layouts ty)
    (preserve : ∀ {ty s s' x}, Slot.fits layouts ty s → edit ty s = .ok (x, s') →
      Slot.fits layouts ty s' ∧ post x)
    (h : walk layouts locate edit path ty s = .ok (a, s')) :
    s'.fits layouts ty ∧ post a := by
  induction path generalizing ty s s' a with
  | nil => exact preserve valid h
  | cons proj rest ih =>
    rw [walk] at h
    obtain ⟨root, hp, h⟩ := bind_ok.mp h
    obtain ⟨good, tys, members, typed, repack⟩ := components_typed valid hp
    obtain ⟨⟨i, member⟩, lookup, h⟩ := bind_ok.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i field get
    obtain ⟨⟨x, updated⟩, recRun, h⟩ := bind_ok.mp h
    cases updated with
    | dead => contradiction
    | live value =>
      cases pure_ok.mp h
      have decl := correct members lookup
      have child : Slot.fits layouts member (.live field) := by
        intro v hv
        cases hv
        have ht := Fields.get?_typed typed decl get
        exact ⟨ht.1, Fields.get?_valid good get, ht.2⟩
      obtain ⟨after, result⟩ := ih child recRun
      refine ⟨repack _ (Fields.set_valid good ?_) (Fields.set_typed typed decl ?_), result⟩
      · intro w hw
        exact (after w (congrArg Slot.live hw)).2.1
      · intro w hw
        have hw' := after w (congrArg Slot.live hw)
        exact ⟨hw'.1, hw'.2.2⟩

theorem project_typed {α : Type} {layouts : List Layout}
    {index : Nat → Except Fault Int} {edit : Edit α}
    {path : List Projection} {ty : Ty} {s s' : Slot} {a : α} {post : α → Prop}
    (valid : s.fits layouts ty)
    (preserve : ∀ {ty s s' x}, Slot.fits layouts ty s → edit ty s = .ok (x, s') →
      Slot.fits layouts ty s' ∧ post x)
    (h : project layouts index edit path ty s = .ok (a, s')) :
    s'.fits layouts ty ∧ post a := by
  refine walk_typed (locate := byProjection index) ?_ valid preserve h
  intro l tag proj tys i member members lookup
  unfold byProjection at lookup
  split at lookup <;> try contradiction
  rename_i active
  apply Layout.locate_typed members lookup
  rintro variant j rfl
  exact eq_of_beq active

theorem projectAt_typed {α : Type} {layouts : List Layout} {edit : Edit α}
    {path : List Nat} {ty : Ty} {s s' : Slot} {a : α} {post : α → Prop}
    (valid : s.fits layouts ty)
    (preserve : ∀ {ty s s' x}, Slot.fits layouts ty s → edit ty s = .ok (x, s') →
      Slot.fits layouts ty s' ∧ post x)
    (h : projectAt layouts edit path ty s = .ok (a, s')) :
    s'.fits layouts ty ∧ post a := by
  refine walk_typed (locate := byPosition) ?_ valid preserve h
  intro l tag pos tys i member members lookup
  cases l with
  | inlineArray elem n =>
    cases tag with
    | some => contradiction
    | none =>
      cases Option.some.inj members
      simp [byPosition] at lookup
      split at lookup <;> try contradiction
      rename_i hlt
      cases lookup
      simp [hlt]
  | _ =>
    simp only [byPosition, members, Option.bind_some] at lookup
    split at lookup <;> try contradiction
    cases lookup
    assumption

end SomeLang.Machine
