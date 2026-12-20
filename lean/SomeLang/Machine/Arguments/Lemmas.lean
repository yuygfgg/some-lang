import SomeLang.Machine.Arguments
import SomeLang.Machine.Storage.Lemmas
import SomeLang.Machine.Loans.Lemmas
import SomeLang.Aggregate.Range

/-!
Argument staging preserves value types and ranges. A successful return
supplies the backing cell of each exclusive parameter. Writing the cells
back to a suspended frame preserves its slot invariant.
-/

namespace SomeLang.Machine

variable {layouts : List Layout} {b : Body} {xs ys updates : Slots}
  {args : List Value} {decls : List Local}

theorem checkUpdate_heldLoans {s : Slot} {permit : Bool}
    (h : checkUpdate layouts permit s = true) : heldLoans s = [] := by
  rcases s with _ | (_ | v)
  · contradiction
  · rfl
  simp only [checkUpdate, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact heldLoans_empty h.2 h.1.1

theorem passArgument_heldLoans {v input : Value} (shape : v.matchesLayout layouts true = true)
    (h : passArgument b xs v layouts = .ok input) : heldLoans (.present input) = [] := by
  obtain ⟨_, checked, frozen⟩ := bind_ok.mp h
  cases v with
  | aggregate id tag fields =>
    cases frozen
    apply heldLoans_empty shape
    simp only [checkArgument] at checked
    split at checked <;> try contradiction
    rename_i closed
    simpa [Value.ty] using closed
  | borrowed elem loan =>
    obtain ⟨region, mode, parents⟩ := loan
    cases region <;> simp only [freeze] at frozen
    all_goals
      obtain ⟨_, _, done⟩ := bind_ok.mp frozen
      try obtain ⟨_, _, done⟩ := bind_ok.mp done
      split at done <;> try contradiction
      split at done <;> cases pure_ok.mp done <;> rfl
  | _ => cases frozen; rfl

theorem passArgs_valid {args inputs : List Value} (typed : TypedSlots layouts decls xs)
    (valid : ∀ v ∈ args, v.valid) (h : args.mapM (passArgument b xs (layouts := layouts)) = .ok inputs) :
    ∀ v ∈ inputs, v.valid := by
  induction args generalizing inputs with
  | nil => cases pure_ok.mp h; simp
  | cons a args ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := bind_ok.mp h
    obtain ⟨vs, hvs, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    simp only [List.forall_mem_cons] at valid ⊢
    obtain ⟨_, _, hv⟩ := bind_ok.mp hv
    exact ⟨freeze_valid typed valid.1 hv, ih valid.2 hvs⟩

private def WellFormed (layouts : List Layout) (v : Value) : Prop :=
  v.valid ∧ v.matchesLayout layouts true = true

private theorem stageArgs_valid {base : Nat}
    (h : ∀ v ∈ args, WellFormed layouts v) :
    (∀ v ∈ (stageArgs layouts base args).1, WellFormed layouts v) ∧
    (∀ v ∈ (stageArgs layouts base args).2, WellFormed layouts v) := by
  induction args generalizing base with
  | nil => simp [stageArgs]
  | cons a args ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    cases a with
    | unique value =>
      obtain ⟨params, roots⟩ := ih (base := base + 1) tail
      simp only [stageArgs, List.forall_mem_cons]
      refine ⟨⟨⟨True.intro, rfl⟩, params⟩, ⟨?_, roots⟩⟩
      obtain ⟨valid, shape⟩ := head
      simp only [Value.matchesLayout, Bool.and_eq_true] at shape
      exact ⟨valid, shape.2⟩
    | uniqueSlice element fields =>
      obtain ⟨params, roots⟩ := ih (base := base + 1) tail
      simp only [stageArgs, List.forall_mem_cons]
      exact ⟨⟨⟨True.intro, rfl⟩, params⟩, ⟨⟨head.1, head.2⟩, roots⟩⟩
    | _ =>
      obtain ⟨params, roots⟩ := ih (base := base) tail
      simp only [stageArgs, List.forall_mem_cons]
      exact ⟨⟨head, params⟩, roots⟩

theorem prepareArgs_valid
    (h : ∀ v ∈ args, v.valid ∧ v.matchesLayout layouts true = true) :
    ∀ v ∈ prepareArgs layouts b args, v.valid ∧ v.matchesLayout layouts true = true := by
  obtain ⟨params, roots⟩ := stageArgs_valid (base := b.locals.length) (layouts := layouts) h
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact params v h
  · exact roots v h

/-- Ordinary calls restore all exclusive targets. -/
def Restored (layouts : List Layout) (updates : Slots) : Prop :=
  ∀ s ∈ updates, ∃ v, s = .present v ∧ v.valid ∧ restored layouts s = true

/-- Every present value returned to a caller is well formed. -/
def ValidUpdates (layouts : List Layout) (updates : Slots) : Prop :=
  ∀ s ∈ updates, ∀ v, s = .present v → v.valid ∧ v.matchesLayout layouts true = true

/-- Parameter-specific obligations include the active result tag. -/
def UpdateContract (layouts : List Layout) (decls : List Local)
    (result : Value) (updates : Slots) : Prop :=
  ∀ {i : Nat} {d s}, decls[i]? = some d → updates[i]? = some s →
    checkUpdate layouts (allowsVacancy d result) s = true

theorem collect_valid {result : Value} (typed : TypedSlots layouts decls xs)
    (h : collect layouts b xs result = .ok updates) : ValidUpdates layouts updates := by
  simp only [collect] at h
  split at h <;> try contradiction
  cases pure_ok.mp h
  rintro _ hs v rfl
  obtain ⟨_, slot⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop hs)
  have valid := typed.value slot
  exact ⟨valid.1, valid.2.1⟩

theorem collect_contract {result : Value} (h : collect layouts b xs result = .ok updates) :
    UpdateContract layouts b.backingLocals result updates := by
  simp only [collect] at h
  split at h <;> try contradiction
  rename_i checked
  cases pure_ok.mp h
  intro i d s hd hs
  have paired : (s, i) ∈ (xs.drop b.locals.length).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hs
  simp only [Bool.and_eq_true] at checked
  have ok := List.all_eq_true.mp checked.2 (s, i) paired
  simpa only [hd, Option.any_some] using ok

theorem vacancy_case {d : Local} {result : Value} (permitted : allowsVacancy d result = true) :
    ∃ tag id fields, d.role = .vacantParameter tag ∧ d.ty.isInternal = false ∧
      result = .aggregate id (some tag) fields := by
  unfold allowsVacancy at permitted
  split at permitted <;> try contradiction
  rename_i tag role
  split at permitted <;> try contradiction
  rename_i id actual fields
  simp at permitted
  exact ⟨tag, id, fields, role, permitted.1, by rw [permitted.2]⟩

private theorem restoreSlice_typed {start length : Nat} {v : Value}
    {s s' : Slot} {ty : Ty} {x : Unit} (valid : v.valid)
    (full : v.matchesLayout layouts true = true) (fits : s.fits layouts ty)
    (h : restoreSlice layouts start length v ty s = .ok (x, s')) : s'.fits layouts ty := by
  simp only [restoreSlice] at h
  split at h <;> try contradiction
  rename_i elem fields
  split at h <;> try contradiction
  obtain ⟨root, data, h⟩ := bind_ok.mp h
  obtain ⟨good, tys, members, typed, repack⟩ := components_typed fits data
  split at h <;> try contradiction
  rename_i target n array
  split at h <;> try contradiction
  rename_i same
  have equal : elem = target := by simpa using same
  subst target
  split at h <;> try contradiction
  rename_i merged write
  cases pure_ok.mp h
  simp only [Value.matchesLayout, Bool.and_eq_true] at full
  rw [array] at members
  cases tag : root.tag with
  | some => rw [tag] at members; contradiction
  | none =>
    rw [tag] at members
    cases Option.some.inj members
    have size := Fields.length_of_match typed
    rw [List.length_replicate] at size
    refine repack merged (Fields.replaceRange_valid good valid write) ?_
    have result := Fields.replaceRange_typed (by simpa [size] using typed) full.2 write
    simpa only [Fields.replaceRange_length write, size] using result

private theorem restoreOne_typed {loan : Loan} {update : Slot}
    (typed : TypedSlots layouts b.locals xs)
    (valid : ∀ v, update = .present v → v.valid ∧ v.matchesLayout layouts true = true)
    (h : restoreOne layouts b xs loan update = .ok ys) :
    TypedSlots layouts b.locals ys := by
  simp only [restoreOne] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [bind_ok, pure_ok] at h
  obtain ⟨_, hd, _, hs, ⟨_, _⟩, hp, he⟩ := h
  cases he
  have decl := declaration_ok hd
  apply typed.update decl
  refine (projectAt_typed (post := fun _ => True) (typed.fits decl (slot_ok hs)) ?_ hp).1
  intro _ _ _ _ fits edit
  refine ⟨?_, trivial⟩
  cases update with
  | dead => contradiction
  | live arg =>
    cases arg with
    | none =>
      simp only [restoreEdit] at edit
      split at edit <;> try contradiction
      split at edit <;> try contradiction
      cases edit
      intro _ eq
      cases eq
    | some v =>
      obtain ⟨ok, full⟩ := valid v rfl
      cases region : loan.region <;> rw [region] at edit
      · exact put_typed ok edit
      · exact put_typed ok edit
      · exact restoreSlice_typed ok full fits edit

theorem restoreArgs_typed {writes : List Loan} (typed : TypedSlots layouts b.locals xs)
    (valid : ValidUpdates layouts updates)
    (h : restoreArgs layouts b xs writes updates = .ok ys) :
    TypedSlots layouts b.locals ys := by
  induction writes generalizing updates xs with
  | nil =>
    cases updates with
    | nil => cases h; exact typed
    | cons => contradiction
  | cons loan writes ih =>
    cases updates with
    | nil => contradiction
    | cons update updates =>
      have ok := valid update (by simp)
      obtain ⟨_, hr, h⟩ := bind_ok.mp h
      exact ih (restoreOne_typed typed ok hr) (fun s hs => valid s (List.mem_cons_of_mem _ hs)) h

end SomeLang.Machine
