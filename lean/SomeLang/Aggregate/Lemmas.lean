import SomeLang.Aggregate

/-! Field access and update laws for owned inline values. -/

namespace SomeLang

theorem Numeric.adapt_layout {dest : Ty} {v : Value} {layouts : List Layout}
    (h : v.matchesLayout layouts true = true) :
    (Numeric.adapt dest v).matchesLayout layouts true = true := by
  unfold Numeric.adapt
  split
  · split
    · exact h
    · split <;> rfl
  · exact h

namespace Fields

theorem append_valid {fs : Fields} {v : Value} (hf : fs.valid) (hv : v.valid) :
    (fs.append v).valid := by
  cases fs with
  | nil => exact ⟨hv, True.intro⟩
  | vacant rest => exact append_valid (fs := rest) hf hv
  | present x rest => exact ⟨hf.1, append_valid hf.2 hv⟩

theorem removeAt_valid {fs : Fields} (hf : fs.valid) (i : Nat) :
    (fs.removeAt i).valid := by
  induction i generalizing fs with
  | zero => cases fs <;> simp [removeAt, valid] at * <;> grind
  | succ i ih =>
    cases fs with
    | nil => exact True.intro
    | vacant rest => exact ih (fs := rest) hf
    | present x rest => exact ⟨hf.1, ih hf.2⟩

@[simp] theorem append_length (fs : Fields) (v : Value) :
    (fs.append v).length = fs.length + 1 := by
  cases fs with
  | nil => rfl
  | vacant rest | present _ rest => exact congrArg Nat.succ (append_length rest v)

theorem removeAt_length (fs : Fields) (i : Nat) :
    (fs.removeAt i).length = if i < fs.length then fs.length - 1 else fs.length := by
  induction i generalizing fs with
  | zero => cases fs <;> simp [removeAt, length]
  | succ i ih =>
    cases fs <;> simp [removeAt, length, ih] <;> split <;> omega

theorem get?_valid {fs : Fields} {i : Nat} {v : Value}
    (valid : fs.valid) (h : fs.get? i = some (some v)) : v.valid := by
  induction i generalizing fs with
  | zero =>
    cases fs <;> simp only [get?, Option.some.injEq, reduceCtorEq] at h
    subst v
    exact valid.1
  | succ i ih =>
    cases fs with
    | nil => contradiction
    | vacant rest => exact ih (fs := rest) valid h
    | present _ rest => exact ih valid.2 h

theorem set_valid {fs : Fields} {i : Nat} {v : Option Value}
    (valid : fs.valid) (hv : ∀ value ∈ v, value.valid) : (fs.set i v).valid := by
  induction i generalizing fs with
  | zero =>
    cases fs <;> cases v <;> simp [set, cons, Fields.valid] at * <;> grind
  | succ i ih =>
    cases fs with
    | nil => exact True.intro
    | vacant rest => exact ih valid
    | present x rest => exact ⟨valid.1, ih valid.2⟩

@[simp] theorem empty_valid (n : Nat) : (empty n).valid := by
  induction n <;> simp [empty, valid, *]

theorem ofList_valid {values : List Value} (h : ∀ v ∈ values, v.valid) :
    (ofList values).valid := by
  induction values with
  | nil => exact True.intro
  | cons v rest ih =>
    exact ⟨h v (by simp), ih fun x hx => h x (List.mem_cons_of_mem v hx)⟩

theorem take?_valid {fs ys : Fields} {n : Nat}
    (h : fs.valid) (take : fs.take? n = some ys) : ys.valid := by
  induction n generalizing fs ys with
  | zero => simp [take?] at take; subst ys; exact True.intro
  | succ n ih =>
    cases fs <;> simp [take?] at take
    · rename_i tail
      obtain ⟨rest, ht, rfl⟩ := take
      exact ih (fs := tail) (ys := rest) h ht
    · obtain ⟨rest, ht, rfl⟩ := take
      exact ⟨h.1, ih h.2 ht⟩

theorem extract_valid {fs ys : Fields} {start length : Nat}
    (h : fs.valid) (extract : fs.extract start length = some ys) : ys.valid := by
  induction start generalizing fs with
  | zero =>
    simp only [Fields.extract] at extract
    exact take?_valid h extract
  | succ i ih =>
    cases fs with
    | nil => contradiction
    | vacant rest => exact ih (fs := rest) h extract
    | present _ rest => exact ih h.2 extract

@[simp] theorem allVacant_empty (n : Nat) : (empty n).allVacant = true := by
  induction n <;> simp [empty, allVacant, *]

@[simp] theorem get?_ofList (values : List Value) (i : Nat) :
    (ofList values).get? i = values[i]?.map some := by
  induction i generalizing values <;> cases values <;> simp_all [ofList, get?]

theorem get?_set_eq {fs : Fields} {i : Nat} {old : Option Value}
    (h : fs.get? i = some old) (v : Option Value) : (fs.set i v).get? i = some v := by
  induction i generalizing fs with
  | zero => cases fs <;> cases v <;> simp [set, get?, cons] at *
  | succ i ih => cases fs <;> simp [set, get?] at * <;> exact ih h

theorem get?_set_ne (fs : Fields) {i j : Nat} (hne : i ≠ j) (v : Option Value) :
    (fs.set i v).get? j = fs.get? j := by
  induction i generalizing fs j with
  | zero => cases j <;> cases fs <;> cases v <;> simp [set, get?, cons] at *
  | succ i ih => cases j <;> cases fs <;> simp [set, get?] at * <;> apply ih _ hne

theorem set_out_of_bounds {fs : Fields} {i : Nat}
    (h : fs.get? i = none) (v : Option Value) : fs.set i v = fs := by
  induction i generalizing fs with
  | zero => cases fs <;> simp [set, get?] at *
  | succ i ih => cases fs <;> simp [set, get?] at * <;> exact ih h

end Fields

mutual
  theorem Value.allowVacant {v : Value} {layouts : List Layout}
      (h : v.matchesLayout layouts false = true) : v.matchesLayout layouts true = true := by
    cases v with
    | aggregate id tag fields =>
      cases m : layouts[id]?.bind (·.checkedMembers tag fields.length) with
      | none => simp [Value.matchesLayout, m] at h
      | some tys =>
        simp only [Value.matchesLayout, m] at h ⊢
        exact Fields.allowVacant h
    | buffer elem fields | array elem _ fields | boxed elem fields
    | frozenSlice elem fields | uniqueSlice elem fields =>
      simp only [Value.matchesLayout, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Fields.allowVacant h.2⟩
    | frozen value | unique value =>
      simp only [Value.matchesLayout, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Value.allowVacant h.2⟩
    | _ => rfl

  theorem Fields.allowVacant {fs : Fields} {tys : List Ty} {layouts : List Layout}
      (h : fs.matchesLayout tys layouts false = true) : fs.matchesLayout tys layouts true = true := by
    cases fs <;> cases tys <;> simp [Fields.matchesLayout] at h ⊢
    exact ⟨⟨h.1.1, Value.allowVacant h.1.2⟩, Fields.allowVacant h.2⟩
end

namespace Fields

variable {fs : Fields} {tys : List Ty} {layouts : List Layout} {i : Nat} {ty : Ty}

theorem get?_typed {v : Value} (m : fs.matchesLayout tys layouts true = true)
    (decl : tys[i]? = some ty) (atField : fs.get? i = some (some v)) :
    v.ty = ty ∧ v.matchesLayout layouts true = true := by
  induction i generalizing fs tys with
  | zero =>
    cases fs <;> cases tys <;> simp [get?, matchesLayout] at *
    grind
  | succ i ih =>
    cases fs <;> cases tys <;> simp [get?, matchesLayout] at *
    · exact ih m decl atField
    · exact ih m.2 decl atField

theorem set_typed {value : Option Value} (m : fs.matchesLayout tys layouts true = true)
    (decl : tys[i]? = some ty)
    (hv : ∀ v ∈ value, v.ty = ty ∧ v.matchesLayout layouts true = true) :
    (fs.set i value).matchesLayout tys layouts true = true := by
  induction i generalizing fs tys with
  | zero =>
    cases fs <;> cases tys <;> cases value <;> simp [set, cons, matchesLayout] at * <;> grind
  | succ i ih =>
    cases fs <;> cases tys <;> simp [set, matchesLayout] at *
    · exact ih m decl
    · exact ⟨m.1, ih m.2 decl⟩

@[simp] theorem empty_typed (tys : List Ty) (layouts : List Layout) :
    (empty tys.length).matchesLayout tys layouts true = true := by
  induction tys <;> simp [empty, matchesLayout, *]

end Fields

theorem Layout.members_of_checked {l : Layout} {tag : Option Nat} {n : Nat} {tys : List Ty}
    (h : l.checkedMembers tag n = some tys) : l.members tag = some tys := by
  cases l <;> simp only [checkedMembers] at h <;> try assumption
  split at h
  · assumption
  · contradiction

theorem Layout.checkedMembers_of_length {l : Layout} {tag : Option Nat} {n : Nat} {tys : List Ty}
    (m : l.members tag = some tys) (h : n = tys.length) :
    l.checkedMembers tag n = some tys := by
  cases l <;> simp only [checkedMembers] <;> try assumption
  cases tag <;> simp [members] at m
  subst tys
  simp [members, h]

theorem Fields.length_of_match {fs : Fields} {tys : List Ty} {layouts : List Layout}
    {allowVacant : Bool} (h : fs.matchesLayout tys layouts allowVacant = true) :
    fs.length = tys.length := by
  induction tys generalizing fs with
  | nil => cases fs <;> simp [Fields.matchesLayout, Fields.length] at *
  | cons ty tys ih =>
    cases fs <;> simp [Fields.matchesLayout, Fields.length] at * <;> exact ih h.2

theorem Layout.project_typed {l : Layout} {proj : Projection} {tag : Option Nat}
    {tys : List Ty} {i : Nat} {ty : Ty} (m : l.members tag = some tys)
    (h : l.project proj = some (i, ty))
    (active : ∀ variant j, proj = .variantPayload variant j → tag = some variant) :
    tys[i]? = some ty := by
  cases l <;> cases tag <;> cases proj <;>
    simp [Layout.members, Layout.project, Option.bind_eq_some_iff] at * <;> grind

theorem Layout.locate_typed {l : Layout} {proj : Projection} {tag : Option Nat}
    {tys : List Ty} {i : Nat} {ty : Ty} {index : Nat → Except Fault Int}
    (m : l.members tag = some tys) (h : l.locate proj index = .ok (i, ty))
    (active : ∀ variant j, proj = .variantPayload variant j → tag = some variant) :
    tys[i]? = some ty := by
  cases l <;> cases proj <;> simp only [locate] at h
  all_goals first
    | apply project_typed m _ active
      split at h <;> first | contradiction | cases h; assumption
    | skip
  all_goals
    rename_i elem n slot
    cases tag <;> simp [members] at m
    subst tys
    cases check : index slot <;> simp [check, bind, Except.bind] at h
    split at h <;> try contradiction
    cases h
    exact List.getElem?_replicate_of_lt (by omega)

end SomeLang
