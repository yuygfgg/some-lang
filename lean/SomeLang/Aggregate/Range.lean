import SomeLang.Aggregate.Lemmas

/-! Laws for copying an inline range out of a frame and writing it back. -/

namespace SomeLang.Fields

private theorem casesSlot {P : Fields → Prop} (fs : Fields) (nil : P .nil)
    (slot : ∀ v rest, P (cons v rest)) : P fs :=
  match fs with
  | .nil => nil
  | .vacant rest => slot none rest
  | .present v rest => slot (some v) rest

private theorem bySlot {P : Fields → Prop} (fs : Fields) (nil : P .nil)
    (slot : ∀ v rest, P rest → P (cons v rest)) : P fs :=
  match fs with
  | .nil => nil
  | .vacant rest => slot none rest (bySlot rest nil slot)
  | .present v rest => slot (some v) rest (bySlot rest nil slot)

variable {fs ys out : Fields} {start n i : Nat}

@[simp] theorem length_cons (v : Option Value) (rest : Fields) :
    (cons v rest).length = rest.length + 1 := by cases v <;> rfl

@[simp] theorem get?_cons_zero (v : Option Value) (rest : Fields) :
    (cons v rest).get? 0 = some v := by cases v <;> rfl

@[simp] theorem get?_cons_succ (v : Option Value) (rest : Fields) (i : Nat) :
    (cons v rest).get? (i + 1) = rest.get? i := by cases v <;> rfl

@[simp] theorem replaceRange_nil (fs : Fields) : fs.replaceRange 0 .nil = some fs := by
  cases fs <;> rfl

@[simp] theorem replaceRange_cons (v w : Option Value) (fs ys : Fields) :
    (cons v fs).replaceRange 0 (cons w ys) = (fs.replaceRange 0 ys).map (cons w) := by
  cases v <;> cases w <;> rfl

@[simp] theorem replaceRange_succ (v : Option Value) (fs ys : Fields) (i : Nat) :
    (cons v fs).replaceRange (i + 1) ys = (fs.replaceRange i ys).map (cons v) := by
  cases v <;> rfl

theorem replaceRange_length (written : fs.replaceRange start ys = some out) :
    out.length = fs.length := by
  induction fs using bySlot generalizing start ys out with
  | nil => cases start <;> cases ys <;> simp [replaceRange] at written; subst out; rfl
  | slot v rest ih =>
    cases start with
    | zero =>
      cases ys using casesSlot with
      | nil => simp at written; subst out; rfl
      | slot w tail =>
        simp at written
        obtain ⟨after, hr, rfl⟩ := written
        simp [ih hr]
    | succ i =>
      simp at written
      obtain ⟨after, hr, rfl⟩ := written
      simp [ih hr]

private theorem replaceRange_preserves {P : Fields → Prop} (Q : Option Value → Prop)
    (step : ∀ v rest, P (cons v rest) ↔ Q v ∧ P rest)
    (h : P fs) (valuesOk : P ys) (written : fs.replaceRange start ys = some out) : P out := by
  induction fs using bySlot generalizing start ys out with
  | nil =>
    cases start <;> cases ys <;> simp [replaceRange] at written
    exact written ▸ h
  | slot v rest ih =>
    obtain ⟨head, tail⟩ := (step v rest).mp h
    cases start with
    | zero =>
      cases ys using casesSlot with
      | nil => simp at written; exact written ▸ h
      | slot w ws =>
        obtain ⟨hw, hws⟩ := (step w ws).mp valuesOk
        simp at written
        obtain ⟨after, hr, rfl⟩ := written
        exact (step w after).mpr ⟨hw, ih tail hws hr⟩
    | succ i =>
      simp at written
      obtain ⟨after, hr, rfl⟩ := written
      exact (step v after).mpr ⟨head, ih tail valuesOk hr⟩

theorem replaceRange_valid (h : fs.valid) (valuesOk : ys.valid)
    (written : fs.replaceRange start ys = some out) : out.valid := by
  refine replaceRange_preserves (P := valid) (fun v => ∀ value ∈ v, value.valid)
    ?_ h valuesOk written
  intro v rest
  cases v <;> simp [cons, valid]

theorem replaceRange_typed {elem : Ty} {layouts : List Layout} {internal : Bool}
    (h : fs.matchesLayout (List.replicate fs.length elem) layouts internal = true)
    (valuesOk : ys.matchesLayout (List.replicate ys.length elem) layouts internal = true)
    (written : fs.replaceRange start ys = some out) :
    out.matchesLayout (List.replicate out.length elem) layouts internal = true := by
  let good := fun fields : Fields =>
    fields.matchesLayout (List.replicate fields.length elem) layouts internal = true
  refine replaceRange_preserves (P := good) (fun v => match v with
    | none => internal = true
    | some x => x.ty = elem ∧ x.matchesLayout layouts internal = true) ?_ h valuesOk written
  intro v rest
  cases v <;> simp [good, cons, length, List.replicate_succ, matchesLayout]

@[simp] theorem extract_cons_zero (v : Option Value) (rest : Fields) (n : Nat) :
    (cons v rest).extract 0 (n + 1) = (rest.extract 0 n).map (cons v) := by
  cases v <;> simp only [cons, extract, take?] <;> rfl

@[simp] theorem extract_cons_succ (v : Option Value) (rest : Fields) (i n : Nat) :
    (cons v rest).extract (i + 1) n = rest.extract i n := by
  cases v <;> rfl

/-- Reading the restored range recovers every updated field and every vacancy. -/
theorem extract_replaceRange (written : fs.replaceRange start ys = some out) :
    out.extract start ys.length = some ys := by
  induction fs using bySlot generalizing start ys out with
  | nil =>
    cases start <;> cases ys <;> simp [replaceRange] at written
    subst out
    rfl
  | slot v rest ih =>
    cases start with
    | zero =>
      cases ys using casesSlot with
      | nil => simp [extract, length, take?]
      | slot w ws =>
        simp at written
        obtain ⟨after, hr, rfl⟩ := written
        simp [ih hr]
    | succ i =>
      simp at written
      obtain ⟨after, hr, rfl⟩ := written
      exact (extract_cons_succ v after i ys.length).trans (ih hr)

/-- A write through a slice cannot affect a disjoint element. -/
theorem get?_replaceRange_outside (written : fs.replaceRange start ys = some out)
    (outside : i < start ∨ start + ys.length ≤ i) : out.get? i = fs.get? i := by
  induction fs using bySlot generalizing start ys out i with
  | nil =>
    cases start <;> cases ys <;> simp [replaceRange] at written
    subst out
    rfl
  | slot v rest ih =>
    cases start with
    | zero =>
      cases ys using casesSlot with
      | nil => simp at written; subst out; rfl
      | slot w ws =>
        simp at written outside
        obtain ⟨after, hr, rfl⟩ := written
        cases i <;> simp <;> first | omega | exact ih hr (by omega)
    | succ j =>
      simp at written
      obtain ⟨after, hr, rfl⟩ := written
      cases i <;> simp
      exact ih hr (by omega)

end SomeLang.Fields
