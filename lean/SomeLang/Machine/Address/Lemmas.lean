import SomeLang.Machine.Address
import SomeLang.Machine.State.Lemmas
import SomeLang.Machine.Projection.Lemmas

/-!
A view retains its origin during projection. Reading, copying and passing
a view to another function preserve the numeric range of every component.
-/

namespace SomeLang.Machine

variable {layouts : List Layout} {b : Body} {xs : Slots} {i : Nat} {x : Slot}
  {v : Value} {p : Place} {view : View} {origin : Origin}

theorem slot_ok (h : slot xs i = .ok x) : xs[i]? = some x := by
  unfold slot at h
  split at h <;> first | contradiction | cases h; assumption

theorem declaration_ok {d : Local} (h : declaration b i = .ok d) :
    b.locals[i]? = some d := by
  unfold declaration at h
  split at h <;> first | contradiction | cases h; assumption

theorem read_valid {decls : List Local} (typed : TypedSlots layouts decls xs)
    (h : read xs i = .ok v) : v.valid := by
  obtain ⟨s, hs, hv⟩ := bind_ok.mp h
  split at hv <;> try contradiction
  cases pure_ok.mp hv
  exact (typed.value (slot_ok hs)).1

theorem readDirect_valid {decls : List Local} (typed : TypedSlots layouts decls xs)
    (h : readDirect b xs i layouts = .ok v) : v.valid := by
  simp only [readDirect] at h
  split at h
  · split at h <;> first | contradiction | exact read_valid typed h
  · exact read_valid typed h

private theorem elements_valid {root : Value} {fields : Fields}
    (valid : root.valid) (h : elements root = .ok fields) : fields.valid := by
  cases root <;> first | contradiction | cases h; exact valid

theorem fieldAt_valid {root : Value} {path : List Nat}
    (valid : root.valid) (h : fieldAt root path = .ok v) : v.valid := by
  induction path generalizing root with
  | nil => cases h; exact valid
  | cons i rest ih =>
    obtain ⟨fields, hf, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    split at h <;> try contradiction
    apply ih _ h
    exact Fields.get?_valid (elements_valid valid hf) (by assumption)

variable {decls : List Local}

theorem readAt_valid {addr : Address} (typed : TypedSlots layouts decls xs)
    (h : readAt xs addr = .ok v) : v.valid := by
  obtain ⟨_, hr, h⟩ := bind_ok.mp h
  exact fieldAt_valid (read_valid typed hr) h

private theorem snapshotSlice_valid {root : Value} {elem : Ty} {start length : Nat} {mode : RefMode}
    (valid : root.valid) (h : snapshotSlice elem root start length mode = .ok v) : v.valid := by
  obtain ⟨fields, hf, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  cases pure_ok.mp h
  split <;> exact Fields.extract_valid (elements_valid valid hf) (by assumption)

theorem freeze_valid {arg : Value} (typed : TypedSlots layouts decls xs) (valid : arg.valid)
    (h : freeze xs arg = .ok v) : v.valid := by
  cases arg with
  | borrowed target loan =>
    obtain ⟨region, mode, _⟩ := loan
    cases region with
    | slice =>
      obtain ⟨_, hr, h⟩ := bind_ok.mp h
      exact snapshotSlice_valid (readAt_valid typed hr) h
    | cell | array =>
      obtain ⟨_, hr, h⟩ := bind_ok.mp h
      dsimp only at h
      split at h <;> try contradiction
      cases pure_ok.mp h
      have hv := readAt_valid typed hr
      split <;> exact hv
  | _ => cases h; exact valid

private def Origin.valid : Origin → Prop
  | .frame .. => True
  | .snapshot root _ => root.valid

private def View.valid : View → Prop
  | .cell _ src | .slice _ src .. => src.valid

private theorem Origin.child_valid (h : origin.valid) : (origin.child i).valid := by
  cases origin <;> exact h

private theorem Origin.read_valid (typed : TypedSlots layouts decls xs)
    (valid : origin.valid) (h : origin.read xs = .ok v) : v.valid := by
  cases origin with
  | frame => exact readAt_valid typed h
  | snapshot => exact fieldAt_valid valid h

private theorem View.fromValue_valid (valid : v.valid) (h : fromValue v = .ok view) :
    view.valid := by
  cases v with
  | borrowed =>
    simp only [fromValue] at h
    split at h <;> cases h <;> exact True.intro
  | _ => first | contradiction | cases h; exact valid

private theorem View.sequence_valid {elem : Ty} {start length : Nat} (valid : view.valid)
    (h : sequence layouts xs view = .ok (elem, origin, start, length)) : origin.valid := by
  unfold sequence at h
  split at h
  · cases h; exact valid
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    cases pure_ok.mp h
    exact valid
  · split at h <;> try contradiction
    cases pure_ok.mp h
    exact valid
  · contradiction

private theorem View.advance_valid {proj : Projection} {next : View}
    (typed : TypedSlots layouts decls xs) (valid : view.valid)
    (h : advance layouts b xs view proj = .ok next) : next.valid := by
  rw [advance.eq_def] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    cases pure_ok.mp h
    exact Origin.child_valid valid
  · obtain ⟨_, hr, h⟩ := bind_ok.mp h
    exact fromValue_valid (Origin.read_valid typed valid hr) h
  · obtain ⟨⟨_, _, _, _⟩, hs, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    cases pure_ok.mp h
    exact sequence_valid valid hs
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact Origin.child_valid valid
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h <;> try contradiction
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact Origin.child_valid valid
  · split at h <;> try contradiction
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact Origin.child_valid valid
  · contradiction

private theorem View.path_valid {path : List Projection} {next : View}
    (typed : TypedSlots layouts decls xs) (valid : view.valid)
    (h : path.foldlM (advance layouts b xs) view = .ok next) : next.valid := by
  induction path generalizing view with
  | nil => cases pure_ok.mp h; exact valid
  | cons proj rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    exact ih (advance_valid typed valid ha) h

private theorem View.resolve_valid (typed : TypedSlots layouts b.locals xs)
    (h : resolve layouts b xs p = .ok view) : view.valid := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  refine path_valid typed ?_ h
  exact True.intro

theorem readView_valid (typed : TypedSlots layouts b.locals xs)
    (h : readView layouts b xs p = .ok v) : v.valid := by
  obtain ⟨_, resolved, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact Origin.read_valid typed (View.resolve_valid typed resolved) h
  · exact Origin.read_valid typed (View.resolve_valid typed resolved) h

theorem borrow_valid {mode : RefMode} (typed : TypedSlots layouts b.locals xs)
    (resolved : View.resolve layouts b xs p = .ok view)
    (h : view.borrow layouts xs mode = .ok v) : v.valid := by
  have valid := View.resolve_valid typed resolved
  cases view with
  | slice =>
    obtain ⟨_, hr, h⟩ := bind_ok.mp h
    split at h
    · cases pure_ok.mp h; exact True.intro
    · refine snapshotSlice_valid ?_ h
      refine Origin.read_valid typed ?_ hr
      exact valid
  | cell =>
    simp only [View.borrow] at h
    split at h <;> try contradiction
    rename_i hr
    split at h <;> try contradiction
    split at h <;> cases pure_ok.mp h
    · exact True.intro
    · have hv := Origin.read_valid typed (by exact valid) hr
      exact hv

end SomeLang.Machine
