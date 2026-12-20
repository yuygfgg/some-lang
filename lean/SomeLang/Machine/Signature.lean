import SomeLang.Machine.Step
import SomeLang.Machine.Arguments.Lemmas

/-!
A function returns its declared result and one update per exclusive
parameter. The update order follows the declaration order, even when a
callee has moved or released the original reference holders.
-/

namespace SomeLang

/-- The oldest activation owns the result that stops execution. -/
def State.entry (s : State) : Nat :=
  s.stack.foldl (fun _ caller => caller.frame.body) s.frame.body

/-- Return values cannot expose references or private slice storage.
The backing slots correspond exactly to the exclusive parameter list. -/
structure Body.Output (layouts : List Layout) (b : Body) (v : Value)
    (updates : List Slot) : Prop where
  result : b.locals[b.returnLocal]?.map Local.ty = some v.ty
  directLoans : v.ty.mayHoldLoan layouts = false
  publicType : v.ty.isInternal = false
  parameters : TypedSlots layouts b.backingLocals updates
  contract : Machine.UpdateContract layouts b.backingLocals v updates

namespace Body.Output

variable {layouts : List Layout} {b : Body} {v : Value}
  {updates : List Slot} {i : Nat} {decl : Local}

theorem owned (h : b.Output layouts v updates) : v.ty.isRef = false := by
  have closed := h.directLoans
  cases eq : v.ty <;> rw [eq] at closed <;> first | exact closed | rfl

/-- A non-restored cell requires both an explicit contract on the parameter
and the corresponding error tag on the result. -/
theorem exception {s : Slot} (h : b.Output layouts v updates)
    (param : b.backingLocals[i]? = some decl) (slot : updates[i]? = some s)
    (missing : Machine.restored layouts s = false) :
    ∃ tag id fields, decl.role = .vacantParameter tag ∧ decl.ty.isInternal = false ∧
      v = .aggregate id (some tag) fields := by
  apply Machine.vacancy_case
  have valid := h.contract param slot
  cases permitted : Machine.allowsVacancy decl v with
  | false =>
    rw [permitted] at valid
    exact False.elim (Bool.false_ne_true (missing.symm.trans valid))
  | true => rfl

/-- Read the post-state for a parameter whose target must be restored. -/
theorem update (h : b.Output layouts v updates)
    (param : b.backingLocals[i]? = some decl)
    (required : Machine.allowsVacancy decl v = false) :
    ∃ value, updates[i]? = some (.present value) ∧ value.ty = decl.ty ∧ value.valid ∧
      value.matchesLayout layouts true = true ∧
      Machine.restored layouts (.present value) = true := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp param
  rw [← h.parameters.length] at bound
  have slot := List.getElem?_eq_getElem bound
  have checked := h.contract param slot
  rw [required] at checked
  cases eq : updates[i] with
  | dead => rw [eq] at checked; contradiction
  | live arg =>
    cases arg with
    | none => rw [eq] at checked; contradiction
    | some value =>
      obtain ⟨ty, valid, shape⟩ := h.parameters.fits param slot value eq
      rw [eq] at slot checked
      exact ⟨value, slot, ty, valid, shape, checked⟩

/-- Every backing cell must be restored on success and for functions
without vacancy-permitting parameters. -/
theorem restored (h : b.Output layouts v updates)
    (required : ∀ d ∈ b.backingLocals, Machine.allowsVacancy d v = false) :
    Machine.Restored layouts updates := by
  intro s hs
  obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp hs
  have bound := (List.getElem?_eq_some_iff.mp slot).choose
  rw [h.parameters.length] at bound
  have declared := List.getElem?_eq_getElem bound
  obtain ⟨value, eq, _, valid, _, checked⟩ :=
    h.update declared (required _ (List.mem_of_getElem? declared))
  have present := Option.some.inj (slot.symm.trans eq)
  rw [present]
  exact ⟨value, rfl, valid, checked⟩

end Body.Output

def Status.fromEntry (p : Program) (entry : Nat) : Status → Prop
  | .running s => s.entry = entry
  | .stopped (.returned v updates) =>
    ∃ b, p.bodies[entry]? = some b ∧ b.Output p.layouts v updates
  | .stopped (.failed ..) => True

namespace Machine

variable {layouts : List Layout} {b : Body} {xs updates : Slots} {v : Value}

theorem bodyAt_ok {bodies : List Body} {id : Nat} (h : bodyAt bodies id = .ok b) :
    bodies[id]? = some b := by
  unfold bodyAt at h
  split at h <;> first | contradiction | cases h; assumption

theorem result_type (h : result b xs layouts = .ok v) :
    b.locals[b.returnLocal]?.map Local.ty = some v.ty ∧
      v.ty.mayHoldLoan layouts = false ∧ v.ty.isInternal = false := by
  obtain ⟨d, hd, h⟩ := bind_ok.mp h
  rw [declaration_ok hd]
  dsimp only at h
  split at h <;> try contradiction
  rename_i owned
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  split at h
  · rename_i unit
    cases pure_ok.mp h
    exact ⟨congrArg some unit, rfl, rfl⟩
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i same
  cases pure_ok.mp h
  simp only [Option.map_some]
  simp at same owned
  rw [same]
  exact ⟨rfl, owned⟩

theorem output_typed (typed : TypedSlots layouts b.executionLocals xs)
    (read : result b xs layouts = .ok v) (post : collect layouts b xs v = .ok updates) :
    b.Output layouts v updates := by
  obtain ⟨ty, owner, publicType⟩ := result_type read
  have contract : UpdateContract layouts b.backingLocals v updates := collect_contract post
  simp only [collect] at post
  split at post <;> try contradiction
  cases pure_ok.mp post
  refine ⟨ty, owner, publicType, ?_, contract⟩
  simpa only [Body.executionLocals, List.drop_left] using typed.drop b.locals.length

end Machine
end SomeLang
