import SomeLang.Machine.Trace
import SomeLang.Machine.Signature
import SomeLang.Machine.Intrinsic.Lemmas

/-!
The interpreter preserves the declared type and range of every occupied
slot. This invariant also covers suspended callers. It permits vacant and
dead slots and does not assume that all instructions will succeed.
-/

namespace SomeLang

variable {layouts : List Layout}

namespace Machine

variable {b : Body} {xs : Slots} {v : Value}

private theorem bindArgs_typed {decls : List Local} {args : List Value}
    (valid : ∀ a ∈ args, a.valid ∧ a.matchesLayout layouts true = true)
    (h : bindArgs decls args = .ok xs) : TypedSlots layouts decls xs := by
  induction decls generalizing args xs with
  | nil =>
    cases args with
    | nil =>
      cases h
      exact ⟨rfl, by intro i v hv; simp at hv⟩
    | cons => contradiction
  | cons d rest ih =>
    rw [bindArgs.eq_def] at h
    dsimp only at h
    split at h
    · contradiction
    · split at h <;> try contradiction
      rename_i matchesType
      simp only [bind_ok, pure_ok] at h
      obtain ⟨ys, hb, rfl⟩ := h
      apply (ih (fun a ha => valid a (List.mem_cons_of_mem _ ha)) hb).cons
      intro w hw
      cases hw
      exact ⟨matchesType, valid _ (by simp)⟩
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨ys, hb, rfl⟩ := h
      exact (ih valid hb).cons (by intro _ hv; cases hv)

private theorem result_valid {decls : List Local} (typed : TypedSlots layouts decls xs)
    (h : result b xs layouts = .ok v) :
    v.valid ∧ v.matchesLayout layouts true = true := by
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨s, hs, h⟩ := bind_ok.mp h
  split at h
  · cases pure_ok.mp h
    exact ⟨True.intro, rfl⟩
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases pure_ok.mp h
  have hv := typed.value (slot_ok hs)
  exact ⟨hv.1, hv.2.1⟩

end Machine

/-- Frame storage agrees with the owning body. -/
def Frame.typed (bodies : List Body) (layouts : List Layout) (f : Frame) : Prop :=
  ∃ b, Machine.bodyAt bodies f.body = .ok b ∧ TypedSlots layouts b.executionLocals f.locals

def State.typed (p : Program) (s : State) : Prop :=
  s.frame.typed p.bodies p.layouts ∧ ∀ c ∈ s.stack, c.frame.typed p.bodies p.layouts

/-- A running state has typed slots. A returned value is representable. -/
def Status.typed (p : Program) : Status → Prop
  | .running s => s.typed p
  | .stopped (.returned v updates) =>
    v.valid ∧ v.matchesLayout p.layouts true = true ∧ Machine.ValidUpdates p.layouts updates
  | .stopped (.failed ..) => True

namespace Machine

variable {b : Body} {bodies : List Body} {f : Frame}

private theorem enter_typed {allowVacant : Bool} {id : Nat} {args : List Value} (hb : bodyAt bodies id = .ok b)
    (valid : ∀ a ∈ args, a.valid) (h : enter id b args layouts allowVacant = .ok f) :
    f.typed bodies layouts ∧ f.body = id := by
  simp only [enter] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i shape
  obtain ⟨_, slots, h⟩ := bind_ok.mp h
  cases pure_ok.mp h
  refine ⟨⟨b, hb, bindArgs_typed (prepareArgs_valid ?_) slots⟩, rfl⟩
  intro v hv
  have shaped := List.all_eq_true.mp shape v hv
  refine ⟨valid v hv, ?_⟩
  cases allowVacant
  · exact Value.allowVacant shaped
  · exact shaped

private theorem resume_typed {v : Value} {c : Caller} {updates : Slots}
    (caller : c.frame.typed bodies layouts) (valid : v.valid) (restored : ValidUpdates layouts updates)
    (h : resume bodies c v layouts updates = .ok f) :
    f.typed bodies layouts ∧ f.body = c.frame.body := by
  obtain ⟨b, hb, slots⟩ := caller
  simp only [resume, hb, bind_ok, Except.ok.injEq, pure_ok] at h
  obtain ⟨_, rfl, _, hr, _, written, rfl⟩ := h
  exact ⟨⟨b, hb, write_typed (restoreArgs_typed slots restored hr) valid written⟩, rfl⟩

private def Action.typed (bodies : List Body) (layouts : List Layout) (source : Nat) :
    Action → Prop
  | .next frame => frame.typed bodies layouts ∧ frame.body = source
  | .call frame caller =>
    frame.typed bodies layouts ∧ caller.frame.typed bodies layouts ∧ caller.frame.body = source
  | .ret v updates =>
    v.valid ∧ v.matchesLayout layouts true = true ∧ ValidUpdates layouts updates ∧
    ∃ b, bodies[source]? = some b ∧ b.Output layouts v updates

private theorem startCall_typed {callee dst next : Nat} {args : List Operand} {action : Action}
    (hb : bodyAt bodies f.body = .ok b) (typed : TypedSlots layouts b.executionLocals f.locals)
    (h : startCall bodies layouts f b callee args dst next = .ok action) :
    action.typed bodies layouts f.body := by
  simp only [startCall, bind_ok, pure_ok] at h
  obtain ⟨_, target, ⟨_, _⟩, args, _, frozen, _, initFrame, rfl⟩ := h
  obtain ⟨valid, keep⟩ := takeArgs_typed typed args
  exact ⟨(enter_typed target (passArgs_valid typed valid frozen) initFrame).1,
    ⟨b, hb, keep⟩, rfl⟩

private theorem terminator_typed {term : Term} {action : Action}
    (hb : bodyAt bodies f.body = .ok b) (typed : TypedSlots layouts b.executionLocals f.locals)
    (h : terminator bodies layouts f b term = .ok action) :
    action.typed bodies layouts f.body := by
  cases term <;> simp only [terminator, bind_ok, pure_ok, Except.ok.injEq] at h
  case goto => cases h; exact ⟨⟨b, hb, typed⟩, rfl⟩
  case branch =>
    obtain ⟨_, _, h⟩ := h
    split at h <;> try contradiction
    cases h
    exact ⟨⟨b, hb, typed⟩, rfl⟩
  case switchTag =>
    obtain ⟨_, read, h⟩ := h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨⟨b, hb, (loadPlace_typed typed typed read).1⟩, rfl⟩
  case call => exact startCall_typed hb typed h
  case invoke =>
    obtain ⟨_, _, call⟩ := h
    exact startCall_typed hb typed call
  case bitCast =>
    obtain ⟨⟨_, _⟩, took, _, converted, _, written, rfl⟩ := h
    exact ⟨⟨b, hb, write_typed (take_typed typed took).2
      (Numeric.bitCast_valid converted) written⟩, rfl⟩
  case len =>
    obtain ⟨⟨_, _⟩, took, _, _, ⟨_, _, _, _⟩, _, _, _, _, checked, _, written, rfl⟩ := h
    exact ⟨⟨b, hb, write_typed (take_typed typed took).2
      (Numeric.checked_valid checked) written⟩, rfl⟩
  case intrinsic =>
    obtain ⟨_, executed, rfl⟩ := h
    exact ⟨⟨b, hb, intrinsic_typed typed executed⟩, rfl⟩
  case ret =>
    obtain ⟨_, readResult, _, updates, rfl⟩ := h
    obtain ⟨valid, shape⟩ := result_valid typed readResult
    exact ⟨valid, shape, collect_valid typed updates, b, bodyAt_ok hb,
      output_typed typed readResult updates⟩
  case abort => contradiction
  case unreachable => contradiction

private theorem transition_typed {action : Action} (frame : f.typed bodies layouts)
    (h : transition bodies layouts f = .ok action) :
    action.typed bodies layouts f.body := by
  obtain ⟨b, hb, typed⟩ := frame
  obtain ⟨body, hbody, h⟩ := bind_ok.mp h
  cases Except.ok.inj (hbody.symm.trans hb)
  split at h <;> try contradiction
  split at h
  · obtain ⟨_, hop, h⟩ := bind_ok.mp h
    cases pure_ok.mp h
    exact ⟨⟨_, hbody, operation_typed typed hop⟩, rfl⟩
  · split at h <;> try contradiction
    exact terminator_typed hbody typed h

end Machine

variable {p : Program} {s : State}

private theorem step_invariant (h : s.typed p) :
    (step p s).typed p ∧ (step p s).fromEntry p s.entry := by
  obtain ⟨active, stack⟩ := h
  unfold step
  cases ha : Machine.transition p.bodies p.layouts s.frame with
  | error => exact ⟨True.intro, True.intro⟩
  | ok a =>
    have ok := Machine.transition_typed active ha
    cases a with
    | next f =>
      exact ⟨⟨ok.1, stack⟩, by simp only [Machine.dispatch, Status.fromEntry, State.entry, ok.2]⟩
    | call f c =>
      refine ⟨⟨ok.1, ?_⟩, ?_⟩
      · intro caller hc
        rcases List.mem_cons.mp hc with rfl | mem
        · exact ok.2.1
        · exact stack caller mem
      · simp only [Machine.dispatch, Status.fromEntry, State.entry, List.foldl_cons, ok.2.2]
    | ret v updates =>
      obtain ⟨valid, shape, restored, out⟩ := ok
      cases hs : s.stack with
      | nil =>
        refine ⟨⟨valid, shape, restored⟩, ?_⟩
        simpa only [Machine.dispatch, Machine.finish, Status.fromEntry, State.entry, hs,
          List.foldl_nil] using out
      | cons caller rest =>
        rw [hs] at stack
        simp only [Machine.dispatch, Machine.finish]
        cases hr : Machine.resume p.bodies caller v p.layouts updates with
        | error => exact ⟨True.intro, True.intro⟩
        | ok f =>
          obtain ⟨resumed, same⟩ := Machine.resume_typed (stack caller (by simp)) valid restored hr
          refine ⟨⟨resumed, fun c hc => stack c (List.mem_cons_of_mem _ hc)⟩, ?_⟩
          simp only [Status.fromEntry, State.entry, hs, List.foldl_cons, same]

/-- All callers and the active frame have valid slots after each instruction. -/
theorem step_typed (h : s.typed p) : (step p s).typed p := (step_invariant h).1

theorem step_fromEntry (h : s.typed p) : (step p s).fromEntry p s.entry :=
  (step_invariant h).2

private theorem init_invariant (p : Program) (entry : Nat) (args : List Value) :
    (init p entry args).typed p ∧ (init p entry args).fromEntry p entry := by
  unfold init
  split
  · exact ⟨True.intro, True.intro⟩
  · rename_i body hbody
    have hb : Machine.bodyAt p.bodies entry = .ok body := by simp [Machine.bodyAt, hbody]
    dsimp only
    split
    · rename_i hargs
      have valid : ∀ v ∈ args, v.valid := by simpa using hargs
      split
      · rename_i entered
        obtain ⟨frame, same⟩ := Machine.enter_typed hb valid entered
        exact ⟨⟨frame, by simp⟩, same⟩
      · exact ⟨True.intro, True.intro⟩
    · exact ⟨True.intro, True.intro⟩

theorem init_typed (p : Program) (entry : Nat) (args : List Value) :
    (init p entry args).typed p := (init_invariant p entry args).1

theorem run_fromEntry {entry : Nat} {status : Status} (typed : status.typed p)
    (root : status.fromEntry p entry) (fuel : Nat) :
    (run p fuel status).fromEntry p entry := by
  induction fuel generalizing status with
  | zero => exact root
  | succ k ih =>
    cases status with
    | stopped => exact root
    | running s =>
      change s.entry = entry at root
      subst entry
      exact ih (step_typed typed) (step_fromEntry typed)

theorem run_typed {status : Status} (h : status.typed p) (fuel : Nat) :
    (run p fuel status).typed p := by
  induction fuel generalizing status with
  | zero => exact h
  | succ k ih =>
    cases status with
    | stopped => exact h
    | running s => exact ih (step_typed h)

theorem execute_typed (p : Program) (args : List Value) (fuel : Nat) :
    (execute p args fuel).typed p :=
  run_typed (init_typed p p.entry args) fuel

/-- Every recorded frame agrees with its own declarations. All states
in the trace return to the same entry, including inside nested calls. -/
theorem runTrace_typed {entry fuel : Nat} {args : List Value}
    (h : s ∈ (runTrace p fuel (init p entry args)).1) :
    s.typed p ∧ s.entry = entry := by
  obtain ⟨i, observed⟩ := List.mem_iff_getElem?.mp h
  have reached := (runTrace_observed.mp observed).2
  obtain ⟨typed, root⟩ := init_invariant p entry args
  have valid := run_typed typed i
  have caller := run_fromEntry typed root i
  rw [reached] at valid caller
  exact ⟨valid, caller⟩

theorem returned_valid {args : List Value} {fuel : Nat} {v : Value} {updates : List Slot}
    (h : execute p args fuel = .stopped (.returned v updates)) : v.valid := by
  have ok := execute_typed p args fuel
  rw [h] at ok
  exact ok.1

theorem returned_updates_valid {args : List Value} {fuel : Nat} {v : Value} {updates : List Slot}
    (h : execute p args fuel = .stopped (.returned v updates)) :
    Machine.ValidUpdates p.layouts updates := by
  have ok := execute_typed p args fuel
  rw [h] at ok
  exact ok.2.2

/-- The selected entry determines the result declaration and the order
of the returned backing slots, including after nested calls. -/
theorem returned_signature {args : List Value} {fuel : Nat} {entry : Nat}
    {v : Value} {updates : List Slot}
    (h : run p fuel (init p entry args) = .stopped (.returned v updates)) :
    ∃ b, p.bodies[entry]? = some b ∧ b.Output p.layouts v updates := by
  obtain ⟨typed, root⟩ := init_invariant p entry args
  have out := run_fromEntry typed root fuel
  rw [h] at out
  exact out

theorem execute_signature {args : List Value} {fuel : Nat} {v : Value} {updates : List Slot}
    (h : execute p args fuel = .stopped (.returned v updates)) :
    ∃ b, p.bodies[p.entry]? = some b ∧ b.Output p.layouts v updates :=
  returned_signature h

/-- Neither the result nor a returned backing slot carries an active
descriptor. This includes the members of a local slice pair. -/
theorem returned_noLoans {args : List Value} {entry fuel : Nat} {v : Value} {updates : List Slot}
    (h : run p fuel (init p entry args) = .stopped (.returned v updates)) :
    Machine.heldLoans (.present v) = [] ∧ ∀ s ∈ updates, Machine.heldLoans s = [] := by
  obtain ⟨b, _, out⟩ := returned_signature h
  have typed := run_typed (init_typed p entry args) fuel
  rw [h] at typed
  refine ⟨Machine.heldLoans_empty typed.2.1 out.directLoans, ?_⟩
  intro slot member
  obtain ⟨i, atSlot⟩ := List.mem_iff_getElem?.mp member
  have bound := (List.getElem?_eq_some_iff.mp atSlot).choose
  rw [out.parameters.length] at bound
  exact Machine.checkUpdate_heldLoans (out.contract (List.getElem?_eq_getElem bound) atSlot)

theorem returned_restored {args : List Value} {fuel : Nat} {v : Value} {updates : List Slot}
    (h : execute p args fuel = .stopped (.returned v updates))
    (required : ∀ b, p.bodies[p.entry]? = some b →
      ∀ d ∈ b.backingLocals, Machine.allowsVacancy d v = false) :
    Machine.Restored p.layouts updates := by
  obtain ⟨b, hb, out⟩ := execute_signature h
  exact out.restored (required b hb)

end SomeLang
