import SomeLang.Proof.Contract

/-!
A caller may reason about the actual callee frame by execution or by
applying a checked contract. The theorem must refer to this program's body
and layouts. A theorem about another capture needs a separate transport.
-/

namespace SomeLang.Proof

/-- Preserve the origin of an obligation until the tactic can label it.
This wrapper reduces to the proposition itself in the kernel. -/
@[cbv_opaque] def Obligation (_point : Point) (_fault : Option Fault)
    (condition : Prop) : Prop := condition

/-- An abort must meet the caller's postcondition. A successful call
must resume at a reachable state and check the rest of the caller. -/
@[cbv_opaque] def Invoke (p : Program) (s : State) (post : Outcome → Prop)
    (next : State → Prop) : Prop :=
  TotalFrom p post s ∨ ∃ t, Reachable p s t ∧ next t

variable {p : Program} {post : Outcome → Prop} {next : State → Prop} {s : State}

/-- Mark the subgoal that continues execution. A theorem can also generate
proof obligations for its preconditions, in any order. -/
def ContinueAt (check : Prop) : Prop := check

/-- Inline the callee. The continuation starts in the new frame. -/
theorem Invoke.expand (body : ContinueAt (next s)) : Invoke p s post next :=
  .inr ⟨s, .refl, body⟩

private theorem valid_args {args : List Value} {pre : State → Prop} (h : Start p args pre) :
    ∀ v ∈ args, v.valid := by
  by_cases ok : args.all (fun v => decide v.valid) = true
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp ok v hv)
  unfold Start init at h
  cases lookup : p.bodies[p.entry]? <;> simp only [lookup, ok, Bool.false_eq_true, ↓reduceIte] at h

/-- A return theorem must match the callee's initial frame and the caller's
destination. The postcondition still applies at the actual continuation. -/
theorem Invoke.summary {args : List Value} {v : Value} {updates : List Slot}
    {callee resumed : Frame} {caller : Caller} {older : List Caller} {body : Body}
    (spec : Returns {p with entry := callee.body} args v updates)
    (lookup : p.bodies[callee.body]? = some body)
    (enter : Machine.enter callee.body body args p.layouts = .ok callee)
    (write : Machine.resume p.bodies caller v p.layouts updates = .ok resumed)
    (continueAt : ContinueAt (next ⟨resumed, older⟩)) :
    Invoke p ⟨callee, caller :: older⟩ post next := by
  have start : init p callee.body args = .running {frame := callee} :=
    init_eq_running lookup (valid_args spec) enter
  obtain ⟨n, _, result⟩ := spec.resume start write older
  exact .inr ⟨_, reachable_iff.mpr ⟨n, result⟩, continueAt⟩

/-- A symbolic slice can leave bounds or length checks in the writeback.
Keep each check in the continuation so the proof can use the path conditions. -/
def AfterReturn (p : Program) (caller : Caller) (older : List Caller) (v : Value)
    (updates : List Slot) (next : State → Prop) : Prop :=
  match Machine.resume p.bodies caller v p.layouts updates with
  | .ok resumed => next ⟨resumed, older⟩
  | .error fault => Obligation caller.frame.point (some fault) False

theorem Invoke.resume {args : List Value} {v : Value} {updates : List Slot}
    {callee : Frame} {caller : Caller} {older : List Caller} {body : Body}
    (spec : Returns {p with entry := callee.body} args v updates)
    (lookup : p.bodies[callee.body]? = some body)
    (enter : Machine.enter callee.body body args p.layouts = .ok callee)
    (continueAt : ContinueAt (AfterReturn p caller older v updates next)) :
    Invoke p ⟨callee, caller :: older⟩ post next := by
  unfold ContinueAt AfterReturn at continueAt
  cases write : Machine.resume p.bodies caller v p.layouts updates <;> rw [write] at continueAt
  · exact False.elim continueAt
  · exact Invoke.summary spec lookup enter write continueAt

/-- The caller must work for every result allowed by the callee contract.
The callee's preconditions are established before the witness is available. -/
theorem Invoke.witness {α : Type} {args : List Value} {property : α → Prop}
    {result : α → Value} {updates : α → List Slot}
    {callee : Frame} {caller : Caller} {older : List Caller} {body : Body}
    (spec : ∃ y, property y ∧ Returns {p with entry := callee.body} args (result y) (updates y))
    (lookup : p.bodies[callee.body]? = some body)
    (enter : Machine.enter callee.body body args p.layouts = .ok callee)
    (continueAt : ∀ y, property y →
      ContinueAt (AfterReturn p caller older (result y) (updates y) next)) :
    Invoke p ⟨callee, caller :: older⟩ post next := by
  obtain ⟨y, property, returned⟩ := spec
  exact Invoke.resume returned lookup enter (continueAt y property)

/-- An abort contract does not specify the exact instruction. The caller
must therefore accept the specified abort at every possible point. -/
theorem Invoke.abort {args : List Value} {reason : AbortReason}
    {callee : Frame} {caller : Caller} {older : List Caller} {body : Body}
    (spec : Aborts {p with entry := callee.body} args reason)
    (lookup : p.bodies[callee.body]? = some body)
    (enter : Machine.enter callee.body body args p.layouts = .ok callee)
    (accept : ∀ pc, ContinueAt (Obligation caller.frame.point (some (.abort reason))
      (post (.failed pc (.abort reason))))) :
    Invoke p ⟨callee, caller :: older⟩ post next := by
  have start : init p callee.body args = .running {frame := callee} :=
    init_eq_running lookup (valid_args spec) enter
  obtain ⟨pc, done⟩ := spec.propagate start (caller :: older)
  obtain ⟨n, result⟩ := finishes_iff.mp done
  exact .inl ⟨n, .failed pc (.abort reason), result, accept pc⟩

end SomeLang.Proof
