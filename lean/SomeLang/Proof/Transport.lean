import SomeLang.Proof.Contract

/-!
A separately compiled entry can use different body numbers from its caller.
Compare every body of the source capture after translating all call targets.
The two programs must agree on layouts, local declarations, instructions,
and control flow. The target may contain additional bodies.

To reuse a helper proved inside a wrapper, take its reachable subprogram.
The kernel checks a renaming from that subprogram to each larger capture.
Reflection transfers the wrapper proof to the helper. Transport then
transfers the helper proof to the new caller.
-/

namespace SomeLang.Proof

namespace Transport

-- The compiler numbers each possible callee when it first encounters
-- that body while scanning blocks. Each distinct body enters the queue once.
private def discover (q : Program) : Nat → Nat → List Nat → List Nat
  | 0, _, order => order
  | remaining + 1, cursor, order =>
    match order[cursor]?.bind (fun i => q.bodies[i]?) with
    | none => order
    | some body =>
      let next := body.blocks.foldl (fun ids b =>
        b.term.callees.foldl (fun seen id =>
          if seen.contains id then seen else seen ++ [id]) ids) order
      discover q remaining (cursor + 1) next

/-- Propose a numbering for the capture rooted at this entry.
`Renaming` checks the proposal against the entire source program. -/
def callOrder (q : Program) : List Nat := discover q q.bodies.length 0 [q.entry]

/-- An invalid source index remains invalid even if the caller has more bodies. -/
def destination (q : Program) (ids : List Nat) (i : Nat) : Nat :=
  ids[i]?.getD q.bodies.length

variable (r : Nat → Nat)

def term : Term → Term
  | .call callee args dst next => .call (r callee) args dst next
  | .invoke callee targets args dst next => .invoke callee (targets.map r) args dst next
  | t => t

def block (b : Block) : Block := { b with term := term r b.term }

def body (b : Body) : Body := { b with blocks := b.blocks.map (block r) }

/-- Select the current entry and every body that it can call. Number the
selected bodies from zero. A `Renaming` must validate this proposed table
before a contract can use it. The layout table stays unchanged. -/
def subprogram (p : Program) : Program :=
  let ids := callOrder p
  let selected := ids.filterMap fun i => p.bodies[i]?.map (body (ids.idxOf ·))
  ⟨selected, 0, p.layouts⟩

def frame (f : Frame) : Frame := { f with body := r f.body }

def caller (c : Caller) : Caller := { c with frame := frame r c.frame }

def state (s : State) : State := ⟨frame r s.frame, s.stack.map (caller r)⟩

def point (pc : Point) : Point := { pc with body := r pc.body }

def outcome : Outcome → Outcome
  | .returned v updates => .returned v updates
  | .failed pc fault => .failed (point r pc) fault

def status : Status → Status
  | .running s => .running (state r s)
  | .stopped o => .stopped (outcome r o)

def action : Machine.Action → Machine.Action
  | .next f => .next (frame r f)
  | .call f c => .call (frame r f) (caller r c)
  | .ret v updates => .ret v updates

end Transport

open Transport

/-- Supply a target body number for every source body in declaration order.
The kernel can check concrete captures with `constructor <;> rfl`. -/
structure Renaming (p q : Program) (ids : List Nat) : Prop where
  layouts : q.layouts = p.layouts
  entry : q.entry = destination q ids p.entry
  code : ids.map (fun i => q.bodies[i]?) =
    p.bodies.map (fun b => some (body (destination q ids) b))

namespace Renaming

variable {p q : Program} {ids : List Nat}

theorem lookup (h : Renaming p q ids) (i : Nat) :
    q.bodies[destination q ids i]? = p.bodies[i]?.map (body (destination q ids)) := by
  have size : ids.length = p.bodies.length := by simpa using congrArg List.length h.code
  cases atId : ids[i]? with
  | none =>
    have missing : p.bodies[i]? = none := by
      rw [List.getElem?_eq_none_iff, ← size]
      exact List.getElem?_eq_none_iff.mp atId
    simp [destination, atId, missing]
  | some index =>
    have eq := congrArg (fun entries => entries[i]?) h.code
    simp [atId] at eq
    cases src : p.bodies[i]? <;> simpa [destination, atId, src] using congrArg Option.join eq

private theorem sameBind {α β : Type} {x : Except Fault α} {left right : α → Except Fault β}
    {transform : β → β} (k : ∀ a, left a = transform <$> right a) :
    (x >>= left) = transform <$> (x >>= right) := by
  cases x with
  | error _ => rfl
  | ok a => exact k a

private theorem mappedBind {α β : Type} {x : Except Fault α} {left right : α → Except Fault β}
    {f : α → α} {g : β → β} (k : ∀ a, left (f a) = g <$> right a) :
    ((f <$> x) >>= left) = g <$> (x >>= right) := by
  cases x with
  | error _ => rfl
  | ok a => exact k a

theorem bodyAt (h : Renaming p q ids) (i : Nat) :
    Machine.bodyAt q.bodies (destination q ids i) =
      body (destination q ids) <$> Machine.bodyAt p.bodies i := by
  unfold Machine.bodyAt
  rw [h.lookup]
  cases p.bodies[i]? <;> rfl

theorem enter (r : Nat → Nat) (i : Nat) (b : Body) (args : List Value)
    (layouts : List Layout) (internal : Bool) :
    Machine.enter (r i) (body r b) args layouts internal =
      frame r <$> Machine.enter i b args layouts internal := by
  unfold Machine.enter
  split <;> split <;> try rfl
  apply sameBind
  intro locals
  rfl

private theorem execution_body (r : Nat → Nat) (b : Body) :
    (body r b).forExecution = b.forExecution := rfl

private theorem startCall (h : Renaming p q ids) (f : Frame) (b : Body)
    (callee : Nat) (args : List Operand) (dst next : Nat) :
    Machine.startCall q.bodies p.layouts (frame (destination q ids) f)
      (body (destination q ids) b) (destination q ids callee) args dst next =
    action (destination q ids) <$> Machine.startCall p.bodies p.layouts f b callee args dst next := by
  simp only [Machine.startCall, execution_body, h.bodyAt]
  apply mappedBind
  intro target
  apply sameBind
  rintro ⟨values, locals⟩
  apply sameBind
  intro inputs
  rw [enter]
  apply mappedBind
  intro calleeFrame
  rfl

theorem terminator (h : Renaming p q ids) (f : Frame) (b : Body) (t : Term) :
    Machine.terminator q.bodies q.layouts (frame (destination q ids) f)
      (body (destination q ids) b) (term (destination q ids) t) =
    action (destination q ids) <$> Machine.terminator p.bodies p.layouts f b t := by
  rw [h.layouts]
  cases t <;> simp only [term, Machine.terminator, execution_body]
  case goto => rfl
  case branch =>
    apply sameBind
    intro v
    cases v <;> rfl
  case switchTag arg targets =>
    apply sameBind
    rintro ⟨v, locals⟩
    cases v <;> try rfl
    rename_i layout tag fields
    cases tag with
    | none => rfl
    | some tag => dsimp only; cases targets.lookup tag <;> rfl
  case call => exact h.startCall f b _ _ _ _
  case invoke =>
    rw [Machine.invokeTarget_map]
    apply mappedBind
    intro callee
    exact h.startCall f b callee _ _ _
  case bitCast =>
    apply sameBind
    rintro ⟨v, rest⟩
    apply sameBind
    intro cast
    apply sameBind
    intro locals
    rfl
  case len =>
    apply sameBind
    rintro ⟨ref, rest⟩
    apply sameBind
    intro view
    apply sameBind
    rintro ⟨elem, origin, start, length⟩
    apply sameBind
    intro _
    apply sameBind
    intro size
    apply sameBind
    intro locals
    rfl
  case intrinsic =>
    apply sameBind
    intro locals
    rfl
  case ret =>
    apply sameBind
    intro v
    apply sameBind
    intro updates
    rfl
  case abort => rfl
  case unreachable => rfl

private theorem atTerm {left right : Except Fault Machine.Action}
    {transform : Machine.Action → Machine.Action} (test : Prop) [Decidable test]
    (ok : left = transform <$> right) :
    (if test then left else .error .invalidPoint) =
      transform <$> (if test then right else .error .invalidPoint) := by
  split
  · exact ok
  · rfl

theorem transition (h : Renaming p q ids) (f : Frame) :
    Machine.transition q.bodies q.layouts (frame (destination q ids) f) =
    action (destination q ids) <$> Machine.transition p.bodies p.layouts f := by
  unfold Machine.transition
  simp only [frame, h.bodyAt]
  apply mappedBind
  intro b
  cases get : b.blocks[f.block]? with
  | none => simp [body, List.getElem?_map, get]; rfl
  | some blk =>
    simp only [body, List.getElem?_map, get, Option.map_some, block]
    cases op : blk.ops[f.operation]? with
    | some ins =>
      rw [h.layouts]
      apply sameBind
      intro locals
      rfl
    | none =>
      exact atTerm (f.operation = blk.ops.length) (h.terminator f b blk.term)

theorem resume (h : Renaming p q ids) (c : Caller) (v : Value) (updates : List Slot) :
    Machine.resume q.bodies (caller (destination q ids) c) v q.layouts updates =
      frame (destination q ids) <$> Machine.resume p.bodies c v p.layouts updates := by
  unfold Machine.resume
  simp only [caller, frame, h.bodyAt, h.layouts]
  apply mappedBind
  intro b
  apply sameBind
  intro restored
  apply sameBind
  intro locals
  rfl

theorem dispatch (h : Renaming p q ids) (pc : Point) (stack : List Caller)
    (act : Except Fault Machine.Action) :
    Machine.dispatch q.bodies q.layouts (point (destination q ids) pc)
      (stack.map (caller (destination q ids))) (action (destination q ids) <$> act) =
    status (destination q ids) (Machine.dispatch p.bodies p.layouts pc stack act) := by
  cases act with
  | error => rfl
  | ok act =>
    cases act with
    | next | call => rfl
    | ret v updates =>
      cases stack with
      | nil => rfl
      | cons c rest =>
        simp only [Functor.map, Except.map, action, List.map_cons, Machine.dispatch, Machine.finish]
        rw [h.resume]
        cases Machine.resume p.bodies c v p.layouts updates <;> rfl

theorem step (h : Renaming p q ids) (s : State) :
    SomeLang.step q (state (destination q ids) s) =
      status (destination q ids) (SomeLang.step p s) := by
  unfold SomeLang.step
  simp only [state, h.transition]
  exact h.dispatch s.frame.point s.stack (Machine.transition p.bodies p.layouts s.frame)

theorem run (h : Renaming p q ids) (fuel : Nat) (s : Status) :
    SomeLang.run q fuel (status (destination q ids) s) =
      status (destination q ids) (SomeLang.run p fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    cases s with
    | stopped => rfl
    | running s =>
      rw [status, run_succ, run_succ, h.step]
      exact ih _

theorem init (h : Renaming p q ids) (args : List Value) :
    SomeLang.init q q.entry args =
      status (destination q ids) (SomeLang.init p p.entry args) := by
  unfold SomeLang.init
  rw [h.entry, h.lookup, h.layouts]
  cases p.bodies[p.entry]? with
  | none => rfl
  | some b =>
    dsimp only [Option.map_some]
    split <;> try rfl
    rw [enter]
    cases Machine.enter p.entry b args p.layouts false <;> rfl

/-- Execution commutes with the body translation at every fuel bound. -/
theorem execute (h : Renaming p q ids) (args : List Value) (fuel : Nat) :
    SomeLang.execute q args fuel =
      status (destination q ids) (SomeLang.execute p args fuel) := by
  unfold SomeLang.execute
  rw [h.init, h.run]

end Renaming

variable {p q : Program} {ids : List Nat} {args : List Value}
    {post post' : Outcome → Prop} {v : Value} {updates : List Slot} {reason : AbortReason}

/-- Transport a safety contract. Translate the body number of a failure point. -/
theorem Safe.transport (spec : Safe p args post) (h : Renaming p q ids)
    (preserve : ∀ o, post o → post' (outcome (destination q ids) o)) :
    Safe q args post' := by
  unfold Safe Start at spec ⊢
  rw [h.init]
  cases initial : init p p.entry args <;> rw [initial] at spec
  case stopped => exact False.elim spec
  case running s =>
    intro fuel o stop
    have outcomeAt : status (destination q ids) (SomeLang.run p fuel (.running s)) =
        .stopped o := (h.run fuel (.running s)).symm.trans stop
    cases stopped : SomeLang.run p fuel (.running s) with
    | running => rw [stopped] at outcomeAt; contradiction
    | stopped actual =>
      rw [stopped] at outcomeAt
      cases outcomeAt
      exact preserve actual (spec fuel actual stopped)

/-- Transport a total correctness contract, preserving the terminating fuel. -/
theorem Total.transport (spec : Total p args post) (h : Renaming p q ids)
    (preserve : ∀ o, post o → post' (outcome (destination q ids) o)) :
    Total q args post' := by
  unfold Total Start at spec ⊢
  rw [h.init]
  cases initial : init p p.entry args <;> rw [initial] at spec
  case stopped => exact False.elim spec
  case running s =>
    obtain ⟨fuel, o, stopped, valid⟩ := spec
    refine ⟨fuel, _, ?_, preserve o valid⟩
    exact (h.run fuel (.running s)).trans (congrArg (status (destination q ids)) stopped)

/-- Restrict a safety proof to the corresponding entry in a smaller program. -/
theorem Safe.reflect (spec : Safe q args post') (h : Renaming p q ids)
    (preserve : ∀ o, post' (outcome (destination q ids) o) → post o) :
    Safe p args post := by
  unfold Safe Start at spec ⊢
  rw [h.init] at spec
  cases initial : init p p.entry args <;> rw [initial] at spec
  case stopped => exact False.elim spec
  case running s =>
    intro fuel o stop
    apply preserve
    apply spec fuel
    exact (h.run fuel (.running s)).trans (congrArg (status (destination q ids)) stop)

/-- A stop in the larger program implies a stop at the same instruction
allowance in the smaller one. A running state always maps to a running state. -/
theorem Total.reflect (spec : Total q args post') (h : Renaming p q ids)
    (preserve : ∀ o, post' (outcome (destination q ids) o) → post o) :
    Total p args post := by
  unfold Total Start at spec ⊢
  rw [h.init] at spec
  cases initial : init p p.entry args <;> rw [initial] at spec
  case stopped => exact False.elim spec
  case running s =>
    obtain ⟨fuel, actual, stop, ok⟩ := spec
    have mapped := (h.run fuel (.running s)).symm.trans stop
    cases result : SomeLang.run p fuel (.running s) with
    | running => rw [result] at mapped; contradiction
    | stopped o =>
      rw [result] at mapped
      cases mapped
      exact ⟨fuel, o, result, preserve o ok⟩

/-- Reuse an existing return theorem in a larger capture, including exclusive updates. -/
theorem Returns.transport (spec : Returns p args v updates) (h : Renaming p q ids) :
    Returns q args v updates := by
  refine Total.transport spec h ?_
  rintro _ rfl
  rfl

theorem Aborts.transport (spec : Aborts p args reason) (h : Renaming p q ids) :
    Aborts q args reason := by
  refine Total.transport spec h ?_
  intro o valid
  cases o with
  | returned => exact valid
  | failed _ fault => cases fault <;> exact valid

/-- Recover a return contract, including every exclusive update. -/
theorem Returns.reflect (spec : Returns q args v updates) (h : Renaming p q ids) :
    Returns p args v updates := by
  refine Total.reflect spec h ?_
  rintro (_ | _) valid
  · exact valid
  · cases valid

theorem Aborts.reflect (spec : Aborts q args reason) (h : Renaming p q ids) :
    Aborts p args reason := by
  refine Total.reflect spec h ?_
  intro o valid
  cases o with
  | returned => exact valid
  | failed _ fault => cases fault <;> exact valid

/-- Remove unrelated wrapper bodies before using `.reuse` in a new caller. -/
theorem Returns.restrict (spec : Returns p args v updates)
    (checked : Renaming (subprogram p) p (callOrder p) := by constructor <;> rfl) :
    Returns (subprogram p) args v updates :=
  spec.reflect checked

theorem Aborts.restrict (spec : Aborts p args reason)
    (checked : Renaming (subprogram p) p (callOrder p) := by constructor <;> rfl) :
    Aborts (subprogram p) args reason :=
  spec.reflect checked

/-- Keep the witness and its property when moving an existential return
contract to a corresponding program. -/
theorem Returns.map_witness {α : Type} {property : α → Prop}
    {result : α → Value} {writes : α → List Slot}
    (spec : ∃ y, property y ∧ Returns p args (result y) (writes y))
    (map : ∀ y, Returns p args (result y) (writes y) → Returns q args (result y) (writes y)) :
    ∃ y, property y ∧ Returns q args (result y) (writes y) := by
  obtain ⟨y, ok, returned⟩ := spec
  exact ⟨y, ok, map y returned⟩

/-- Infer the body numbering and verify it before reusing a return theorem. -/
theorem Returns.reuse (spec : Returns p args v updates)
    (checked : Renaming p q (callOrder q) := by constructor <;> rfl) :
    Returns q args v updates :=
  spec.transport checked

/-- Reuse an abort theorem after checking the same body correspondence. -/
theorem Aborts.reuse (spec : Aborts p args reason)
    (checked : Renaming p q (callOrder q) := by constructor <;> rfl) :
    Aborts q args reason :=
  spec.transport checked

end SomeLang.Proof
