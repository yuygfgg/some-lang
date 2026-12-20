import SomeLang.Proof.Segment

/-!
A plan describes a family of machine states at cutpoints. The source-level
parameters can omit irrelevant machine data, such as old temporary values.
-/

namespace SomeLang.Proof

/-- A cut state must be reconstructed from logical parameters and residual
machine data. The equality with the actual state is a proof obligation. -/
structure Plan (α : Type) where
  blocks : List Nat
  rebuild : Program → α → State → State
  invariant : α → Prop
  rank : α → Nat := fun _ => 0
  valid : Program → α → Bool := fun _ _ => true

namespace Plan

private def declarations (p : Program) : List Local :=
  (p.bodies[p.entry]?.map (·.locals)).getD []

/-- Parameters and bindings are the only slots with source-level names. -/
private def sourceSlot (localDecl : Local) : Bool :=
  localDecl.role.isParameter || localDecl.role == .binding

/-- Keep a symbolic temporary as one indexed read from the previous frame. -/
def previous (old : List Slot) (index : Nat) : Option Value :=
  match old[index]? with
  | some (.live v) => v
  | _ => none

/-- Preserve the return slot and temporary values except references.
The state equality checks that temporary borrows ended before the header.
Parameters and source bindings take values in declaration order. -/
private def slots (layouts : List Layout) (old : List Slot) :
    List Local → List Value → Nat → List Slot
  | [], _, _ => []
  | decl :: rest, values, i =>
    match decl.role with
    | .temporary | .returnValue =>
      let v := if decl.ty.mayHoldLoan layouts then none else previous old i
      .live v :: slots layouts old rest values (i + 1)
    | .binding | .parameter | .vacantParameter _ =>
      .live values.head? :: slots layouts old rest values.tail (i + 1)

/-- Supply a prefix of the parameters and bindings in declaration order.
Omitted source slots must be vacant. Use `.unique v` for an exclusive
parameter whose current value is `v`. -/
def loop {α : Type} (header : Nat) (values : α → List Value)
    (invariant : α → Prop) (rank : α → Nat := fun _ => 0) : Plan α where
  blocks := [header]
  valid := fun p x =>
    ((values x).map Value.ty).isPrefixOf (((declarations p).filter sourceSlot).map Local.ty)
  rebuild := fun p x old =>
    let decls := declarations p
    let (active, roots) := Machine.stageArgs p.layouts decls.length (values x)
    let locals := slots p.layouts old.frame.locals decls active 0 ++ roots.map Slot.present
    { frame := ⟨p.entry, header, 0, locals⟩ }
  invariant
  rank

/-- Each entry must name a distinct, correctly typed source slot.
Compiler temporaries and the return slot cannot be assigned here. -/
def validBindings (p : Program) (bindings : List (Nat × Value)) : Bool :=
  let decls := declarations p
  let ids := bindings.map Prod.fst
  ids.eraseDups.length == ids.length && bindings.all fun (i, v) =>
    decls[i]?.any fun d => sourceSlot d && d.ty == v.ty

/-- Use MIR slot numbers in any order. Omitted source slots must be vacant.
Stage exclusive arguments in declaration order to preserve their addresses. -/
def named {α : Type} (header : Nat) (bindings : α → List (Nat × Value))
    (invariant : α → Prop) (rank : α → Nat := fun _ => 0) : Plan α where
  blocks := [header]
  valid := fun p x => validBindings p (bindings x)
  rebuild := fun p x old =>
    let decls := declarations p
    let entries := bindings x
    let ordered := decls.zipIdx.filterMap fun (d, i) =>
      if sourceSlot d then (entries.lookup i).map (i, ·) else none
    let (active, roots) := Machine.stageArgs p.layouts decls.length (ordered.map Prod.snd)
    let initial := slots p.layouts old.frame.locals decls [] 0
    let locals := (ordered.zip active).foldl
      (fun xs row => xs.set row.1.1 (.present row.2)) initial
    { frame := ⟨p.entry, header, 0, locals ++ roots.map Slot.present⟩ }
  invariant
  rank

/-- Recover the cursor and exclusive upper bound from a range guard. -/
def rangeSlots (p : Program) (header : Nat) : Option (Nat × Nat × IntTy) := do
  let body ← p.bodies[p.entry]?
  let block ← body.blocks[header]?
  let .binary .lt (.local i) (.local stop) result ← block.ops.getLast? | none
  let .branch (.local condition) _ _ := block.term | none
  guard (i != stop && result == (condition : Place))
  let some ⟨.int ty, .temporary⟩ := body.locals[i]? | none
  guard (body.locals[stop]? == some ⟨.int ty, .temporary⟩)
  return (i, stop, ty)

/-- Retain a range cursor and bound across a nested loop. The base plan
determines the active cut and its rank. The header identifies the range. -/
def withRange {α : Type} (base : Plan α) (p : Program) (header : Nat)
    (limits : α → Int × Int)
    (guarded : (rangeSlots p header).isSome := by rfl) : Plan α :=
  let (cursor, stop, ty) := (rangeSlots p header).get guarded
  { base with rebuild := fun program x old =>
      let s := base.rebuild program x old
      let (i, limit) := limits x
      let locals := s.frame.locals.set cursor (.present (.int ty i))
      { s with frame.locals := locals.set stop (.present (.int ty limit)) } }

/-- Include the hidden cursor and bound in an integer range invariant.
The default rank is the number of remaining iterations. -/
def range {α : Type} (p : Program) (header : Nat) (values : α → List Value)
    (limits : α → Int × Int) (invariant : α → Prop)
    (rank : α → Nat := fun x => ((limits x).2 - (limits x).1).toNat)
    (guarded : (rangeSlots p header).isSome := by rfl) : Plan α :=
  (loop header values invariant rank).withRange p header limits guarded

/-- Combine two sets of cutpoints. Each cut keeps its own logical
parameters. Both ranks measure progress in the same order. -/
def join {α β : Type} (left : Plan α) (right : Plan β) : Plan (α ⊕ β) where
  blocks := left.blocks ++ right.blocks
  rebuild := fun p => Sum.elim (left.rebuild p) (right.rebuild p)
  invariant := Sum.elim left.invariant right.invariant
  rank := Sum.elim left.rank right.rank
  valid := fun p => Sum.elim (left.valid p) (right.valid p)

variable {α : Type} (plan : Plan α) (p : Program) (args : List Value) (post : Outcome → Prop)

def check (x : α) : Prop := plan.valid p x = true

def holds (x : α) (s : State) : Prop :=
  s = plan.rebuild p x s ∧ plan.check p x ∧ plan.invariant x

/-- A preflight graph check plus the obligation for the entry segment. -/
def entry : Prop :=
  (p.bodies[p.entry]?.any fun body => covers body plan.blocks) = true ∧
    Start p args (segment p plan.blocks post (fun t => ∃ x, plan.holds p x t)
      (blockBound p p.bodies.length p.entry))

/-- The loop body preserves the invariant or exits through the contract. -/
def preserve : Prop :=
  ∀ x old, plan.invariant x →
    segment p plan.blocks post (fun t => ∃ y, plan.holds p y t)
      (blockBound p p.bodies.length p.entry) (plan.rebuild p x old)

/-- From this cut, return or reach a cut with a strictly smaller rank. -/
def transition (x : α) : Prop :=
  ∀ old, plan.invariant x →
    segment p plan.blocks post (fun t => ∃ y, plan.holds p y t ∧ plan.rank y < plan.rank x)
      (blockBound p p.bodies.length p.entry) (plan.rebuild p x old)

/-- Every transition to another cut also decreases the rank. -/
def decrease : Prop := ∀ x, plan.transition p post x

variable {p args post}

theorem safe (start : plan.entry p args post) (back : plan.preserve p post) :
    Safe p args post := by
  refine start.2.map fun s h => safe_of_cuts (plan.holds p) (segment_sound h) ?_
  rintro x t ⟨eq, _, valid⟩
  exact eq.symm ▸ segment_sound (back x t valid)

theorem total (start : plan.entry p args post) (back : plan.decrease p post) :
    Total p args post := by
  refine start.2.map fun s h => total_of_cuts (plan.holds p) plan.rank (segment_sound h) ?_
  rintro x t ⟨eq, _, valid⟩
  exact eq.symm ▸ segment_sound (back x t valid)

/-- Combine the checked entry with one proof for each cutpoint. -/
theorem phases (start : plan.entry p args post) (steps : ∀ x, plan.transition p post x) :
    Total p args post :=
  plan.total start steps

end Plan
end SomeLang.Proof
