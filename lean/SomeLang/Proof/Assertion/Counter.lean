import SomeLang.Proof.Plan

/-! Suggest an interval for a single integer counter. These syntactic
guesses have no authority. AssertionAt.loop checks the initial state and
every transition against the proposed plan. -/

namespace SomeLang.Proof.Assertion

-- Follow simple assignments backwards through one block. Keep input
-- values symbolic so the bounds can depend on the function parameters.
private def origin (ops : List Op) (operand : Operand) : Operand :=
  ops.foldr (fun op current =>
    match current with
    | .constant _ => current
    | .local i =>
      match op with
      | .constant v dst => if dst == (i : Place) then .constant v else current
      | .copy ⟨j, []⟩ dst | .move ⟨j, []⟩ dst =>
        if dst == (i : Place) then .local j else current
      | .store dst src => if dst == i then src else current
      | _ => current) operand

private def initial (ops : List Op) (args : List Value) (op : Operand) : Option Value :=
  match origin ops op with
  | .local i => args[i]?
  | .constant v => some v

-- Retain source bindings initialized by simple assignments before the
-- header. Other bindings must be vacant at each cut.
private def bindings (b : Body) (ops : List Op) (args : List Value) : List (Nat × Value) :=
  b.locals.zipIdx.filterMap fun (d, i) => do
    guard (d.role == .binding)
    return (i, ← initial ops args (.local i))

@[simp] private def interval (ty : IntTy) (lo hi : Int) (i : Int) : Prop :=
  ty.inRange i ∧ lo ≤ i ∧ i ≤ hi

-- For a non-unit stride the final value can overshoot the bound. In
-- that case try preserving just the starting bound and the machine range.
private def bounds (ty : IntTy) (start limit delta : Int) (up : Bool) :
    List (Int → Prop) :=
  if up then
    [interval ty start (max start (limit + delta)), fun i => ty.inRange i ∧ start ≤ i]
  else
    [interval ty (min start (limit - delta)) start, fun i => ty.inRange i ∧ i ≤ start]

/-- Integer ranges use two hidden temporaries. A while loop instead
copies the current source binding into its guard on each visit. -/
def counterPlans (p : Program) (args : List Value) (header : Nat) : List (Plan Int) := Id.run do
  let some b := p.bodies[p.entry]? | return []
  let some init := b.blocks[b.entry]? | return []
  let some block := b.blocks[header]? | return []
  let some (.binary cmp x y dst) := block.ops.getLast? | return []
  let .branch (.local condition) _ _ := block.term | return []
  unless dst == (condition : Place) do return []
  let left := origin block.ops x
  let right := origin block.ops y
  let locals := bindings b init.ops args
  let value := initial init.ops args
  if left == x && right == y then
    if h : (Plan.rangeSlots p header).isSome then
      let (_, _, ty) := (Plan.rangeSlots p header).get h
      let some (.int _ start) := value left | return []
      let some (.int _ limit) := value right | return []
      return [Plan.range p header (fun _ => args ++ locals.map Prod.snd) (fun i => (i, limit))
        (interval ty start (max start limit)) (guarded := h)]
  let (lower, upper, delta) ← match cmp with
    | .lt => pure (left, right, 0)
    | .le => pure (left, right, 1)
    | .gt => pure (right, left, 0)
    | .ge => pure (right, left, 1)
    | _ => return []
  return locals.flatMap fun (slot, v) => Id.run do
    let .int ty start := v | return []
    let up := lower == .local slot
    unless up || upper == .local slot do return []
    let some (.int _ limit) := value (if up then upper else lower) | return []
    let values := fun i => args ++ locals.map fun (j, old) =>
      if slot == j then Value.int ty i else old
    return (bounds ty start limit delta up).map (Plan.loop header values ·)

end SomeLang.Proof.Assertion
