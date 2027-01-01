import SomeLang.Runtime.State
import Std.Data.HashSet.Lemmas

/-! Access, relocation and cleanup use different projections of the ownership tree. -/

namespace SomeLang.Runtime

inductive Footprint where
  | inlineCells | relocation | access | owned
  deriving BEq

def children (s : State) (kind : Footprint) : Datum → List Nat
  | .aggregate _ fs => fs
  | .array _ descriptor _ elements =>
    match kind with
    | .owned => descriptor :: elements.toList
    | .access => elements.toList
    | _ => []
  | .boxed payload => if kind == .access || kind == .owned then [payload] else []
  | .handle tag key =>
    if kind == .owned then s.extra.ownedCells tag key
    else if kind == .relocation && tag == .generator then
      (s.extra.ownedCells tag key).filter fun i => (s.cells.get? i).any (·.live)
    else []
  | _ => []

/-- Count distinct handle cells per package. A claim or a handle outside
the region keeps the payload and its outgoing loans alive. -/
abbrev PackageOwners := NatIndex (NatIndex Unit)

def collectChildren (s : State) (kind : Footprint) (id : Nat) (owners : PackageOwners) :
    Option Datum → List Nat × PackageOwners
  | some (.handle .shared key) => Id.run do
    unless kind == .owned do return ([], owners)
    let some p := s.extra.packages.get? key | return ([], owners)
    let seen := (owners.get? key).getD ∅
    if seen.contains id then return ([], owners)
    let seen := seen.insert id ()
    let more := if seen.size == p.references then [p.payload] else []
    return (more, owners.insert key seen)
  | some value => (children s kind value, owners)
  | none => ([], owners)

-- Each package enters the walk at most once, on its last handle.
def collect (s : State) (kind : Footprint) :
    Nat → List Nat → List Nat → PackageOwners → Except Fault (List Nat)
  | _, [], acc, _ => .ok acc.reverse
  | 0, _ :: _, _, _ => .error .permissionInvariant
  | n + 1, id :: rest, acc, owners => do
    let some c := s.cells.get? id | throw .invalidIdentity
    let (more, owners) := if c.live then collectChildren s kind id owners c.value else ([], owners)
    collect s kind n (more ++ rest) (id :: acc) owners

def footprint (kind : Footprint) (roots : List Nat) : Eval (List Nat) := do
  let s ← get
  liftFault (collect s kind s.cells.size roots [] ∅)

def tree (roots : List Nat) : Eval (List Nat) := footprint .owned roots

def checkPackageFull (id : Nat) : Eval Unit := do
  for k in ← footprint .access [id] do
    let _ ← read k

def intersects (xs ys : List Nat) : Bool := xs.any ys.contains

-- Keep list membership for kernel reduction. Compiled scans build the
-- index once and still iterate the original list in its original order.
private def withCellIndex {α : Type} (cells : List Nat) (f : (Nat → Bool) → α) : α :=
  f cells.contains

@[inline] private def withCellIndexImpl {α : Type} (cells : List Nat) (f : (Nat → Bool) → α) : α :=
  match cells with
  | [] | [_] => f cells.contains
  | _ =>
    let index := Std.HashSet.ofList cells
    f index.contains

@[csimp] private theorem withCellIndex_eq : @withCellIndex = @withCellIndexImpl := by
  funext α cells f
  unfold withCellIndex withCellIndexImpl
  split <;> first | rfl | exact congrArg f (funext fun _ => Std.HashSet.contains_ofList.symm)

private def withoutCells (cells excluded : List Nat) : List Nat :=
  withCellIndex excluded fun seen => cells.filter (!seen ·)

/-- IDs increase on creation. Visiting grants from newest to oldest
finds the entire ancestor set in one pass, including both sides of a merge. -/
def ancestors (loans : List Grant) (roots : List Nat) : List Nat :=
  loans.foldl (fun auth g => if auth.contains g.id then
    g.parents.foldl (fun acc id => if acc.contains id then acc else id :: acc) auth
    else auth) roots

def checkAccess (id : Nat) (write : Bool) (auth : List Nat := []) : Eval Unit := do
  let loans := (← get).loans
  if loans.isEmpty then return
  let cells ← footprint .inlineCells [id]
  let allowed := ancestors loans auth
  for g in loans do
    unless intersects cells g.target do continue
    if auth.contains g.id then
      if g.mode == .exclusive && loans.any (fun c =>
          c.parents.contains g.id && (write || c.mode == .exclusive) &&
          (!(g.sequence || g.captures) ||
            intersects cells c.target || intersects cells c.addresses)) then
        throw .suspendedAuthority
      if write && g.mode == .shared then throw .sharedConflict
    else if !allowed.contains g.id then
      if g.mode == .exclusive then throw .exclusiveConflict
      if write then throw .sharedConflict

def checkRelocation (roots : List Nat) (auth : List Nat := []) : Eval Unit := do
  let loans := (← get).loans
  if loans.isEmpty then return
  let cells ← footprint .relocation roots
  let allowed := ancestors loans auth
  if loans.any (fun g => !allowed.contains g.id && intersects cells g.addresses) then
    throw .moveBlockedByLoan

def validateReference (r : Reference) : Eval Unit := do
  let s ← get
  unless s.allocations.contains r.allocation && (s.cells.get? r.cell).any (·.live) do
    throw .staleReference
  for id in r.authority do
    unless s.loans.any (fun g => g.id == id && g.holders.contains r.holder) do
      throw .staleReference

def freshHolder : Eval Nat := do
  let holder := (← get).nextHolder
  modify fun s => { s with nextHolder := holder + 1 }
  return holder

def copyReference (r : Reference) : Eval Reference := do
  validateReference r
  if r.mode != .shared then throw .exclusiveConflict
  let holder ← freshHolder
  modify fun s => { s with loans := s.loans.map fun g =>
    if r.authority.contains g.id then { g with holders := holder :: g.holders } else g }
  return { r with holder }

/-- Remove dead descendants before testing their parents. A delegating
grant survives the last direct holder as long as a child still needs it. -/
def endHolder (holder : Nat) : Eval Unit := do
  let mut live : List Grant := []
  for g in (← get).loans do
    let holders := g.holders.erase holder
    if !holders.isEmpty then
      live := { g with holders } :: live
      continue
    let children := live.filter (·.parents.contains g.id)
    if children.isEmpty then continue
    -- The surviving children can use only the delegated addresses. In
    -- particular, a returned element reference no longer pins the handle.
    -- A joined slice must not widen either parent's footprint.
    let delegated := children.flatMap (·.target)
    let narrow := (g.sequence || !delegated.isEmpty) && withCellIndex g.target delegated.all
    let grant := if narrow then
        withCellIndex delegated fun contains =>
          { g with target := g.target.filter contains, addresses := g.addresses.filter contains }
      else g
    live := { grant with holders } :: live
  modify fun s => { s with loans := live.reverse }

def Location.requireWritable (p : Location) : Eval Unit := do
  if p.readOnly then throw .sharedConflict

/-- Inspect the actual selection without changing the grant or the value. -/
def checkSelection (kind : AssumptionKind) (anchors : List Nat) (src : Location) : Eval Unit := do
  match kind with
  | .initialized =>
    unless anchors.isEmpty do throw .typeMismatch
    for i in ← footprint .access [src.cell] do
      if (← cell i).value.isNone then throw (.falseAssumption kind)
  | .disjoint =>
    if anchors.isEmpty then throw .typeMismatch
    let roots := src.sequence.map Sequence.cells |>.getD [src.cell]
    let selected ← footprint .inlineCells roots
    let contains := withCellIndex selected id
    for anchor in anchors do
      let .ref r ← read (← localCell anchor) | throw .typeMismatch
      validateReference r
      let old := r.sequence.map Sequence.cells |>.getD [r.cell]
      if old.any contains then throw (.falseAssumption kind)
  | .target =>
    let [anchor] := anchors | throw .typeMismatch
    let .array allocation _ _ _ ← read (← localCell anchor) | throw .typeMismatch
    let origin ← match src.sequence with
      | some view => pure view.allocation
      | none => do pure (← cell src.cell).allocation
    unless origin == allocation do throw (.falseAssumption kind)

def borrow (src : Location) (mode : RefMode) : Eval Reference := do
  if mode == .exclusive then src.requireWritable
  let roots := src.sequence.map Sequence.cells |>.getD [src.cell]
  let addresses ← footprint .inlineCells roots
  let target ← footprint .access roots
  let c ← cell src.cell
  if src.sequence.isNone then
    for id in addresses do
      let _ ← read id
  let pins := if roots.isEmpty then [src.cell] else addresses
  let loans := (← get).loans
  let parents := ancestors loans src.authority
  for g in loans do
    unless intersects target g.target do continue
    if parents.contains g.id then
      if mode == .exclusive && g.mode == .shared then throw .exclusiveConflict
    else
      if g.mode == .exclusive then throw .exclusiveConflict
      if mode == .exclusive then throw .sharedConflict
  let holder ← freshHolder
  let id := (← get).nextLoan
  let layouts := (← get).program.layouts
  let sequence := src.sequence.isSome || match c.ty with
    | .array _ | .buffer _ => true
    | .aggregate layout => layouts[layout]?.any (fun t => t matches .inlineArray ..)
    | _ => false
  let captures := src.sequence.isNone && match c.ty with
    | .aggregate layout => layouts[layout]?.any (fun l => l matches .callable ..)
    | _ => false
  let grant : Grant := {
    id, mode, target, addresses := pins, parents := src.authority, holders := [holder],
    sequence, captures }
  modify fun s => { s with loans := grant :: s.loans, nextLoan := id + 1 }
  return {
    cell := src.cell
    allocation := (src.sequence.map (·.allocation)).getD c.allocation
    mode, authority := [id], holder, sequence := src.sequence }

def shrink (auth access addresses : List Nat) : Eval Unit := do
  if auth.isEmpty then return
  let allowed := ancestors (← get).loans auth
  let update := fun g : Grant =>
    if allowed.contains g.id then
      { g with
        target := withoutCells g.target access
        addresses := withoutCells g.addresses addresses }
    else g
  modify fun s => { s with loans := s.loans.map update }

def extend (id : Nat) (auth : List Nat) : Eval Unit := do
  if auth.isEmpty then return
  let allowed := ancestors (← get).loans auth
  let access := (← footprint .access [id]).erase id
  let inlineCells := (← footprint .inlineCells [id]).erase id
  let update := fun g : Grant =>
    if allowed.contains g.id then
      { g with
        target := withoutCells access g.target ++ g.target
        addresses := if g.addresses.contains id then
          withoutCells inlineCells g.addresses ++ g.addresses else g.addresses }
    else g
  modify fun s => { s with loans := s.loans.map update }

def holdersIn (s : State) (cells : List Nat) : List Nat :=
  cells.flatMap fun id =>
    match (s.cells.get? id).bind (·.value) with
    | some (.ref r) => [r.holder]
    | some (.handle kind key) => s.extra.holders kind key
    | _ => []

def internalViewHolders (s : State) (cells : List Nat) : List Nat :=
  s.extra.internalViewHolders (cells.filterMap fun id =>
    match (s.cells.get? id).bind (·.value) with
    | some (.handle .rowView key) => some key
    | _ => none)

def checkCleanup (roots : List Nat) (auth : List Nat := []) : Eval Unit := do
  let s ← get
  if s.loans.isEmpty then return
  let cells ← tree roots
  let refs := cells.filterMap fun id =>
    match (s.cells.get? id).bind (·.value) with
    | some (.ref r) => some r.holder
    | _ => none
  let internal := refs ++ internalViewHolders s cells
  let outside := s.loans.filterMap fun g =>
    if g.holders.any (!internal.contains ·) then some g.id else none
  let survivors := ancestors s.loans outside
  let allowed := ancestors s.loans auth
  if s.loans.any (fun g => survivors.contains g.id && !allowed.contains g.id &&
      (intersects cells g.target || intersects cells g.addresses)) then throw .externalSurvivor

end SomeLang.Runtime
