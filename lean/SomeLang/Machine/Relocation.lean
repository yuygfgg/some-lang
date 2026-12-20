import SomeLang.Machine.Address

/-!
Addresses use paths through the current ownership tree. Moving a handle
leaves its separately allocated payload in place. Update the path in all
live descriptors when ownership of that allocation changes.
-/

namespace SomeLang.Machine

mutual
  private def payloads (addr : Address) : Value → List Address
    | .array .. | .boxed .. => [addr]
    | .aggregate _ _ fields => fieldPayloads addr 0 fields
    | _ => []

  private def fieldPayloads (addr : Address) (i : Nat) : Fields → List Address
    | .nil => []
    | .vacant rest => fieldPayloads addr (i + 1) rest
    | .present v rest =>
      payloads { addr with path := addr.path ++ [i] } v ++ fieldPayloads addr (i + 1) rest
end

def ownsPayload (v : Value) : Bool := !(payloads ⟨0, []⟩ v).isEmpty

structure Relocation where
  source : Address
  destination : Address
  handles : List Address

namespace Relocation

private def below (root addr : Address) : Bool :=
  root.base == addr.base && root.path.isPrefixOf addr.path

/-- A slice uses the backing allocation. A loan of the handle itself
continues to pin its original location. -/
def followsRegion (move : Relocation) (region : Region) : Bool :=
  let target := region.address
  move.handles.any fun root =>
    below root target && (region.isSlice || root.path.length < target.path.length)

def follows (move : Relocation) (loan : Loan) : Bool := move.followsRegion loan.region

def address (move : Relocation) (addr : Address) : Address :=
  if below move.source addr then
    ⟨move.destination.base, move.destination.path ++ addr.path.drop move.source.path.length⟩
  else addr

/-- An ancestor may designate inline storage that delegated a reborrow
into the heap. Only descriptors of the payload change their owner path. -/
def region (move : Relocation) (r : Region) : Region :=
  if move.followsRegion r then
    match r with
    | .cell addr => .cell (move.address addr)
    | .array addr => .array (move.address addr)
    | .slice addr start length => .slice (move.address addr) start length
  else r

def loan (move : Relocation) (old : Loan) : Loan :=
  ⟨move.region old.region, old.mode, old.parents.map fun (r, m) => (move.region r, m)⟩

end Relocation

abbrev Relocations := List Relocation

/-- A descriptor is independent of other holders in the same tuple. -/
def mapDescriptor (f : Loan → Option Loan) : Value → Option Value
  | .borrowed ty loan => (f loan).map (.borrowed ty)
  | v => some v

def mapFields (f : Loan → Option Loan) : Fields → Fields
  | .nil => .nil
  | .vacant rest => .vacant (mapFields f rest)
  | .present v rest => .cons (mapDescriptor f v) (mapFields f rest)

def mapHolder (f : Loan → Option Loan) : Slot → Slot
  | .live (some (.aggregate id tag fields)) =>
    .present (.aggregate id tag (mapFields f fields))
  | .live (some v) => .live (mapDescriptor f v)
  | s => s

/-- A payload that stays in place cannot pin a moved handle. Its loan
can still suspend an exclusive parent used to perform the move. -/
def relocationHolders (xs : Slots) (moves : Relocations) (via : Option Loan) : Slots :=
  if moves.isEmpty then xs
  else xs.map (mapHolder fun loan =>
    if moves.any (·.follows loan) && !via.any (fun p => suspends p loan .exclusive false)
    then none else some loan)

def pinnedHolders (xs : Slots) (moves : Relocations) : Slots :=
  relocationHolders xs moves none

def transferHolders (layouts : List Layout) (b : Body) (xs : Slots) (src : Place)
    (moves : Relocations) : Slots :=
  if moves.isEmpty || !src.isView then pinnedHolders xs moves else
    match View.resolve layouts b xs src with
    | .ok (.cell _ (.frame _ via)) => relocationHolders xs moves via
    | _ => xs

def relocated (moves : Relocations) (loan : Loan) : Loan :=
  match moves.find? (·.follows loan) with
  | some move => move.loan loan
  | none => loan

def relocateSlot (moves : Relocations) : Slot → Slot :=
  mapHolder (fun loan => some (relocated moves loan))

def relocate (xs : Slots) (moves : Relocations) : Slots :=
  if moves.isEmpty then xs else xs.map (relocateSlot moves)

/-- Only the first handle on each path matters. Its entire payload
subtree stays in place, including any further allocations it owns. -/
def moveValue (source destination : Address) (value : Value) : Option Relocation :=
  let handles := payloads source value
  if handles.isEmpty then none else some ⟨source, destination, handles⟩

/-- Boxing moves the operand itself. Unboxing moves the value at path
`[0]`, so a loan of that payload cell cannot follow the outer handle. -/
def operandPlan (xs : Slots) (arg : Operand) (path : List Nat) (destination : Address) :
    Relocations := Id.run do
  let .local slot := arg | return []
  let source := Address.mk slot path
  let .ok value := readAt xs source | return []
  return (moveValue source destination value).toList

def memberAddress (array : Address) (i : Nat) : Address :=
  { array with path := array.path ++ [i] }

/-- Build one simultaneous map from old indices. Vacancies shift too,
but have no payloads. A destination of `none` leaves a member unchanged. -/
def memberPlan (array : Address) (destination : Nat → Option Address) :
    Nat → Fields → Relocations
  | _, .nil => []
  | i, .vacant rest => memberPlan array destination (i + 1) rest
  | i, .present value rest =>
    let moved := (destination i).bind fun dst => moveValue (memberAddress array i) dst value
    moved.toList ++ memberPlan array destination (i + 1) rest

private def owner? (layouts : List Layout) (b : Body) (xs : Slots) (p : Place) :
    Option Address := do
  let .cell _ (.frame addr _) ← (View.resolve layouts b xs p).toOption | none
  return addr

def relocation (layouts : List Layout) (b : Body) (xs : Slots)
    (src dst : Place) (member : Option Nat := none) : Option Relocation := do
  let source ← owner? layouts b xs src
  let value ← (readAt xs source).toOption
  let target ← owner? layouts b xs dst
  moveValue source { target with path := target.path ++ member.toList } value

def transferPlan (layouts : List Layout) (b : Body) (xs : Slots) (src dst : Place) :
    Relocations :=
  if b.hasRefs layouts && b.hasHandles layouts then (relocation layouts b xs src dst).toList else []

def fieldPlan (layouts : List Layout) (b : Body) (xs : Slots) (args : List Operand) (dst : Place) :
    Relocations :=
  if b.hasRefs layouts && b.hasHandles layouts then
    args.zipIdx.filterMap fun
      | (.local i, member) => relocation layouts b xs i dst (some member)
      | _ => none
  else []

mutual
  private theorem payloads_below {a root : Address} (v : Value)
      (member : root ∈ payloads a v) :
      a.base = root.base ∧ a.path <+: root.path := by
    cases v with
    | array | boxed =>
      simp only [payloads, List.mem_singleton] at member
      cases member
      exact ⟨rfl, List.prefix_refl _⟩
    | aggregate _ _ fields => exact fieldPayloads_below fields 0 member
    | _ => simp [payloads] at member

  private theorem fieldPayloads_below {a root : Address} (fields : Fields) (i : Nat)
      (member : root ∈ fieldPayloads a i fields) :
      a.base = root.base ∧ a.path <+: root.path := by
    cases fields with
    | nil => simp [fieldPayloads] at member
    | vacant rest => exact fieldPayloads_below rest (i + 1) member
    | present v rest =>
      rw [fieldPayloads, List.mem_append] at member
      rcases member with head | tail
      · obtain ⟨base, sub⟩ := payloads_below v head
        exact ⟨base, (List.prefix_append a.path [i]).trans sub⟩
      · exact fieldPayloads_below rest (i + 1) tail
end

/-- A move cannot redirect a descriptor that belongs to a different
element or another local, even when the element contains nested records. -/
theorem moveValue_follows {source destination : Address} {value : Value}
    {move : Relocation} {loan : Loan}
    (plan : moveValue source destination value = some move) (follows : move.follows loan = true) :
    source.base = loan.region.address.base ∧ source.path <+: loan.region.address.path := by
  simp only [moveValue] at plan
  split at plan <;> try contradiction
  cases plan
  simp only [Relocation.follows, Relocation.followsRegion, List.any_eq_true, Bool.and_eq_true,
    Relocation.below, beq_iff_eq, List.isPrefixOf_iff_prefix] at follows
  obtain ⟨_, member, ⟨base, sub⟩, _⟩ := follows
  obtain ⟨owner, path⟩ := payloads_below value member
  exact ⟨owner.trans base, path.trans sub⟩

end SomeLang.Machine
