import SomeLang.Machine.State

/-!
Each live holder retains its loan and the chain that delegated it. A shared
copy keeps the same chain. Only a reborrow adds a child to that chain.
-/

namespace SomeLang.Machine

/-- Mutating either an ancestor or a descendant affects a borrowed cell. -/
def overlaps (borrowed target : Address) : Bool :=
  borrowed.base == target.base &&
    (target.path.isPrefixOf borrowed.path || borrowed.path.isPrefixOf target.path)

/-- A slice protects the array's lifetime even when the range is empty.
Below the array, only descendants of the selected elements are protected. -/
def sliceOverlaps (array : Address) (start length : Nat) (target : Address) : Bool :=
  array.base == target.base &&
    (target.path.isPrefixOf array.path ||
     (array.path.isPrefixOf target.path &&
      target.path[array.path.length]?.any (fun i => start ≤ i && i < start + length)))

/-- Two slices of one array intersect in element coordinates. For distinct
arrays, check whether the inner array lies in the selected outer range. -/
def regionsOverlap : Region → Region → Bool
  | .slice a i n, .slice b j m =>
    n != 0 && m != 0 &&
      (if a == b then i < j + m && j < i + n
       else if a.path.length < b.path.length then sliceOverlaps a i n b
       else sliceOverlaps b j m a)
  | .slice a i n, .cell b | .slice a i n, .array b
  | .cell b, .slice a i n | .array b, .slice a i n => n != 0 && sliceOverlaps a i n b
  | .cell a, .cell b | .cell a, .array b | .array a, .cell b | .array a, .array b =>
    overlaps a b

/-- Empty views pin only their owner's address. -/
def pinsOwner : Region → Region → Bool
  | .slice a _ n, .cell b | .slice a _ n, .array b =>
    a.base == b.base && b.path.isPrefixOf a.path && n == 0
  | _, _ => false

/-- Find the immediate child on a surviving descendant's path. -/
def childMode (parent : Loan) : List (Region × RefMode) → Option RefMode
  | [] => none
  | (_, mode) :: tail =>
    if tail == parent.chain then some mode else childMode parent tail

/-- A consumed exclusive parent still restricts direct access to the
remaining delegated range. Access through the same authority is permitted. -/
def outsideExclusive (authority : List (Region × RefMode)) : List (Region × RefMode) → Bool
  | [] => false
  | (region, mode) :: parents =>
    !((region, mode) :: parents).isSuffixOf authority &&
      (mode == .exclusive || outsideExclusive authority parents)

def suspends (parent : Loan) (held : Loan) (mode : RefMode) (overlap : Bool) : Bool :=
  parent.mode == .exclusive &&
    (childMode parent held.chain).any fun child =>
      (mode == .exclusive || child == .exclusive) &&
        match parent.region with
        | .cell _ => true
        | .array _ | .slice .. => overlap

/-- Borrowing can delegate disjoint siblings even when a direct access
through a non-sequence parent would use suspended authority. -/
def loanConflict (held : Loan) (target : Region) (mode : RefMode)
    (via : Option Loan) (borrowing : Bool) : Option Fault :=
  let authority := (via.map Loan.chain).getD []
  let overlap := regionsOverlap held.region target ||
    (!borrowing && mode == .exclusive && pinsOwner held.region target)
  if held.chain.isSuffixOf authority then none
  else if !borrowing && via.any (fun parent => suspends parent held mode overlap) then
    some .suspendedAuthority
  else if !overlap then none
  else if outsideExclusive authority held.chain then some .exclusiveConflict
  else if mode == .exclusive then some .sharedConflict
  else none

/-- Each occupied tuple member holds an independent loan. Validated MIR
does not nest a tuple of references inside another aggregate. -/
def fieldLoans : Fields → List Loan
  | .nil => []
  | .present (.borrowed _ loan) rest => loan :: fieldLoans rest
  | .present _ rest | .vacant rest => fieldLoans rest

def heldLoans : Slot → List Loan
  | .live (some (.borrowed _ loan)) => [loan]
  | .live (some (.aggregate _ _ fields)) => fieldLoans fields
  | _ => []

def slotConflict (target : Region) (mode : RefMode) (via : Option Loan) (borrowing : Bool)
    (slot : Slot) : Option Fault :=
  (heldLoans slot).findSome? fun loan => loanConflict loan target mode via borrowing

def referenceSlots (b : Body) (layouts : List Layout := []) : List Nat :=
  b.locals.zipIdx.filterMap fun (decl, i) =>
    if decl.ty.mayHoldLoan layouts then some i else none

/-- Use declarations to skip non-reference slots, including symbolic values.
A simultaneous cleanup excludes its own holders before checking survivors. -/
def conflict (b : Body) (xs : List Slot) (target : Region) (mode : RefMode)
    (via : Option Loan := none) (excluding : List Nat := []) (borrowing := false)
    (layouts : List Layout := []) : Option Fault :=
  if mode == .exclusive && via.any (·.mode == .shared) then some .sharedConflict
  else (referenceSlots b layouts).findSome? fun i =>
    if !excluding.contains i then
      xs[i]?.bind (slotConflict target mode via borrowing)
    else none

def blockedBy (b : Body) (xs : List Slot) (target : Region) (mode : RefMode)
    (via : Option Loan := none) (excluding : List Nat := []) (borrowing := false)
    (layouts : List Layout := []) : Bool :=
  (conflict b xs target mode via excluding borrowing layouts).isSome

/-- Direct owner writes provide a simple specification for cleanup laws. -/
def protects (s : Slot) (target : Address) : Bool :=
  (slotConflict (.cell target) .exclusive none false s).isSome

def blocked (xs : List Slot) (target : Address) (excluding : List Nat := []) : Bool :=
  xs.zipIdx.any fun (slot, i) => protects slot target && !excluding.contains i

end SomeLang.Machine
