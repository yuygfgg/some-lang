import SomeLang.Proof.Assertion.Trace
import SomeLang.Proof.Segment
import SomeLang.Machine.Projection.Lemmas

/-! A closed set of entry blocks without the selected assertion needs no
loop invariant. Calls are conservative boundaries because they can reenter
the function. A return from the root frame ends execution. -/

namespace SomeLang.Proof.Assertion
open Machine

private def clearOp (site : Nat) : Op → Bool
  | .proofStart i | .proofAssert i _ => i != site
  | _ => true

private def localTerm : Term → Bool
  | .call .. | .invoke .. => false
  | _ => true

private def closedBlock (site : Nat) (region : List Nat) (b : Block) : Bool :=
  b.ops.all (clearOp site) && localTerm b.term && b.term.successors.all region.contains

def closedRegion (p : Program) (site : Nat) (region : List Nat) : Bool :=
  region.all fun i => (p.bodies[p.entry]?.bind (·.blocks[i]?)).any (closedBlock site region)

-- Start with every block and propagate exclusions backwards. The proof
-- checks closure independently of how the candidate was constructed.
private def prune (blocks : List Block) (site : Nat) : Nat → List Nat → List Nat
  | 0, region => region
  | n + 1, region =>
    let rest := region.filter fun i => blocks[i]?.any (closedBlock site region)
    if rest.length == region.length then rest else prune blocks site n rest

def exitBlocks (p : Program) (site : Nat) : List Nat :=
  let blocks := (p.bodies[p.entry]?.map Body.blocks).getD []
  prune blocks site blocks.length (List.range blocks.length)

private theorem jump_mem {p : Program} {f : Frame} {body : Body} {term : Term}
    {a : Action} (localOnly : localTerm term = true)
    (ok : terminator p.bodies p.layouts f body term = .ok a) :
    match a with
    | .next next => next.body = f.body ∧ next.block ∈ term.successors
    | .ret .. => True
    | .call .. => False := by
  cases term <;> simp only [terminator, bind_ok, pure_ok, Except.ok.injEq] at ok
  case goto => cases ok; simp [Frame.jump, Term.successors]
  case branch =>
    obtain ⟨_, _, ok⟩ := ok
    split at ok <;> try contradiction
    cases ok
    simp only [Frame.jump, Term.successors]
    split <;> simp
  case switchTag =>
    obtain ⟨_, _, ok⟩ := ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i found
    cases ok
    obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp found
    simp [Frame.jump, Term.successors, eq]
  case call => contradiction
  case invoke => contradiction
  case bitCast =>
    obtain ⟨⟨_, _⟩, _, _, _, _, _, rfl⟩ := ok
    simp [Frame.jump, Term.successors]
  case len =>
    obtain ⟨⟨_, _⟩, _, _, _, ⟨_, _, _, _⟩, _, _, _, _, _, _, _, rfl⟩ := ok
    simp [Frame.jump, Term.successors]
  case intrinsic =>
    obtain ⟨_, _, rfl⟩ := ok
    simp [Frame.jump, Term.successors]
  case ret => obtain ⟨_, _, _, _, rfl⟩ := ok; trivial
  case abort => contradiction
  case unreachable => contradiction

private def inside (p : Program) (region : List Nat) (s : State) : Prop :=
  s.stack = [] ∧ s.frame.body = p.entry ∧ s.frame.block ∈ region

variable {p : Program} {site : Nat} {region : List Nat} {s : State}

private theorem region_step (closed : closedRegion p site region = true)
    (here : inside p region s) :
    event p site s ≠ .start ∧ ∀ t, step p s = .running t → inside p region t := by
  obtain ⟨stack, entry, member⟩ := here
  have valid := List.all_eq_true.mp closed _ member
  rw [← entry] at valid
  cases hb : p.bodies[s.frame.body]? with
  | none => simp [hb] at valid
  | some body =>
    cases hi : body.blocks[s.frame.block]? with
    | none => simp [hb, hi] at valid
    | some block =>
      simp only [hb, hi, Option.bind_some, Option.any_some, closedBlock,
        Bool.and_eq_true] at valid
      obtain ⟨⟨clear, localOnly⟩, edges⟩ := valid
      constructor
      · simp only [event, hb, hi, Option.bind_some]
        cases found : block.ops[s.frame.operation]? with
        | none => simp
        | some op =>
          have safe := List.all_eq_true.mp clear op (List.mem_of_getElem? found)
          cases op <;> simp [clearOp] at safe ⊢ <;> simp [safe]
      · intro t moved
        simp only [step, stack, transition, bodyAt, hb, bind, Except.bind, hi] at moved
        cases op : block.ops[s.frame.operation]? <;> simp only [op] at moved
        · split at moved <;> try contradiction
          cases h : terminator p.bodies p.layouts s.frame body block.term with
          | error e => simp [h, dispatch] at moved
          | ok a =>
            have next := jump_mem localOnly h
            cases a <;> simp [h, dispatch, finish] at moved
            case call => exact False.elim next
            subst t
            exact ⟨rfl, next.1.trans entry, List.contains_iff_mem.mp (List.all_eq_true.mp edges _ next.2)⟩
        · rename_i value
          cases h : operation body.forExecution s.frame.locals value p.layouts <;>
            simp [h, dispatch, pure, Except.pure] at moved
          subst t
          exact ⟨rfl, entry, member⟩

theorem visits_of_closed (closed : closedRegion p site region = true)
    (start : atCut p region s = true) : Visits p site s := by
  have initial : inside p region s := by
    simp [atCut] at start
    exact ⟨start.1.1.1, start.1.1.2, start.2⟩
  intro t path
  have kept : inside p region t := by
    induction path with
    | refl => exact initial
    | next _ step ih => exact (region_step closed ih).2 _ step
  exact fun event => False.elim ((region_step closed kept).1 event)

end SomeLang.Proof.Assertion
