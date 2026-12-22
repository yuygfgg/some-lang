import SomeLang.Proof.Assertion.Dependencies
import SomeLang.Runtime.Assertion.Branch
import SomeLang.Runtime.Assertion.Frame
import SomeLang.Runtime.Assertion.ExternalFrame
import SomeLang.Runtime.Assertion.Respond
import SomeLang.Runtime.Assertion.ScalarFrame
import SomeLang.Runtime.Assertion.Suffix

/-!
Use the live sets only to choose where to try a frame rule. Each rule
validates the actual machine state. A failed proof leaves the original
program and all of its effects available to the ordinary search.
-/

namespace SomeLang.Proof.Slice
open SomeLang.Runtime SomeLang.Runtime.Assertion

private abbrev Plan := List (Bool → List BlockInfo)

-- A wrapper may only forward its result. In that case consult the
-- suspended callers until one observes or discards the value.
private def unusedResult (plan : Plan) : List Frame → Bool
  | [] => false
  | f :: rest =>
    match f.resume, rest.head? with
    | .caller dst next, some caller =>
      let unused := fun keep => plan[caller.body]?.any fun analyse =>
        (analyse keep)[next]?.any fun info => !info.live.contains dst
      unused true || (unused false && unusedResult plan rest)
    | _, _ => false

private def unusedScalar (plan : Plan) (s : State) : Bool :=
  let pt := s.point
  plan[pt.body]?.any fun analyse =>
    (analyse (!unusedResult plan s.stack))[pt.block]?.any fun info =>
      info.unused.contains pt.operation

private theorem scalar (plan : Plan) :
    FrameSummary (fun _ _ _ s => ScalarFrame.ready s && unusedScalar plan s)
      ScalarFrame.returned where
  valid ok := ScalarFrame.visits (Bool.and_eq_true_iff.mp ok).1

private theorem other :
    FrameSummary (fun body site _ s => ScalarFrame.other body site s)
      ScalarFrame.returned where
  valid ok := ScalarFrame.other_visits ok

private theorem external (plan : Plan) :
    FrameSummary (fun _ _ _ s => ExternalFrame.ready s && unusedResult plan s.stack)
      ExternalFrame.returned where
  valid ok := ExternalFrame.visits (Bool.and_eq_true_iff.mp ok).1

private theorem respond :
    FrameSummary (fun _ _ _ s => Respond.ready s) Respond.returned where
  valid ok := Respond.visits ok

private theorem branch :
    FrameSummary (fun body _ id s => body == id && Branch.ready s) Branch.returned where
  valid ok := Branch.visits (Bool.and_eq_true_iff.mp ok).2

private def selected (p : Program) (body site id : Nat) : Option Suffix.Site :=
  if body == id then Suffix.location? p body site else none

noncomputable def frames (p : Program) (body site : Nat) : List Rule :=
  let plan := p.bodies.zipIdx.map fun (b, id) => dependencies b (selected p body site id)
  [Rule.ofFrame (external plan) none, Rule.ofFrame respond none,
    Rule.ofFrame (scalar plan) none, Rule.ofFrame other none, Rule.ofBranch branch (Suffix.rule p)]

-- An opaque or unsupported graph can block reduction of an otherwise
-- concrete path. Test the static condition before adding the rule.
def hasTail (p : Program) (body site : Nat) : Bool :=
  (Suffix.location? p body site).any fun a =>
    p.bodies[body]?.any fun b => b.blocks[a.block]?.any fun block =>
      let work := match block.term with
        | .abort | .ret | .unreachable =>
          (block.ops.drop a.offset).any fun
            | .proofStart _ | .unary .. | .binary .. | .convert .. => true
            | _ => false
        | _ => true
      work && decide (a.program p)

private def arithmetic (b : Body) (marked : Option Suffix.Site) : Bool :=
  b.blocks.any (fun block => block.ops.any fun
    | .binary .. | .unary .. | .convert .. => true
    | _ => false) && (dependencies b marked true).any (fun i => !i.unused.isEmpty)

-- Do not traverse the entire program to decide whether to try a slice.
-- Check the entry, the selected body and their direct callees.
def hasFrames (p : Program) (body site : Nat) (external : Bool) : Bool :=
  let useful := fun (id : Nat) => p.bodies[id]?.any fun b =>
    let marked := selected p body site id
    arithmetic b marked || b.blocks.any fun block =>
      match block.term with
      | .call (.direct callee) .. =>
        let starts := block.ops.any fun
          | .proofStart i => marked.any (·.site == i)
          | _ => false
        !starts && (external || p.bodies[callee]?.any (arithmetic · (selected p body site callee)))
      | .branch _ x y => marked.any fun a => a.block < x || a.block < y
      | .external _ => true
      | _ => false
  useful body || (p.entry != body && useful p.entry)

end SomeLang.Proof.Slice
