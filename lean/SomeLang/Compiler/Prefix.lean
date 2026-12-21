import SomeLang.Runtime.IR

/-!
Build the assertion view of an executable. A call in the root activation
can end the proof prefix if neither the call nor its continuation can
reach an assertion or an uncertified reply. Keep all body and block numbers.
Never use this view for execution or independent function contracts.

Like MIR capture, this control-flow projection is part of the compiler's
trust boundary. The runtime scan still rejects a stop during a visit.
-/

namespace SomeLang.Compiler.Prefix

private def callees : Runtime.Term → List Nat
  | .call (.direct id) .. => [id]
  | .call (.callable _ ids) .. => ids
  | .external decl => decl.callbacks.flatMap Prod.snd
  | _ => []

-- With no resumable frames there is only one stack. A call to the entry
-- would let an inner return bypass the caller's remaining assertions.
private def ordinary (entry : Nat) (term : Runtime.Term) : Bool :=
  match term with
  | .call (.generatorConstructor _) .. | .call (.generatorResume _) ..
  | .call (.spawn _) .. | .call (.spawnIn _) .. | .call .join ..
  | .suspend .. | .completeGenerator => false
  | _ => !(callees term).contains entry

private def marked (b : Runtime.Block) : Bool :=
  b.ops.any fun
    | .proofStart .. | .proofAssert .. => true
    | _ => false

-- Remove nodes whose successors escape the candidate. Return only a fixed
-- point, so an incomplete traversal can only prevent a cut.
private def closed (n : Nat) (keep : Nat → List Nat → Bool) : List Nat := Id.run do
  let mut nodes := List.range n
  for _ in [:n] do
    let next := nodes.filter fun i => keep i nodes
    if next.length == nodes.length then return nodes
    nodes := next
  return []

private def quiet (bodies : List Nat) (term : Runtime.Term) : Bool :=
  (callees term).all bodies.contains

private def successors : Runtime.Term → List Nat
  | .goto i => [i]
  | .branch _ a b => [a, b]
  | .switchTag _ cases => cases.map Prod.snd
  | .call _ _ _ next => [next]
  | _ => []

/-- Calculate cutpoints after the operations of a block. A later jump back
to those operations makes the block live, including a loop back edge. -/
def boundaries (p : Runtime.Program) (selected : List String) : List Nat := Id.run do
  let some root := p.bodies[p.entry]? | return []
  unless p.bodies.all (fun b => b.blocks.all fun block => ordinary p.entry block.term) do
    return []
  let bodies := closed p.bodies.length fun id allowed =>
    p.bodies[id]?.any fun b => b.blocks.all fun block =>
      !marked block && quiet allowed block.term &&
        match block.term with
        | .external decl => !selected.contains decl.symbol
        | _ => true
  unless p.destructors.all (fun hook => bodies.contains hook.2) do return []
  let clear := fun (block : Runtime.Block) (blocks : List Nat) =>
    quiet bodies block.term && (successors block.term).all blocks.contains
  let blocks := closed root.blocks.length fun i allowed =>
    root.blocks[i]?.any fun b => !marked b && clear b allowed
  return root.blocks.zipIdx.filterMap fun (b, i) =>
    match b.term with
    | .call (.direct _) .. | .call (.callable ..) .. => if clear b blocks then some i else none
    | _ => none

def project (p : Runtime.Program) (cuts : List Nat) : Runtime.Program :=
  if cuts.isEmpty then p else
  { p with bodies := p.bodies.modify p.entry fun root =>
    { root with blocks := root.blocks.zipIdx.map fun (b, i) =>
      -- A cut ends an execution. It cannot end an unfinished visit.
      if cuts.contains i then { b with term := .abort } else b } }

end SomeLang.Compiler.Prefix
