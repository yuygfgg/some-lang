import SomeLang.Runtime.Assertion.Suffix

/-!
Backward liveness proposes results that a proof can forget. A proposal
never changes the program. The proof must still hold for every value of
each forgotten result, including values observed through aliases.
-/

namespace SomeLang.Proof.Slice
open SomeLang.Runtime SomeLang.Runtime.Assertion

structure BlockInfo where
  live : List Nat := []
  unused : List Nat := []
  deriving Inhabited, Repr

private def reads (live : List Nat) : Operand → List Nat
  | .local i => live.insert i
  | .constant _ => live

private def place (p : Place) (live : List Nat) : List Nat :=
  p.projections.foldl (fun slots proj =>
    match proj with
    | .index i | .indexCursor i => slots.insert i
    | .subslice lo hi => (lo.toList ++ hi.toList).foldl (fun xs i => xs.insert i) slots
    | _ => slots) (live.insert p.base)

-- Only a whole local kills the previous definition. Writes through
-- projections retain the destination, indices and source dependencies.
private def assign (info : BlockInfo) (dst : Place) (uses : List Nat → List Nat)
    (candidate : Option Nat := none) : BlockInfo :=
  if !dst.projections.isEmpty then {info with live := uses (place dst info.live)}
  else if info.live.contains dst.base then {info with live := uses (info.live.erase dst.base)}
  else {info with unused := candidate.toList ++ info.unused}

private def transfer (selected : Option Suffix.Site) (entry : Op × Nat) (out : BlockInfo) : BlockInfo :=
  let (op, i) := entry
  match op with
  | .binary _ a b d => assign out d (fun xs => reads (reads xs a) b) (some i)
  | .unary _ a d | .convert a _ d => assign out d (reads · a) (some i)
  | .store d a => assign out d (reads · a)
  | .constant _ d => assign out d id
  | .copy a d | .move a d => assign out d (place a)
  | .construct _ args d => assign out d (args.foldl reads ·)
  | .borrow _ a d =>
    let before := assign out d id
    {before with live := place a before.live}
  | .assumedBorrow claims _ a d | .assumedRead claims _ a d =>
    let before := assign out d id
    let live := claims.foldl (fun xs claim => claim.anchors.foldl (fun ys i => ys.insert i) xs)
      (place a before.live)
    {before with live}
  | .proofAssert id a =>
    if selected.any (·.site == id) then {out with live := reads out.live a} else out
  | .storageLive slot | .storageDead slot => {out with live := out.live.erase slot}
  | .drop p _ => assign out p id
  | .cleanup roots _ => {out with live := roots.foldl List.erase out.live}
  | .checkPlace p => {out with live := place p out.live}
  | .proofStart _ => out

-- Process forward edges in one reverse pass. Treat back edges and
-- transfers with unknown successors as observing every local.
private def blockInfo (b : Body) (selected : Option Suffix.Site) (keepResult : Bool)
    (entry : Block × Nat) (later : List BlockInfo) : List BlockInfo :=
  let (block, i) := entry
  let all := List.range b.locals.length
  let live := fun j =>
    if j ≤ i then all
    else if selected.any (·.block < j) then []
    else ((later[j - (i + 1)]?).map BlockInfo.live).getD all
  let out := match block.term with
    | .ret => if keepResult then [b.returnLocal] else []
    | .abort | .unreachable => []
    | .goto j => live j
    | .branch arg x y =>
      -- The branch rule must independently close the proposed suffix.
      if selected.any (·.block < x) then live y
      else if selected.any (·.block < y) then live x
      else reads ((live x).foldl (fun xs i => xs.insert i) (live y)) arg
    | .call target args dst next =>
      let slots := args.foldl reads ((live next).erase dst)
      match target with
      | .direct _ | .intrinsic _ => slots
      | .callable p _ => place p slots
      | _ => all
    | _ => all
  block.ops.zipIdx.foldr (transfer selected) {live := out} :: later

/-- Only the selected marker needs its Boolean result. Other markers
still read a scalar and can stop the actual program. -/
def dependencies (b : Body) (selected : Option Suffix.Site) (keepResult : Bool) :
    List BlockInfo :=
  b.blocks.zipIdx.foldr (blockInfo b selected keepResult) []

end SomeLang.Proof.Slice
