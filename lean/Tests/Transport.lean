import SomeLang.Proof

/-! Reusing contracts across differently numbered captures. -/

namespace TransportTests
open SomeLang SomeLang.Proof

private def procedure (blocks : List Block) : Body :=
  ⟨[⟨.unit, .returnValue⟩], 0, 0, blocks⟩

private def invoke (id : Nat) : Body :=
  procedure [⟨[.storageLive 0], .call id [] 0 1⟩, ⟨[], .ret⟩]

private def leaf := procedure [⟨[.storageLive 0], .ret⟩]
private def stop := procedure [⟨[], .abort⟩]

private def standalone : Program := ⟨[invoke 1, leaf], 0, []⟩
private def linked : Program := ⟨[leaf, stop, invoke 0], 2, []⟩

private theorem relocated : Renaming standalone linked [2, 0] := by constructor <;> rfl

example (args : List Value) (fuel : Nat) :
    execute linked args fuel =
      Transport.status (Transport.destination linked [2, 0]) (execute standalone args fuel) :=
  relocated.execute args fuel

private theorem ok : Returns standalone [] .unit := by mir_vcg

example : Returns linked [] .unit := ok.transport relocated

example : Returns linked [] .unit := ok.reuse

-- The theorem was proved for a helper inside another capture. Its caller
-- has no copy of the unrelated abort block or the old wrapper.
private theorem helper (layouts : List Layout := linked.layouts) :
    Returns {linked with layouts} [] .unit := by mir_vcg

private theorem guardedHelper (_pre : False) (layouts : List Layout := linked.layouts) :
    Returns {linked with layouts} [] .unit := helper layouts

private def fresh : Program := ⟨[invoke 1, invoke 2, leaf], 0, [.tuple []]⟩

example : Returns standalone [] .unit := (helper []).restrict.reuse

example : Returns fresh [] .unit := by
  fail_if_success (mir_vcg using [guardedHelper]; done)
  mir_vcg using [helper]

-- Repeated calls, self-edges and a cycle all keep their first number.
private def cyclic : Program := ⟨[
  invoke 2, invoke 1,
  procedure [⟨[], .call 1 [] 0 1⟩, ⟨[], .call 1 [] 0 2⟩, ⟨[], .call 0 [] 0 3⟩, ⟨[], .ret⟩]
], 2, []⟩

#guard Transport.callOrder cyclic == [2, 1, 0]

example : Safe linked [] (fun o => o = .returned .unit) := by
  refine Safe.transport ok.safe relocated ?_
  rintro _ rfl
  rfl

example : Safe standalone [] (fun o => o = .returned .unit) := by
  refine Safe.reflect (ok.transport relocated).safe relocated ?_
  rintro (_ | _) valid
  · exact valid
  · cases valid

private def failing : Program := ⟨[invoke 1, stop], 0, []⟩
private def failingLinked : Program := ⟨[stop, invoke 0], 1, []⟩

private theorem fails : Aborts failing [] .sourceAbort := by mir_vcg

example : Aborts failingLinked [] .sourceAbort :=
  fails.transport (ids := [1, 0]) ⟨rfl, rfl, rfl⟩

example : Aborts failingLinked [] .sourceAbort := fails.reuse

private theorem embeddedFailure : Aborts failingLinked [] .sourceAbort := fails.reuse

example : Aborts failing [] .sourceAbort := embeddedFailure.restrict.reuse

-- The proof of the nested call uses both the renumbered root and its edge.
private def outer : Program := ⟨[stop, invoke 0, invoke 1], 2, []⟩

private theorem conditional (_pre : False) : Aborts failing [] .sourceAbort := fails

example : Aborts outer [] .sourceAbort := by
  fail_if_success mir_vcg using [ok]
  fail_if_success mir_vcg using [helper]
  fail_if_success (mir_vcg using [conditional]; done)
  mir_vcg using [embeddedFailure]

-- The same call signature is insufficient. The callee body must match.
example : ¬Renaming standalone failingLinked [1, 0] := by
  intro h
  exact absurd h.code (by decide)

-- An incorrect edge in the root body changes the meaning of the program.
example : ¬Renaming standalone {linked with bodies := [leaf, stop, invoke 1]} [2, 0] := by
  intro h
  exact absurd h.code (by decide)

-- No reachable body can be omitted, and the entry and layouts remain part of the contract.
example : ¬Renaming standalone linked [2] := by
  intro h
  exact absurd h.code (by decide)

-- Restriction cannot hide a missing callee. The check still covers every
-- target discovered from the selected entry.
private def dangling : Program := ⟨[invoke 9], 0, []⟩

example : ¬Renaming (Transport.subprogram dangling) dangling (Transport.callOrder dangling) := by
  intro h
  exact absurd h.code (by decide)

example : ¬Renaming standalone {linked with entry := 0} [2, 0] := by
  intro h
  exact absurd h.entry (by decide)

example : ¬Renaming standalone {linked with layouts := [.tuple []]} [2, 0] := by
  intro h
  exact absurd h.layouts (by decide)

-- A layout-dependent body can quantify over the suffix it does not use.
-- The tuple layout at index zero must still agree in both captures.
private def makePair : Body where
  locals := [⟨.aggregate 0, .returnValue⟩]
  entry := 0
  returnLocal := 0
  blocks := [⟨[.storageLive 0, .construct none [.constant (.int .i64 1), .constant .unit] 0], .ret⟩]

private def pairLayouts := [Layout.tuple [.int .i64, .unit]]

private def pair : Value := .aggregate 0 none (.ofList [.int .i64 1, .unit])

private def maker : Program := ⟨[makePair], 0, pairLayouts⟩

private def larger : Program := ⟨[
  {makePair with blocks := [⟨[.storageLive 0], .call 1 [] 0 1⟩, ⟨[], .ret⟩]},
  makePair], 0, pairLayouts ++ [.tuple []]⟩

private theorem oneTable : Returns maker [] pair := by mir_vcg

private theorem anySuffix (suffix : List Layout := []) :
    Returns {maker with layouts := pairLayouts ++ suffix} [] pair := by
  mir_vcg

private theorem wrongPrefix (suffix : List Layout := []) :
    Returns {maker with layouts := pairLayouts ++ [.tuple [.bool]] ++ suffix} [] pair := by
  mir_vcg

private theorem stillConditional (_pre : False) (suffix : List Layout := []) :
    Returns {maker with layouts := pairLayouts ++ suffix} [] pair :=
  anySuffix suffix

example : Returns larger [] pair := by
  fail_if_success mir_vcg using [oneTable]
  fail_if_success mir_vcg using [wrongPrefix]
  fail_if_success (mir_vcg using [stillConditional]; done)
  mir_vcg using [anySuffix]

-- The default still applies when the theorem is used directly.
example : Returns maker [] pair := anySuffix

-- The caller can quantify over a further suffix of its own.
example (extra : List Layout) :
    Returns {larger with layouts := larger.layouts ++ extra} [] pair := by
  fail_if_success (mir_vcg using [stillConditional]; done)
  mir_vcg using [anySuffix]

private theorem stops (layouts : List Layout := failing.layouts) :
    Aborts {failing with layouts} [] .sourceAbort := by mir_vcg

example : Aborts {outer with layouts := [.tuple []]} [] .sourceAbort := by
  mir_vcg using [stops]

-- Renumber the possible callees without changing which tag selects each one.
private def indirect (targets : List Nat) : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.exclusive (.aggregate 0), .temporary⟩,
    ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [
    ⟨[.storageLive 1, .storageLive 2, .borrow .exclusive 0 1], .invoke 0 targets [.local 1] 2 1⟩,
    ⟨[.drop 0 .return], .ret⟩]

private def accept : Body where
  locals := [⟨.exclusive (.aggregate 0), .parameter⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .drop 0 .return], .ret⟩]

private def reject := {accept with blocks := [⟨[], .goto 1⟩, ⟨[], .abort⟩]}

private def dispatch : Program := ⟨[indirect [1, 2], accept, reject], 0, [.callable [[], []]]⟩
private def moved : Program := ⟨[reject, indirect [2, 0], accept], 1, dispatch.layouts⟩

#guard Transport.callOrder moved == [1, 2, 0]
#guard blockBound dispatch 3 0 == 4

private def closure (tag : Nat) : Value := .aggregate 0 (some tag) .nil

private theorem onAccept : Returns {dispatch with entry := 1}
    [.unique (closure 0)] .unit [.present (closure 0)] := by mir_vcg

private theorem onReject : Aborts {dispatch with entry := 2}
    [.unique (closure 1)] .sourceAbort := by mir_vcg

private theorem normal : Returns dispatch [closure 0] .unit := by
  mir_vcg using [onAccept]

private theorem rejected : Aborts dispatch [closure 1] .sourceAbort := by
  mir_vcg using [onReject]

example : Returns moved [closure 0] .unit := normal.reuse
example : Aborts moved [closure 1] .sourceAbort := rejected.reuse

-- A permutation of the target table alone would change the outcome.
example : ¬Renaming dispatch {moved with bodies := [reject, indirect [0, 2], accept]} [1, 2, 0] := by
  intro h
  exact absurd h.code (by decide)

end TransportTests
