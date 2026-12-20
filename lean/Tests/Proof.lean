import SomeLang.Proof

/-! The proof rules also accept user-supplied MIR without a compiler plugin. -/

namespace ProofTests
open SomeLang SomeLang.Proof

private def voidBody (blocks : List Block) : Body where
  locals := [⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 0
  blocks := blocks

-- Cutting the outer loop does not break the inner self-loop.
private def nested := voidBody [
  ⟨[], .branch (.constant (.bool true)) 1 2⟩,
  ⟨[], .branch (.constant (.bool false)) 0 1⟩,
  ⟨[], .ret⟩]

#guard !covers nested []
#guard !covers nested [0]
#guard covers nested [0, 1]
#guard uncoveredCycle? nested [0] == some 1
#guard (uncoveredCycle? nested [0, 1]).isNone
#guard !covers nested [0, 1, 9]
#guard !covers (voidBody [⟨[], .goto 9⟩]) [0]

-- A comparison with the same temporary twice has no separate range bound.
private def aliasRange : Program where
  entry := 0
  bodies := [{
    locals := [⟨.int .i64, .temporary⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 2
    blocks := [⟨[.binary .lt (.local 0) (.local 0) 1], .branch (.local 1) 0 1⟩, ⟨[], .ret⟩]
  }]

#guard (Plan.rangeSlots aliasRange 0).isNone

-- Recomputing both recursive calls independently would visit 2^40 subtrees.
private def fanout : Program where
  entry := 0
  bodies := [voidBody [⟨[], .call 0 [] 0 1⟩, ⟨[], .call 0 [] 0 2⟩, ⟨[], .ret⟩]]

#guard blockBound fanout 40 0 == 3 * (2^40 - 1)
#guard blockBound fanout 40 7 == 0

private def spin : Program where
  entry := 0
  bodies := [voidBody [⟨[.storageLive 0], .goto 1⟩, ⟨[], .goto 1⟩]]

-- A resumed block executes only the remaining operations and its terminator.
example : runBlock spin ⟨⟨0, 0, 1, [.dead]⟩, []⟩ =
    .running ⟨⟨0, 1, 0, [.dead]⟩, []⟩ := by cbv

example : runBlock spin ⟨⟨0, 0, 2, [.dead]⟩, []⟩ =
    .stopped (.failed ⟨0, 0, 2⟩ .invalidPoint) := by cbv

-- A literal list can still hold symbolic values. Out-of-bounds updates
-- leave every cell unchanged.
example (s : Slot) : ([s].set 9 .dead)[0]? = some s := by cbv
example (s : Slot) : ([s].set 0 .dead)[1]? = none := by cbv

-- A loop can be safe for every finite prefix without ever returning.
theorem spin_safe : Safe spin [] (fun _ => False) := by
  mir_vcg (Plan.loop 1 (fun _ : Unit => []) (fun _ => True))

example : Safe spin [] (fun _ => False) := by
  some_auto (Plan.loop 1 (fun _ : Unit => []) (fun _ => True))

example : ¬Returns spin [] .unit := by
  intro h
  obtain ⟨k, stop⟩ := h.execute
  exact spin_safe.result stop

-- Invalid inputs must not satisfy even a trivial outcome contract.
example : ¬Total spin [.unit] (fun _ => True) := by
  intro h
  exact h

private def withParameter : Program where
  entry := 0
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .temporary⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 2
    blocks := [⟨[.storageLive 0, .storageLive 1, .storageLive 2], .goto 1⟩, ⟨[], .goto 1⟩]
  }]

#guard Plan.validBindings withParameter [(0, .int .i64 3)]
#guard !Plan.validBindings withParameter [(0, .int .i64 3), (0, .int .i64 3)]
#guard !Plan.validBindings withParameter [(0, .int .u64 3)]
#guard !Plan.validBindings withParameter [(1, .int .i64 3)]
#guard !Plan.validBindings withParameter [(2, .unit)]
#guard !Plan.validBindings withParameter [(3, .unit)]

-- Neither a duplicate entry, an extra value nor the wrong value may certify the cut.
example : Safe withParameter [.int .i64 3] (fun _ => False) := by
  fail_if_success (mir_vcg (Plan.loop 1
    (fun _ : Unit => [.int .i64 3, .int .i64 777]) (fun _ => True)); done)
  fail_if_success (mir_vcg (Plan.named 1
    (fun _ : Unit => [(0, .int .i64 3), (0, .int .i64 3)]) (fun _ => True)); done)
  fail_if_success (mir_vcg (Plan.named 1
    (fun _ : Unit => [(0, .int .i64 4)]) (fun _ => True)); done)
  mir_vcg (Plan.named 1 (fun _ : Unit => [(0, .int .i64 3)]) (fun _ => True))

private def alwaysAbort : Program where
  entry := 0
  bodies := [voidBody [⟨[], .abort⟩]]

example : Aborts alwaysAbort [] .sourceAbort := by mir_vcg
example : Aborts alwaysAbort [] .sourceAbort := by some_auto

example : Total alwaysAbort [] (fun _ => True) := by some_auto

section
-- A local normal form can hide transitivity from arithmetic solvers.
private def earlier (a b : Int) : Prop := a < b
@[local simp] private theorem asEarlier (a b : Int) : a < b ↔ earlier a b := Iff.rfl

example (a b c : Int) (ab : a < b) (bc : b < c) :
    Total alwaysAbort [] (fun _ => a < c) := by
  fail_if_success (mir_vcg; done)
  some_auto

-- If neither attempt closes the goal, continue from the simplified state.
private def gap (a b : Int) : Prop := 2 * a < 2 * b

example (a b c : Int) (ab : a < b) (bc : gap b c) :
    Total alwaysAbort [] (fun _ => a < c) := by
  some_auto
  guard_hyp ab :ₛ earlier a b
  unfold earlier at ab
  unfold gap at bc
  omega
end

example : ¬Returns alwaysAbort [] .unit := by
  intro h
  have bad := h.safe.result (k := 1) (o := .failed ⟨0, 0, 0⟩ (.abort .sourceAbort)) rfl
  cases bad

private def inc : Body where
  locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .binary .add (.local 0) (.constant (.int .i64 1)) 1], .ret⟩]

private def call : Program where
  entry := 0
  bodies := [{
    locals := [⟨.int .i64, .returnValue⟩]
    entry := 0
    returnLocal := 0
    blocks := [⟨[.storageLive 0], .call 1 [.constant (.int .i64 3)] 0 1⟩, ⟨[], .ret⟩]
  }, inc]

theorem inc_correct (n : Int) (hn : IntTy.i64.inRange n) (bound : n < 9223372036854775807) :
    Returns {call with entry := 1} [.int .i64 n] (.int .i64 (n + 1)) := by
  mir_vcg

private theorem inc_zero (n : Int) (h : n = 0) :
    Returns {call with entry := 1} [.int .i64 n] (.int .i64 (n + 1)) := by
  subst n
  exact inc_correct 0 (by decide) (by decide)

private theorem inc_full (n : Int) (h : n = 9223372036854775807) :
    Aborts {call with entry := 1} [.int .i64 n] .arithmeticOverflow := by
  mir_vcg

private theorem isolated : Returns {bodies := [inc], entry := 0}
    [.int .i64 3] (.int .i64 4) := by mir_vcg

example : Returns call [] (.int .i64 4) := by some_auto
example : Returns call [] (.int .i64 4) := by some_auto using [isolated]

private def afterCall : Plan Unit :=
  Plan.loop 1 (fun _ => []) (fun _ => True)

example : afterCall.entry call [] (fun _ => True) := by some_auto using [inc_correct]
example : (Plan.loop 0 (fun _ : Unit => []) (fun _ => True)).transition
    alwaysAbort (fun _ => True) () := by some_auto

private theorem requiresProof (_pre : False) : Returns {bodies := [inc], entry := 0}
    [.int .i64 3] (.int .i64 4) := isolated

private def different := {inc with blocks := [
  ⟨[.storageLive 1, .constant (.int .i64 5) 1], .ret⟩]}

private theorem wrongCode : Returns {bodies := [different], entry := 0}
    [.int .i64 3] (.int .i64 5) := by mir_vcg

-- Transport must retain any premises from the original theorem.
example : Returns call [] (.int .i64 4) := by
  fail_if_success (mir_vcg using [requiresProof]; done)
  mir_vcg using [isolated]

-- The caller passes 3. A premise that requires 3 = 0 must remain open.
example : Returns call [] (.int .i64 4) := by
  fail_if_success mir_vcg using [spin_safe]
  fail_if_success mir_vcg using [wrongCode]
  fail_if_success (mir_vcg using [inc_zero]; done)
  fail_if_success (mir_vcg using [inc_full]; done)
  mir_vcg using [inc_full, inc_correct]

example : Aborts {call with entry := 1} [.int .i64 9223372036854775807] .arithmeticOverflow := by
  mir_vcg

-- The callee theorem supplies the middle segment. Only the caller prologue
-- and final return reduce here.
example : Returns call [] (.int .i64 4) := by
  let callee : State := { frame := ⟨1, 0, 0, [.present (.int .i64 3), .dead]⟩ }
  let caller : Caller := ⟨⟨0, 0, 1, [.vacant]⟩, 0, 1, []⟩
  let resumed : Frame := ⟨0, 1, 0, [.present (.int .i64 4)]⟩
  have spec := inc_correct 3 (by decide) (by decide)
  obtain ⟨k, _, middle⟩ := spec.resume (p := call) (s := callee)
    (caller := caller) (frame := resumed) rfl rfl []
  unfold Returns Total
  refine Start.intro (body := _) (frame := _) (by rfl) (by rfl) (by simp) ?_
  refine ⟨2 + k + 1, .returned (.int .i64 4), ?_, rfl⟩
  rw [run_add, run_add call 2]
  change run call 1 (run call k (.running (callee.extend [caller]))) = _
  rw [middle]
  rfl

-- The first call returns normally. A proof of that call must not bypass
-- the second call or its abort.
private def twoCalls : Program where
  entry := 0
  bodies := [{
    locals := [⟨.unit, .returnValue⟩, ⟨.int .i64, .temporary⟩]
    entry := 0
    returnLocal := 0
    blocks := [
      ⟨[.storageLive 0, .storageLive 1], .call 1 [.constant (.int .i64 3)] 1 1⟩,
      ⟨[], .call 2 [] 0 2⟩, ⟨[], .ret⟩]
  }, inc, voidBody [⟨[], .abort⟩]]

private theorem firstCall : Returns {twoCalls with entry := 1} [.int .i64 3] (.int .i64 4) := by
  mir_vcg

private theorem secondCall : Aborts {twoCalls with entry := 2} [] .sourceAbort := by
  mir_vcg

private theorem conditionalAbort (_pre : False) :
    Aborts {twoCalls with entry := 2} [] .sourceAbort := secondCall

example : Aborts twoCalls [] .sourceAbort := by
  fail_if_success (mir_vcg using [firstCall, conditionalAbort]; done)
  mir_vcg using [firstCall, secondCall]

example : ¬Returns twoCalls [] .unit := by
  intro returned
  obtain ⟨fuel, stop⟩ := returned.execute
  have failed : Aborts twoCalls [] .sourceAbort := by mir_vcg using [firstCall, secondCall]
  exact failed.safe.result stop

private def checkedCall : Program where
  entry := 0
  bodies := [{
    locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1], .call 1 [.local 0] 1 1⟩, ⟨[], .ret⟩]
  }, inc]

private theorem fits (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    Returns {checkedCall with entry := 1} [.int .i64 x] (.int .i64 (x + 1)) := by
  mir_vcg

-- A caller may rely only on the guaranteed relation. It cannot guess a
-- particular witness from the implementation of the callee.
private theorem grows (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    ∃ y, x < y ∧ Returns {checkedCall with entry := 1} [.int .i64 x] (.int .i64 y) := by
  mir_vcg

example (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    ∃ y, x < y ∧ Returns checkedCall [.int .i64 x] (.int .i64 y) := by
  mir_vcg using [grows]

example (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    ∃ y, x < y ∧ Returns checkedCall [.int .i64 x] (.int .i64 y) := by
  some_auto using [grows]

example (x : Int) (hx : IntTy.i64.inRange x) (room : x < 9223372036854775807) :
    Returns checkedCall [.int .i64 x] (.int .i64 (x + 1)) := by
  fail_if_success (mir_vcg using [grows]; done)
  mir_vcg using [fits]

private theorem overflow (x : Int) (full : x = 9223372036854775807) :
    Aborts {checkedCall with entry := 1} [.int .i64 x] .arithmeticOverflow := by
  mir_vcg

-- Either theorem alone would leave an unproved premise on part of the
-- input domain. Together they cover every signed 64-bit input.
example (x : Int) (hx : IntTy.i64.inRange x) :
    Total checkedCall [.int .i64 x] (fun o => o = .returned (.int .i64 (x + 1)) ∨
      ∃ pc, o = .failed pc (.abort .arithmeticOverflow)) := by
  fail_if_success (mir_vcg using [fits]; done)
  fail_if_success (mir_vcg using [overflow]; done)
  mir_vcg using [fits, overflow]

private def unchanged : Program where
  entry := 0
  bodies := [{
    locals := [⟨.exclusive (.int .i64), .parameter⟩, ⟨.unit, .returnValue⟩]
    entry := 0
    returnLocal := 1
    blocks := [⟨[.storageLive 1, .drop 0 .return], .ret⟩]
  }]

-- The update cannot disappear when the callee releases its reference.
example (x : Int) (hx : IntTy.i64.inRange x) :
    ¬Returns unchanged [.unique (.int .i64 x)] .unit := by
  have full : Returns unchanged [.unique (.int .i64 x)] .unit [.present (.int .i64 x)] := by
    mir_vcg
  intro missing
  obtain ⟨_, stop⟩ := missing.execute
  cases full.safe.result stop

end ProofTests
