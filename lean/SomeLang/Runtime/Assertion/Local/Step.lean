import SomeLang.Runtime.Assertion.Local.Drain

/-! A segment advances the current frame and preserves every enclosing caller. -/

namespace SomeLang.Runtime.Assertion.Local
open Extensions (hooks)

variable {c : Scope} {b pc i b' pc' n : Nat} {xs ys zs : List Cell}
  {ws : List Work} {op : Op} {term : Term}

def opAt (c : Scope) (b pc : Nat) : Option Op :=
  c.code.blocks[b]?.bind fun block => block.ops[pc]?

def termAt (c : Scope) (b pc : Nat) : Option Term :=
  c.code.blocks[b]?.bind fun block => if pc = block.ops.length then some block.term else none

def ordinary : Op → Bool
  | .proofAssert .. | .proofStart .. => false
  | _ => true

theorem current (ok : c.Safe) (xs : List Cell) :
    (c.state b pc xs).currentOp? = opAt c b pc := by
  simp [State.currentOp?, State.block?, State.point, Scope.state, Frame.point, ok.found, opAt, guard]

private theorem idle (ok : c.Safe) (b pc : Nat) (xs : List Cell) :
    hooks.schedule none (c.state b pc xs) = .ok ((), c.state b pc xs) := by
  let s := c.state b pc xs
  have disp := s.extra.dispatch_alone s.stack ok.alone ok.runnable
  change Extensions.schedule none s = _
  have active : s.result.isSome = false := by rw [show s.result = none from ok.active]; rfl
  simp only [Extensions.schedule, bind_eval, get_eval, active, Bool.false_eq_true,
    ↓reduceIte, disp]
  rfl

private theorem transition_segment (ok : c.Safe)
    (silent : (c.state b pc xs).currentOp?.all ordinary)
    (go : transition hooks (c.state b pc xs) = .ok ((), c.state b' pc' ys)) :
    Timed (c.state b pc xs) (c.state b' pc' ys) 1 := by
  refine Timed.single ?_ (fun _ => rfl)
  intro body site choice legal
  obtain ⟨stepEq, eventEq⟩ := soleChoice (body := body) (site := site)
    (show (c.state b pc xs).extra.ready.toList.isEmpty = true from ok.alone) legal
  rw [stepEq, eventEq]
  constructor
  · change observe body site (c.state b pc xs) = _
    unfold observe
    simp only [show (c.state b pc xs).stack =
      { c.frame with block := b, operation := pc, work := [] } :: c.initial.stack.tail from rfl]
    split
    · rfl
    cases eq : (c.state b pc xs).currentOp? with
    | none => rfl
    | some op =>
      rw [eq] at silent
      cases op <;> first | rfl | contradiction
  · have active : (c.state b' pc' ys).result = none := ok.active
    simp [Runtime.step, go, active, idle ok]

theorem immediate (ok : c.Safe) (atOp : opAt c b pc = some op) (quiet : ordinary op)
    (go : operation hooks op (c.state b pc xs) = .ok ((), c.state b (pc+1) ys)) :
    Timed (c.state b pc xs) (c.state b (pc + 1) ys) 1 := by
  have currentOp := (current ok xs).trans atOp
  apply transition_segment ok (by rw [currentOp]; exact quiet)
  simp only [transition, head, bind_eval, get_eval, List.isEmpty_nil, ↓reduceIte, currentOp, go]
  simp [Scope.state, pure_eval]

theorem queued (ok : c.Safe) (atOp : opAt c b pc = some op) (quiet : ordinary op)
    (go : operation hooks op (c.state b pc xs) = .ok ((), c.state b pc ys ws))
    (drain : Drains c b pc ys ws n zs) (bound : n ≤ 3 * c.width) :
    Timed (c.state b pc xs) (c.state b (pc + 1) zs) 1 := by
  have currentOp := (current ok xs).trans atOp
  apply transition_segment ok (by rw [currentOp]; exact quiet)
  have due : (c.state b pc ys ws).stack.head?.any (fun f =>
      f.id == c.frame.id && !f.work.isEmpty) = true := by
    simp [Scope.state, drain.pending]
  have cleared := drain.complete (by
    have := Scope.large (b := b) (pc := pc) (xs := ys) (ws := ws) ok
    omega)
  simp only [transition, head, bind_eval, get_eval, List.isEmpty_nil, ↓reduceIte, currentOp, go,
    due, cleared, pure_eval]

theorem jumpTo (ok : c.Safe) (atEnd : termAt c b pc = some term)
    (go : terminator hooks term (c.state b pc xs) = .ok ((), c.state b' 0 xs)) :
    Timed (c.state b pc xs) (c.state b' 0 xs) 1 := by
  obtain ⟨block, seen, last⟩ := Option.bind_eq_some_iff.mp atEnd
  split at last
  · rename_i done
    cases last
    have noOp : (c.state b pc xs).currentOp? = none := by
      rw [current ok, opAt, seen, done]
      simp
    have endAt : (c.state b pc xs).currentTerm? = some block.term := by
      simp [State.currentTerm?, State.block?, State.point, Frame.point, Scope.state, ok.found, seen, done, guard]
    apply transition_segment ok (by rw [noOp]; rfl)
    simp only [transition, head, bind_eval, get_eval, List.isEmpty_nil, ↓reduceIte, noOp, endAt, go]
    simp [Scope.state, pure_eval]
  · contradiction

end SomeLang.Runtime.Assertion.Local
