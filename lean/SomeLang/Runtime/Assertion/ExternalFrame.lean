import SomeLang.Runtime.Assertion.Respond

/-!
A read-only foreign call cannot modify caller storage or enter a callback.
A normal return supplies one of the values admitted by its destination.
The resumed state still contains the actual argument snapshots, call
history, and the foreign frame's return block.
-/

namespace SomeLang.Runtime.Assertion.ExternalFrame
open Backward
open SomeLang.Runtime.Assertion.Local (bind_eval get_eval modify_eval)

/-- Check the actual instruction before looking at a shadow or its choices. -/
def ready (s : State) : Bool :=
  match s.stack, s.currentOp?, s.currentTerm? with
  | f :: _, none, some (.external decl) =>
    s.extra.ready.toList.isEmpty && f.work.isEmpty && decl.callbacks.isEmpty &&
      decl.signature.params.all (!·.writable) && !decl.signature.result.aggregate
  | _, _, _ => false

-- Draw the ABI result and the value that the adapter installs together.
-- The real output check supplies the range proof for a successful step.
private def draw (ty : Ty) (n : Nat) : FFI.Data × Datum :=
  match ty with
  | .unit => (.unit, .scalar .unit)
  | .bool => (.bool (n % 2 == 1), .scalar (.bool (n % 2 == 1)))
  | .int t => (.int (t.fromBits n), .scalar (.int t (t.fromBits n)))
  | .float t => (.float (t.toBits n), .scalar (.float t (t.toBits n)))
  -- The adapter can accept only a foreign handle in the remaining case.
  | _ => (.handle n, .pointer n)

private theorem drawn {ty : Ty} {v : FFI.Data} {s t : State} {value : Datum}
    (ok : Foreign.outputScalar ty v s = .ok (value, t)) :
    t = s ∧ ∃ n, draw ty n = (v, value) := by
  unfold Foreign.outputScalar at ok
  split at ok <;> try contradiction
  · cases ok
    exact ⟨rfl, 0, rfl⟩
  · rename_i b
    cases ok
    cases b
    · exact ⟨rfl, 0, rfl⟩
    · exact ⟨rfl, 1, rfl⟩
  · rename_i t x
    split at ok <;> try contradiction
    rename_i good
    cases ok
    exact ⟨rfl, t.toBits x, by simp [draw, IntTy.fromBits_toBits good]⟩
  · rename_i t x
    split at ok <;> try contradiction
    rename_i good
    cases ok
    exact ⟨rfl, x, by simp [draw, FloatTy.toBits_of_lt good]⟩
  · rename_i id
    simp only [bind_eval, get_eval] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl, id, rfl⟩

private def supply (decl : Foreign) (f : Frame) (world : FFI.World) (n : Nat) : Eval Unit := do
  modify fun s => { s with world.cursor := world.cursor + 1 }
  let args ← parameters f
  let values ← (decl.signature.params.zip args).mapM fun (t, id) => Foreign.input t id
  let dst ← localCell (← bodyAt f.body).returnLocal
  let (reply, value) := draw (← cell dst).ty n
  put dst value
  let record : FFI.Record := ⟨decl.symbol, values, reply⟩
  modify fun s => { s with world.history := record :: world.history }
  jump 1

private theorem supplied {s t : State} {decl : Foreign} {f : Frame}
    (callbacks : decl.callbacks = []) (plain : decl.signature.params.all (!·.writable))
    (scalar : decl.signature.result.aggregate = false)
    (move : Respond.reply decl f s.world s = .ok ((), t)) :
    ∃ n, supply decl f s.world n s = .ok ((), t) := by
  simp only [Respond.reply, Foreign.respond, supply, bind_eval, modify_eval] at move ⊢
  -- Both parameter lookup and argument reads must have succeeded.
  iterate 2 split at move <;> try contradiction
  rename_i values _ _
  let impl := (s.world.bindings.lookup decl.symbol).getD ⟨FFI.unknown decl.signature, false⟩
  cases reply : impl.run ⟨values, f.replies, s.world.history⟩ (s.world.oracle.sample s.world.cursor) <;>
    unfold impl at reply <;> rw [reply] at move <;> try contradiction
  all_goals
    rename_i writes updates
    by_cases changed : writes ≠ [] ∨ updates ≠ []
    · simp only [bind_eval, Foreign.updateBuffers_readOnly plain _ _ _ _ changed] at move
      contradiction
    simp at changed
    obtain ⟨rfl, rfl⟩ := changed
    simp only [bind_eval, Foreign.updateBuffers_nil, scalar, Bool.false_eq_true, ↓reduceIte] at move
    try rw [Foreign.invoke_noCallbacks callbacks] at move; contradiction
  -- Read the return slot, then identify the admitted scalar.
  iterate 4 split at move <;> try contradiction
  rename_i answer
  obtain ⟨rfl, n, drawOk⟩ := drawn answer
  refine ⟨n, ?_⟩
  rw [drawOk]
  exact move

/-- Abstract the reply while retaining all real argument reads, storage
updates, history, and scheduling. A stop produces no new state. -/
def returned (s : State) (n : Nat) : Status :=
  match s.stack, s.currentTerm? with
  | f :: _, some (.external decl) => after s f (supply decl f s.world n)
  | _, _ => .stopped (.failed s.point .invalidPoint)

/-- An arbitrary shadow can stop execution. Every continuing dispatch
agrees with a reply in the abstract family. -/
theorem back {body site : Nat} {s : State} {post : State → Prop}
    (ok : ready s = true) (rest : ∀ n, wlp post (returned s n)) : Back body site post s := by
  unfold ready at ok
  split at ok <;> try contradiction
  rename_i f fs decl stack op term
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨alone, work⟩, callbacks⟩, readOnly⟩, scalar⟩ := ok
  simp only [Bool.not_eq_true'] at scalar
  apply Respond.back (by simp [Respond.ready, stack, op, term, alone, work])
  apply wlp_iff.mpr
  intro t moved
  simp only [Respond.returned, stack, term] at moved
  obtain ⟨_, executed, resume⟩ := after_running moved
  obtain ⟨n, reply⟩ := supplied (List.isEmpty_iff.mp callbacks) readOnly scalar executed
  apply wlp_iff.mp (rest n)
  simp only [returned, stack, term]
  exact resume _ reply

/-- Use this rule outside pending evaluations only. The continuation
must cover every normal reply, including the full external history. -/
theorem visits {body site : Nat} {s : State} (ok : ready s = true)
    (rest : ∀ n, wlp (Visits body site) (returned s n)) : Visits body site s :=
  visits_iff.mpr (back ok rest)

end SomeLang.Runtime.Assertion.ExternalFrame
