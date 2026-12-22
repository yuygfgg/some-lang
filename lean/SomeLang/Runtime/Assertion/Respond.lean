import SomeLang.Runtime.Assertion.Backward

/-!
With only one runnable task, external stop and wait cannot reach a new
visit. The responding path keeps the actual shadow, sample, arguments,
writes, callbacks, and history. It also keeps every future oracle choice.
-/

namespace SomeLang.Runtime.Assertion.Respond
open Backward
open SomeLang.Runtime.Assertion.Local (bind_eval pure_eval get_eval modify_eval)

def ready (s : State) : Bool :=
  match s.stack, s.currentOp?, s.currentTerm? with
  | f :: _, none, some (.external _) => s.extra.ready.toList.isEmpty && f.work.isEmpty
  | _, _, _ => false

def reply (decl : Foreign) (f : Frame) (world : FFI.World) : Eval Unit := do
  modify fun s => { s with world.cursor := world.cursor + 1 }
  let shadow := (world.bindings.lookup decl.symbol).getD ⟨FFI.unknown decl.signature, false⟩
  Foreign.respond decl f world shadow

private theorem replied {s t : State} {decl : Foreign} {f : Frame}
    (alone : s.extra.ready.toList.isEmpty = true)
    (stack : s.stack.head? = some f)
    (moved : Foreign.execute decl s = .ok ((), t)) :
    reply decl f s.world s = .ok ((), t) := by
  simp only [Foreign.execute, reply, top, bind_eval, get_eval, modify_eval, pure_eval, stack] at moved ⊢
  split at moved
  · exact moved
  cases progress : s.world.oracle.progress s.world.cursor <;>
    simp only [progress, alone, bind_eval, get_eval, pure_eval, ↓reduceIte] at moved <;>
    first | contradiction | exact moved

def returned (s : State) (_ : Unit) : Status :=
  match s.stack, s.currentTerm? with
  | f :: _, some (.external decl) => after s f (reply decl f s.world)
  | _, _ => .stopped (.failed s.point .invalidPoint)

theorem back {body site : Nat} {s : State} {post : State → Prop}
    (ok : ready s = true) (rest : wlp post (returned s ())) : Back body site post s := by
  unfold ready at ok
  split at ok <;> try contradiction
  rename_i f fs decl stack op term
  obtain ⟨alone, clear⟩ := Bool.and_eq_true_iff.mp ok
  have head : s.stack.head? = some f := by simp [stack]
  apply Back.silent alone
  · simp [event, observe, stack, op]
  apply wlp_iff.mpr
  intro t moved
  rw [step_eq_after_term head (List.isEmpty_iff.mp clear) op term] at moved
  obtain ⟨_, executed, resume⟩ := after_running moved
  apply wlp_iff.mp rest
  simp only [returned, stack, term]
  exact resume _ (replied alone head executed)

theorem visits {body site : Nat} {s : State} (ok : ready s = true)
    (rest : ∀ choice, wlp (Visits body site) (returned s choice)) : Visits body site s :=
  visits_iff.mpr (back ok (rest ()))

end SomeLang.Runtime.Assertion.Respond
