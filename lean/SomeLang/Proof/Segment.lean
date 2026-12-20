import SomeLang.Proof.Block
import SomeLang.Proof.Cutpoint
import SomeLang.Proof.Graph
import SomeLang.Proof.Call

/-!
Use the interpreter to compute verification conditions between cutpoints.
A segment starts with a real instruction, even at a loop head. A cut in the
entry body applies only to the root activation. Inlined calls run to return.
-/

namespace SomeLang.Proof

def atCut (p : Program) (cuts : List Nat) (s : State) : Bool :=
  s.stack.isEmpty && s.frame.body == p.entry && s.frame.operation == 0 &&
    cuts.contains s.frame.block

private def checkStop (p : Program) (s : State) (post : Outcome → Prop) : Outcome → Prop
  | .failed pc e => Obligation pc (some e) (post (.failed pc e))
  | .returned v updates =>
    let pc := { s.frame.point with operation := s.frame.operation + blockSteps p s - 1 }
    Obligation pc none (post (.returned v updates))

-- A direct call pushes a frame. A theorem may advance through the callee,
-- but its result must still reach the actual caller and its continuation.
private def afterBlock (p : Program) (s t : State) (post : Outcome → Prop)
    (go : State → Prop) : Prop :=
  if s.stack.length < t.stack.length then Invoke p t post go else go t

private theorem afterBlock_invoke {p : Program} {s t : State} {post : Outcome → Prop}
    {go : State → Prop} (h : afterBlock p s t post go) : Invoke p t post go := by
  unfold afterBlock at h
  split at h
  · exact h
  · exact Invoke.expand h

/-- Mark the failed bound separately from a program fault or a bad result. -/
@[cbv_opaque] def Exhausted : Prop := False

/-- A complete segment reaches a stop or a cut. A timeout leaves a false goal. -/
def segment (p : Program) (cuts : List Nat) (post : Outcome → Prop) (next : State → Prop) :
    Nat → State → Prop
  | 0, s => Obligation s.frame.point none Exhausted
  | blocks + 1, s =>
    match runBlock p s with
    | .stopped o => checkStop p s post o
    | .running t => afterBlock p s t post fun u =>
      if atCut p cuts u then Obligation u.frame.point none (next u)
      else segment p cuts post next blocks u

variable {p : Program} {args : List Value} {cuts : List Nat}
    {post : Outcome → Prop} {next : State → Prop} {s : State} {blocks : Nat}

theorem segment_sound (vc : segment p cuts post next blocks s) :
    Advance p s post next := by
  induction blocks generalizing s with
  | zero => exact False.elim vc
  | succ blocks ih =>
    have pos : 0 < blockSteps p s := Nat.zero_lt_succ _
    rw [segment, runBlock_eq] at vc
    cases result : run p (blockSteps p s) (.running s) with
    | stopped o =>
      rw [result] at vc
      exact ⟨blockSteps p s, pos, by rw [result]; cases o <;> exact vc⟩
    | running t =>
      simp only [result] at vc
      obtain stopped | ⟨u, reached, checked⟩ := afterBlock_invoke vc
      · obtain ⟨k, o, done, ok⟩ := stopped
        exact ⟨blockSteps p s + k, by omega, by rw [run_add, result, done]; exact ok⟩
      obtain ⟨k, resumed⟩ := reachable_iff.mp reached
      have through : run p (blockSteps p s + k) (.running s) = .running u := by
        rw [run_add, result, resumed]
      split at checked
      · exact ⟨blockSteps p s + k, by omega, by rw [through]; exact checked⟩
      · obtain ⟨n, _, done⟩ := ih checked
        exact ⟨blockSteps p s + k + n, by omega, by rw [run_add, through]; exact done⟩

/-- Verification without cuts. Success proves termination as well as safety. -/
theorem straight (vc : Start p args (segment p [] post (fun _ => False)
    (blockBound p p.bodies.length p.entry))) : Total p args post :=
  vc.map fun _ h => (segment_sound h).total (fun _ bad => False.elim bad)

end SomeLang.Proof
