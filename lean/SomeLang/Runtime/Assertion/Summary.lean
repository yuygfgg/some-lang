import SomeLang.Runtime.Assertion.Region

/-!
A summary can propose a complete post-call state. Its theorem must
justify the call for the actual program, caller, store and world. A
source name only selects candidates. It never justifies the transition.
-/

namespace SomeLang.Runtime.Assertion

abbrev CheckCall := Nat → Nat → Nat → State → Option State

/-- A successful check proves a real call and its advertised effects.
The checker can decline a call by returning none. -/
structure Summary (check : CheckCall) (post : State → State → Prop) : Prop where
  valid : ∀ {body site callee s t}, check body site callee s = some t →
    Call body site callee s t ∧ post s t

variable {check : CheckCall} {post : State → State → Prop} {body site : Nat}

/-- Use a checked summary as a contract with an explicit precondition. -/
theorem Summary.contract (h : Summary check post) (body site callee : Nat) :
    Contract body site callee (fun s => (check body site callee s).isSome) post := by
  intro s ok
  exact ⟨_, h.valid (Option.some_get ok).symm⟩

/-- The bound belongs to the callee. A short execution still stops at
the return to its caller. -/
def replay (fuel : Nat) : CheckCall :=
  fun body site callee => Call.check body site callee fuel

theorem replay_sound (fuel : Nat) : Summary (replay fuel) (fun _ _ => True) :=
  ⟨fun h => ⟨Call.ofCheck h, trivial⟩⟩

abbrev Rule := (body site : Nat) → Shortcut body site

private def candidates (s : State) : List Nat :=
  match s.currentTerm? with
  | some (.call (.direct id) ..) => [id]
  | some (.call (.callable _ targets) ..) => targets
  | _ => []

-- Return a single candidate directly. Matching on its result would
-- force a symbolic callee once more for each layer of dispatch.
private def firstMatch (xs : List α) (f : α → Option β) : Option β :=
  match xs with
  | [x] => f x
  | _ => xs.findSome? f

private theorem matched {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : firstMatch xs f = some b) : ∃ x, f x = some b := by
  unfold firstMatch at h
  split at h
  · exact ⟨_, h⟩
  · obtain ⟨x, _, same⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨x, same⟩

/-- Dispatch only at the actual call instruction. The proof must also
identify the frame that received the arguments. -/
def Rule.ofSummary {run post} (h : Summary run post) (callee : Option Nat) : Rule :=
  fun body site => {
    apply := fun _ s =>
      firstMatch (candidates s) fun id =>
        if callee.all (· == id) then (run body site id s).map Next.resume else none
    resume := by
      intro s result pending found rest
      obtain ⟨id, accepted⟩ := matched found
      split at accepted
      · obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp accepted
        exact (h.valid ok).1.resume rest
      · contradiction }

/-- A terminal theorem can start at any instruction of the selected
body. A pending assertion still needs a proof of progress. -/
def Rule.ofTerminal {check} (h : TerminalSummary check) (callee : Option Nat) : Rule :=
  fun body site => {
    apply := fun pending s =>
      let id := s.point.body
      if pending.isEmpty && callee.all (· == id) && check body site id s then some .done else none
    resume := by
      intro s result pending found _
      dsimp only at found
      split at found
      · rename_i ok
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
        exact h.resume ok.2 ok.1.1 (fun _ impossible => impossible.elim)
      · contradiction }

/-- Charge one step for each certified jump and use the ordinary
instruction if no rule applies. -/
def calls (rules : List Rule) (body site : Nat) : Shortcut body site where
  apply pending s := firstMatch rules fun rule => (rule body site).apply pending s
  resume := by
    intro s result pending found rest
    obtain ⟨rule, accepted⟩ := matched found
    exact (rule body site).resume accepted rest

end SomeLang.Runtime.Assertion
