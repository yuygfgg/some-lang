import SomeLang.Runtime.Assertion.Summary
import Lean.Elab.Tactic

/-!
The program can stop or loop after the last visit to a selected site.
To skip this suffix, prove that every running successor stays past the
selected markers. The invariant allows arbitrary data and heap effects.

In the selected body, check only blocks at or above the cut. Jumps and
returns into this body must land strictly above the cut. Other bodies
can use any block numbers. No call, callback or destructor can enter
the selected body. Task and generator transfers fall back to the scan.
-/

namespace SomeLang.Runtime.Assertion.Suffix

structure Site where
  body : Nat
  site : Nat
  block : Nat
  offset : Nat

/-- A lower bound on the number of frames above any selected activation.
A nested call increases the distance. Only a return can decrease it. -/
structure Cut extends Site where
  depth : Nat

def Cut.dest (c : Cut) (block : Nat) : Prop := c.depth ≠ 0 ∨ c.block < block

def localResume : Resume → Prop
  | .entry | .callback | .cleanup _ | .caller .. => True
  | _ => False

-- A saved return at or below the cut may only resume a different body.
def Site.guardDepth (a : Site) : Resume → Nat
  | .caller _ b => if b ≤ a.block then 1 else 0
  | _ => 0

def Cut.resume (c : Cut) : Resume → Prop
  | .caller _ b => c.dest b
  | r => localResume r

def localJob : Work → Prop
  | .finishTask .. | .finishGenerator .. => False
  | _ => True

def Cut.frame (c : Cut) (f : Frame) : Prop :=
  (f.body ≠ c.body ∨ (c.depth = 0 ∧ c.guardDepth f.resume = 0 ∧
    (c.block < f.block ∨ (c.block = f.block ∧ c.offset ≤ f.operation)))) ∧
  localResume f.resume ∧ ∀ item ∈ f.work, localJob item

def Cut.fresh (c : Cut) (f : Frame) : Prop :=
  f.body ≠ c.body ∧ c.resume f.resume ∧ ∀ item ∈ f.work, localJob item

-- A low return address excludes both the callee and its caller from
-- the selected body. Carry this fact across suspended cleanup work.
def Site.stack (a : Site) (d : Nat) : List Frame → Prop
  | [] => True
  | f :: fs => (Cut.mk a d).frame f ∧ a.stack (max (d - 1) (a.guardDepth f.resume)) fs

def Cut.term (c : Cut) : Term → Prop
  | .goto next => c.dest next
  | .branch _ y n => c.dest y ∧ c.dest n
  | .switchTag _ table => ∀ entry ∈ table, c.dest entry.2
  | .call (.direct id) _ _ next => id ≠ c.body ∧ c.dest next
  | .call (.callable _ ts) _ _ next => c.body ∉ ts ∧ c.dest next
  | .call (.intrinsic .abort) .. => True
  | .call (.intrinsic .len) args _ next => args.length = 1 ∧ c.dest next
  | .external d => (∀ entry ∈ d.callbacks, c.body ∉ entry.2) ∧ c.dest 1
  | .abort | .unreachable | .ret => True
  | _ => False

def Cut.silent (c : Cut) : Op → Prop
  | .proofStart id | .proofAssert id _ => id ≠ c.site
  | _ => True

def Site.program (a : Site) (p : Program) : Prop :=
  (∀ d ∈ p.destructors, d.2 ≠ a.body) ∧
  ∀ i, ∀ hi : i < p.bodies.length, ∀ k, ∀ hk : k < p.bodies[i].blocks.length,
    if i = a.body then a.block ≤ k →
      (Cut.mk a 0).term p.bodies[i].blocks[k].term ∧
        ∀ n, ∀ hn : n < p.bodies[i].blocks[k].ops.length,
          (a.block < k ∨ a.offset ≤ n) → (Cut.mk a 0).silent p.bodies[i].blocks[k].ops[n]
    else (Cut.mk a 1).term p.bodies[i].blocks[k].term

def Cut.good (c : Cut) (s : State) : Prop :=
  c.program s.program ∧ c.stack c.depth s.stack ∧
  s.extra.ready.toList.isEmpty = true ∧ (s.extra.tasks.get? s.extra.current).any (·.status == .runnable)

theorem Site.stack.lower {a : Site} {d e : Nat} {fs : List Frame}
    (hs : a.stack d fs) (le : e ≤ d) : a.stack e fs := by
  induction fs generalizing d e with
  | nil => trivial
  | cons f fs ih =>
    rw [Site.stack] at hs ⊢
    refine ⟨⟨?_, hs.1.2⟩, ih hs.2 (by omega)⟩
    rcases hs.1.1 with h | ⟨h, tail⟩
    · exact .inl h
    · exact .inr ⟨by change d = 0 at h; exact Nat.eq_zero_of_le_zero (h ▸ le), tail⟩

theorem Cut.good.lower {c : Cut} {s : State} (hs : c.good s) {n : Nat} (le : n ≤ c.depth) :
    ({ c with depth := n } : Cut).good s := ⟨hs.1, hs.2.1.lower le, hs.2.2⟩

variable {α β : Type}

/-- An action may fail or return any value. Each successful action
preserves the control-flow invariant. -/
def Keeps (c : Cut) (m : Eval α) : Prop :=
  ∀ ⦃s : State⦄, c.good s → ∀ ⦃x t⦄, m s = .ok (x,t) → c.good t

theorem onBind {m : Eval α} {k : α → Eval β} {s v t} {P : Prop}
    (ran : (m >>= k) s = .ok (v,t))
    (rest : ∀ x u, m s = .ok (x,u) → k x u = .ok (v,t) → P) : P := by
  change Except.bind (m s) _ = _ at ran
  cases first : m s with
  | error => rw [first] at ran; contradiction
  | ok pair =>
    rcases pair with ⟨x,u⟩
    rw [first] at ran
    exact rest x u first ran

namespace Keeps
variable {c : Cut}

theorem pure' (x : α) : Keeps c (pure x) := by
  intro s hs v t h
  cases h
  exact hs

theorem throw' (x : Fault) : Keeps c (throw x : Eval α) := by
  intro s hs v t h
  contradiction

theorem bind' {a : Eval α} {k : α → Eval β} (op : Keeps c a)
    (rest : ∀ x, Keeps c (k x)) : Keeps c (a >>= k) := by
  intro s hs v t h
  exact onBind h fun x _ first last => rest x (op hs first) last

theorem dead {x : Fault} {k : α → Eval β} : Keeps c (throw x >>= k) := by
  intro s hs v t h
  contradiction

theorem get' : Keeps c get := by
  intro s hs v t h
  cases h
  exact hs

theorem modify' {f : State → State} (h : ∀ s, c.good s → c.good (f s)) :
    Keeps c (modify f) := by
  intro s hs v t moved
  cases moved
  exact h _ hs

theorem forList {xs : List α} {b : β} {f : α → β → Eval (ForInStep β)}
    (h : ∀ x a, Keeps c (f x a)) : Keeps c (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact pure' _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind' (h _ _)
    rintro (x|x)
    · exact pure' _
    · exact ih

theorem forArray {xs : Array α} {b : β} {f : α → β → Eval (ForInStep β)}
    (h : ∀ x a, Keeps c (f x a)) : Keeps c (forIn xs b f) := by
  rw [← Array.forIn_toList]
  exact forList h

theorem forSet {xs : Std.TreeSet Nat} {b : β} {f : Nat → β → Eval (ForInStep β)}
    (h : ∀ x a, Keeps c (f x a)) : Keeps c (forIn xs b f) := by
  rw [Std.TreeSet.forIn_eq_forIn_toList]
  exact forList h

theorem forRange {xs : Std.Legacy.Range} {b : β} {f : Nat → β → Eval (ForInStep β)}
    (h : ∀ x a, Keeps c (f x a)) : Keeps c (forIn xs b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forList h

theorem map {xs : List α} {f : α → Eval β} (h : ∀ x, Keeps c (f x)) :
    Keeps c (xs.mapM f) := by
  induction xs with
  | nil => exact pure' _
  | cons _ _ ih =>
    rw [List.mapM_cons]
    exact bind' (h _) fun _ => bind' ih fun _ => pure' _

theorem fold {xs : List α} {b : β} {f : β → α → Eval β}
    (h : ∀ x a, Keeps c (f x a)) : Keeps c (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact pure' _
  | cons _ _ ih =>
    rw [List.foldlM_cons]
    exact bind' (h _ _) fun _ => ih

theorem filter {xs : List α} {f : α → Eval Bool} (h : ∀ x, Keeps c (f x)) :
    Keeps c (xs.filterM f) := by
  have aux (acc : List α) : Keeps c (List.filterAuxM f xs acc) := by
    induction xs generalizing acc with
    | nil => exact pure' _
    | cons _ _ ih =>
      rw [List.filterAuxM]
      exact bind' (h _) fun _ => ih _
  exact bind' (aux _) fun _ => pure' _

end Keeps

section
variable {c : Cut}

theorem Keeps.onState {k : State → Eval α}
    (h : ∀ s, c.good s → Keeps c (k s)) : Keeps c (get >>= k) := by
  intro s hs v t moved
  exact h s hs hs moved

theorem readTop (s : State) : top s =
    match s.stack with
    | [] => .error .invalidPoint
    | f :: _ => .ok (f, s) := by
  simp [top, get, getThe, MonadStateOf.get, bind, StateT.bind, StateT.get,
    pure, Except.pure, Except.bind]
  cases s.stack <;> rfl

theorem Keeps.atTop {k : Frame → Eval α}
    (h : ∀ ⦃s : State⦄, c.good s → ∀ f fs, s.stack = f :: fs →
      ∀ ⦃v t⦄, k f s = .ok (v,t) → c.good t) : Keeps c (top >>= k) := by
  intro s hs v t moved
  change Except.bind (top s) _ = _ at moved
  rw [readTop] at moved
  cases stack : s.stack with
  | nil => rw [stack] at moved; contradiction
  | cons f fs =>
    rw [stack] at moved
    exact h hs f fs stack moved

theorem Keeps.onFrame {k : Frame → Eval α}
    (h : ∀ f, c.frame f → Keeps c (k f)) : Keeps c (top >>= k) := by
  apply Keeps.atTop
  intro s hs f fs stack
  have ok := hs.2.1
  rw [stack, Site.stack] at ok
  exact fun _ _ moved => h f ok.1 hs moved

theorem preserve_updateTop (change : Frame → Frame)
    (stable : ∀ f, c.frame f → c.frame (change f) ∧ (change f).resume = f.resume) :
    Keeps c (updateTop change) := by
  apply Keeps.atTop
  intro s hs f fs stack v t moved
  have ok := hs.2.1
  rw [stack, Site.stack] at ok
  have update := stable f ok.1
  cases moved
  refine ⟨hs.1, ?_, hs.2.2⟩
  change c.stack _ (change f :: s.stack.tail)
  rw [stack, Site.stack, update.2]
  exact ⟨update.1, ok.2⟩

theorem Cut.resume.ok {r} (h : c.resume r) : localResume r ∧ c.guardDepth r ≤ c.depth := by
  cases r <;> simp [Cut.resume, Cut.dest, Site.guardDepth, localResume] at h ⊢
  all_goals first | contradiction | split <;> omega

theorem preserve_pushFrame (f : Frame) (ok : c.fresh f) : Keeps c (pushFrame f) := by
  apply Keeps.modify'
  intro s hs
  have res := ok.2.1.ok
  refine ⟨hs.1, ?_, hs.2.2⟩
  change c.stack _ (f :: s.stack)
  rw [Site.stack]
  exact ⟨⟨Or.inl ok.1, res.1, ok.2.2⟩, hs.2.1.lower (Nat.max_le.mpr ⟨Nat.sub_le _ _, res.2⟩)⟩

theorem preserve_advance : Keeps c advance := by
  apply preserve_updateTop
  intro f hf
  refine ⟨⟨?_, hf.2⟩, rfl⟩
  rcases hf.1 with h | ⟨d, r, h | ⟨e, n⟩⟩
  · exact .inl h
  · exact .inr ⟨d, r, .inl h⟩
  · exact .inr ⟨d, r, .inr ⟨e, Nat.le.step n⟩⟩

theorem preserve_enqueue (items : List Work) (ok : ∀ i ∈ items, localJob i) :
    Keeps c (enqueue items) := by
  apply preserve_updateTop
  exact fun _ hf => ⟨⟨hf.1, hf.2.1, List.forall_mem_append.mpr ⟨ok, hf.2.2⟩⟩, rfl⟩

theorem preserve_jump (b : Nat) (next : c.dest b) : Keeps c (jump b) := by
  apply preserve_updateTop
  intro f hf
  refine ⟨⟨?_, hf.2.1, ?_⟩, rfl⟩
  · rcases hf.1 with h | ⟨d, r, _⟩
    · exact .inl h
    · exact .inr ⟨d, r, .inl (next.resolve_left (· d))⟩
  split
  · simp
  exact List.forall_mem_append.mpr ⟨hf.2.2, by simp [localJob]⟩
end

-- Follow StateT composition. Unfold an action only when it has no
-- preservation lemma. Unproved control and scheduling facts stay as goals.
open Lean Elab Tactic Meta in
local elab "protect_step" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if target.isForall then
    let body := target.getForallBody.headBeta
    unless body.isAppOf ``Keeps || body.isAppOf ``Cut.good do failure
    replaceMainGoal [(← g.intro1P).2]
    return
  let_expr Keeps _ _ m := target | failure
  let m := m.headBeta
  if m.isLet || m.getAppFn.isLet then
    replaceMainGoal [← g.change (mkApp target.appFn! (← zetaReduce m))]
    return
  let some head := m.getAppFn.constName? | failure
  let rule? := if head == ``Bind.bind then
      let x := m.getAppArgs[4]!
      if x.isAppOf ``throw then some ``Keeps.dead
      else if x.isAppOf ``get then some ``Keeps.onState
      else if x.isConstOf ``top then some ``Keeps.onFrame
      else if x.isAppOf ``closureTarget then some `SomeLang.Runtime.Assertion.Suffix.Keeps.onClosure
      else if x.isAppOf ``freshFrame then some `SomeLang.Runtime.Assertion.Suffix.Keeps.onFresh
      else some ``Keeps.bind'
    else if head == ``Pure.pure then some ``Keeps.pure'
    else if head == ``throw then some ``Keeps.throw'
    else if head == ``get then some ``Keeps.get'
    else if head == ``modify then some ``Keeps.modify'
    else if head == ``List.mapM then some ``Keeps.map
    else if head == ``List.foldlM then some ``Keeps.fold
    else if head == ``List.filterM then some ``Keeps.filter
    else none
  if let some rule := rule? then
    replaceMainGoal (← g.apply (mkConst rule))
    return
  if head == ``ForIn.forIn then
    return ← evalTactic (← `(tactic|
      first | apply Keeps.forList | apply Keeps.forArray | apply Keeps.forSet | apply Keeps.forRange))
  if head == ``ite || head == ``dite || (← isMatcher head) then
    return ← evalTactic (← `(tactic| split))
  let rule := `SomeLang.Runtime.Assertion.Suffix ++ Name.mkSimple ("preserve_" ++ head.getString!)
  if (← getEnv).contains rule then
    replaceMainGoal (← g.apply (mkConst rule))
    return
  if head == ``materialize || head == ``materializeFields || head == ``transport then failure
  let some expanded ← unfoldDefinition? m (ignoreTransparency := true) | failure
  replaceMainGoal [← g.change (mkApp target.appFn! expanded)]

local macro "protect_all" : tactic => `(tactic|
  repeat' first | protect_step | assumption | trivial)

variable {c : Cut}

-- Heap operations can affect values, permissions and allocation identities.
-- They do not need data invariants to preserve control flow.
theorem preserve_cell (i) : Keeps c (cell i) := by protect_all
theorem preserve_updateCell (i f) : Keeps c (updateCell i f) := by protect_all
theorem preserve_top : Keeps c top := by protect_all
theorem preserve_take (i) : Keeps c (take i) := by protect_all
theorem preserve_releaseAllocation (i) : Keeps c (releaseAllocation i) := by protect_all
theorem preserve_freshLocals (body allocation) : Keeps c (freshLocals body allocation) := by protect_all
theorem preserve_newCell (a ty live) : Keeps c (newCell a ty live) := by protect_all
theorem preserve_newAllocation : Keeps c newAllocation := by protect_all
theorem preserve_newRoot (ty live) : Keeps c (newRoot ty live) := by protect_all
theorem preserve_read (i) : Keeps c (Runtime.read i) := by protect_all
theorem preserve_put (i v) : Keeps c (put i v) := by protect_all
theorem preserve_localCell (i) : Keeps c (localCell i) := by protect_all
theorem preserve_bodyAt (i) : Keeps c (bodyAt i) := by protect_all
theorem preserve_releaseCell (i) : Keeps c (releaseCell i) := by protect_all
theorem preserve_liftFault (e : Except Fault α) : Keeps c (liftFault e) := by protect_all
theorem preserve_footprint (kind roots) : Keeps c (footprint kind roots) := by protect_all
theorem preserve_checkAccess (i write auth) : Keeps c (checkAccess i write auth) := by protect_all
theorem preserve_checkRelocation (roots auth) : Keeps c (checkRelocation roots auth) := by protect_all
theorem preserve_validateReference (r) : Keeps c (validateReference r) := by protect_all
theorem preserve_checkSelection (kind anchors src) :
    Keeps c (checkSelection kind anchors src) := by protect_all
theorem preserve_copyReference (r) : Keeps c (copyReference r) := by protect_all
theorem preserve_endHolder (r) : Keeps c (endHolder r) := by protect_all
theorem preserve_borrow (src mode) : Keeps c (borrow src mode) := by protect_all
theorem preserve_shrink (auth access addresses) : Keeps c (shrink auth access addresses) := by
  protect_all
theorem preserve_extend (i auth) : Keeps c (extend i auth) := by protect_all
theorem preserve_checkCleanup (roots auth) : Keeps c (checkCleanup roots auth) := by protect_all
theorem preserve_layoutAt (ty) : Keeps c (layoutAt ty) := by protect_all
theorem preserve_install (dst value) : Keeps c (install dst value) := by protect_all
theorem preserve_buildValue (a ty tag fields) : Keeps c (buildValue a ty tag fields) := by protect_all
theorem preserve_newBacking (t) : Keeps c (newBacking t) := by protect_all
theorem preserve_materialize (a v) : Keeps c (materialize a v) := by
  induction v using Value.rec
      (motive_2 := fun fields => ∀ a, Keeps c (materializeFields a fields)) generalizing a <;>
    simp only [materialize, materializeFields] <;> protect_all <;>
    with_reducible apply_assumption only [*]

theorem preserve_literal (x) : Keeps c (literal x) := by protect_all
theorem preserve_operand (x) : Keeps c (operand x) := by protect_all
theorem preserve_scalar (x) : Keeps c (scalar x) := by protect_all
theorem preserve_transport (copy a n value) : Keeps c (transport copy a n value) := by
  induction n generalizing value with
  | zero => rw [transport]; protect_all
  | succ n ih =>
    cases value <;> simp only [transport] <;> protect_all <;> apply ih

theorem preserve_takeOperand (arg a) : Keeps c (takeOperand arg a) := by protect_all
theorem preserve_moveValue (src dst) : Keeps c (moveValue src dst) := by protect_all
theorem preserve_copyValue (src dst) : Keeps c (copyValue src dst) := by protect_all
theorem preserve_sequenceAt (p) : Keeps c (sequenceAt p) := by protect_all
theorem preserve_resolve (p) : Keeps c (resolve p) := by protect_all
theorem preserve_vacateTuple (p) : Keeps c (vacateTuple p) := by protect_all
theorem preserve_construct (dst tag args) : Keeps c (construct dst tag args) := by protect_all
theorem preserve_parameters (f) : Keeps c (parameters f) := by protect_all
theorem preserve_installParameters (f args) : Keeps c (installParameters f args) := by protect_all
theorem preserve_cleanupOrder (roots rev) : Keeps c (cleanupOrder roots rev) := by protect_all
theorem preserve_releaseFrame (f) : Keeps c (releaseFrame f) := by protect_all

theorem Keeps.onFresh {k : Frame → Eval α} {body : Nat} {r : Resume} {a : Option Nat}
    (safe : body ≠ c.body) (ok : c.resume r)
    (rest : ∀ f, c.fresh f → Keeps c (k f)) : Keeps c (freshFrame body r a >>= k) := by
  simp only [freshFrame, bind_assoc, pure_bind]
  apply Keeps.bind' (preserve_freshLocals _ _)
  intro locals
  apply Keeps.bind'
  · protect_all
  intro id
  apply Keeps.bind' (preserve_bodyAt _)
  intro b
  apply rest
  exact ⟨safe, ok, by simp⟩

-- Track the jobs, including the continuation of a suspended destructor.
theorem preserve_queueRoots (roots auth rev tail) (safe : ∀ i ∈ tail, localJob i) :
    Keeps c (queueRoots roots auth rev tail) := by
  protect_all
  all_goals exact List.forall_mem_append.mpr ⟨by simp [localJob], safe⟩

theorem preserve_scheduleCleanup (roots tail) (safe : ∀ i ∈ tail, localJob i) :
    Keeps c (scheduleCleanup roots tail) := by protect_all
theorem preserve_prepareDestination (p) : Keeps c (prepareDestination p) := by
  protect_all
  all_goals simp

theorem preserve_dropLocation (p) : Keeps c (dropLocation p) := by
  protect_all
  all_goals simp

theorem preserve_store (i arg) : Keeps c (store i arg) := by
  protect_all
  all_goals simp [localJob]

open Extensions (hooks) in
theorem preserve_release (k id) : Keeps c (hooks.release k id) := by
  change Keeps c (Extensions.release k id)
  protect_all

theorem preserve_components (id auth) : Keeps c (components Extensions.hooks id auth) := by
  protect_all
  all_goals simp [localJob]

theorem lookup_post [BEq α] {k : α} {xs : List (α × β)} {v : β} {post : β → Prop}
    (found : xs.lookup k = some v) (safe : ∀ e ∈ xs, post e.2) : post v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.lookup] at found
    split at found
    · cases found
      exact safe x (.head _)
    · exact ih found (List.forall_mem_cons.mp safe).2

theorem Cut.good.destructor {s : State} {t : Ty} {i : Nat} (ok : c.good s)
    (found : s.program.destructors.lookup t = some i) : i ≠ c.body :=
  lookup_post (post := fun x => x ≠ c.body) found ok.1.1

theorem preserve_visit (id auth) : Keeps c (visit id auth) := by
  protect_all
  all_goals first
    | solve_by_elim [Cut.good.destructor]
    | simp [localJob]

theorem preserve_finish (id) : Keeps c (finish id) := by protect_all
theorem preserve_runWork : Keeps c (runWork Extensions.hooks) := by
  unfold runWork
  apply Keeps.onFrame
  intro f hf
  cases jobs : f.work with
  | nil => exact Keeps.throw' _
  | cons job rest =>
    have ok := hf.2.2
    rw [jobs, List.forall_mem_cons] at ok
    dsimp only
    apply Keeps.bind'
    · apply preserve_updateTop
      exact fun _ h => ⟨⟨h.1, h.2.1, ok.2⟩, rfl⟩
    intro u
    have localOnly := ok.1
    cases job <;> first | contradiction | protect_all

theorem preserve_flush : Keeps c (flush Extensions.hooks) := by protect_all
theorem preserve_operation (op) : Keeps c (operation Extensions.hooks op) := by
  cases op <;> simp only [operation,destination?] <;> protect_all
  all_goals try simp [localJob]
  all_goals intro f hf; exact ⟨hf.1, hf.2.1, List.forall_mem_append.mpr ⟨hf.2.2, by simp [localJob]⟩⟩

-- Call targets must come from the actual table used by the runtime.
theorem Keeps.onClosure {k : Nat → Eval α} {id : Nat} {targets : List Nat}
    (rest : ∀ body ∈ targets, Keeps c (k body)) :
    Keeps c (closureTarget id targets >>= k) := by
  simp only [closureTarget, bind_assoc]
  apply Keeps.bind' (preserve_read _)
  intro v
  split
  · rw [bind_assoc]
    apply Keeps.bind' (preserve_cell _)
    intro x
    rw [bind_assoc]
    apply Keeps.bind' (preserve_layoutAt _)
    intro layout
    split
    · split
      · split
        · rw [pure_bind]
          apply rest
          apply List.mem_of_getElem?
          assumption
        · exact Keeps.dead
      · rw [bind_assoc]; exact Keeps.dead
    · exact Keeps.dead
  · exact Keeps.dead

theorem preserve_startCall (body args dst next) (callee : body ≠ c.body)
    (ret : c.dest next) : Keeps c (startCall body args dst next) := by
  protect_all

theorem preserve_callClosure (p targets args dst next)
    (callee : c.body ∉ targets) (ret : c.dest next) :
    Keeps c (callClosure p targets args dst next) := by
  protect_all
  all_goals rintro eq; subst_vars; contradiction

variable {a : Site}

-- A return can pop one frame. Before the pop, cleanup may push more
-- frames. Keep the distance bound until the pop commits.
def Returns (c : Cut) (m : Eval α) : Prop :=
  ∀ ⦃s : State⦄, c.good s → ∀ ⦃x t⦄, m s = .ok (x,t) → (Cut.mk c.toSite 0).good t

theorem Returns.bind' {m : Eval α} {k : α → Eval β} (op : Keeps c m)
    (rest : ∀ x, Returns c (k x)) : Returns c (m >>= k) := by
  intro s hs v t h
  exact onBind h fun x _ first last => rest x (op hs first) last

theorem Returns.ofKeeps {m : Eval α} (op : Keeps c m) : Returns c m := by
  intro s hs v t h
  exact (op hs h).lower (Nat.zero_le _)

theorem Returns.onFrame {k : Frame → Eval α}
    (h : ∀ f, localResume f.resume → Returns (Cut.mk a (2 * a.guardDepth f.resume)) (k f)) :
    Keeps (Cut.mk a 0) (top >>= k) := by
  apply Keeps.atTop
  intro s hs f fs stack v t moved
  have ok := hs.2.1
  rw [stack, Site.stack] at ok
  apply h f ok.1.2.1 _ moved
  refine ⟨hs.1, ?_, hs.2.2⟩
  change a.stack (2 * a.guardDepth f.resume) s.stack
  rw [stack, Site.stack]
  refine ⟨⟨?_, ok.1.2⟩, ok.2.lower ?_⟩
  · rcases ok.1.1 with e | ⟨_, d, tail⟩
    · exact .inl e
    · exact .inr ⟨by change a.guardDepth _ = 0 at d; simp [d], d, tail⟩
  · have small : a.guardDepth f.resume ≤ 1 := by
      cases f.resume <;> simp [Site.guardDepth] <;> split <;> decide
    dsimp
    omega

theorem pop_good {s : State} (hs : c.good s) {f : Frame} {t}
    (moved : popFrame s = .ok (f,t)) : (Cut.mk c.toSite (c.depth - 1)).good t := by
  change Except.bind (top s) _ = _ at moved
  rw [readTop] at moved
  cases stack : s.stack with
  | nil => rw [stack] at moved; contradiction
  | cons f fs =>
    rw [stack] at moved
    cases moved
    have ok := hs.2.1
    rw [stack, Site.stack] at ok
    refine ⟨hs.1, ?_, hs.2.2⟩
    change c.stack _ s.stack.tail
    rw [stack]
    exact ok.2.lower (Nat.le_max_left _ _)

theorem Returns.pop {k : Frame → Eval α}
    (rest : ∀ f, Keeps (Cut.mk c.toSite (c.depth - 1)) (k f)) :
    Returns c (popFrame >>= k) := by
  intro s hs v t h
  exact onBind h fun x _ first last => Returns.ofKeeps (rest x) (pop_good hs first) last

theorem preserve_popFrame : Keeps (Cut.mk a 0) popFrame := by
  intro s hs v t moved
  exact pop_good hs moved

theorem preserve_snapshot (consume depth id) : Keeps c (Foreign.snapshot consume depth id) := by
  induction depth generalizing id with
  | zero => rw [Foreign.snapshot]; protect_all
  | succ n ih => rw [Foreign.snapshot]; protect_all <;> apply ih

theorem preserve_resume (f ret) : Keeps (Cut.mk a 0) (Foreign.resume f ret) := by
  protect_all
  all_goals exact fun _ h => ⟨h, rfl⟩

theorem preserve_checkOwnerReturn (id) : Keeps c (Extensions.hooks.checkOwnerReturn id) := by
  change Keeps c (Extensions.checkOwnerReturn id)
  protect_all

theorem preserve_returnFrame : Keeps (Cut.mk a 0) (returnFrame Extensions.hooks) := by
  unfold returnFrame
  apply Returns.onFrame
  intro f ok
  cases res : f.resume <;> rw [res] at ok <;> try contradiction
  case caller dst next =>
    have dest : (Cut.mk a (2 * a.guardDepth (.caller dst next) - 1)).dest next := by
      simp [Cut.dest, Site.guardDepth]
      split <;> omega
    dsimp only
    repeat' first
      | with_reducible apply Returns.pop
      | with_reducible apply Returns.bind'
      | protect_step
      | assumption
      | trivial
      | with_reducible intro x
      | split
      | apply Returns.ofKeeps
    all_goals try simp [localJob]
  all_goals apply Returns.ofKeeps; dsimp only; protect_all
  all_goals try simp [localJob]

theorem preserve_input (kind id) : Keeps c (Foreign.input kind id) := by protect_all
theorem preserve_outputScalar (ty v) : Keeps c (Foreign.outputScalar ty v) := by protect_all

theorem preserve_storeObject (replace depth id v) : Keeps c (Foreign.storeObject replace depth id v) := by
  induction depth generalizing id v with
  | zero => rw [Foreign.storeObject]; protect_all
  | succ n ih => rw [Foreign.storeObject]; protect_all <;> apply ih

private theorem excludes_target {d : Foreign} {id body : Nat} {targets : List Nat}
    (safe : ∀ entry ∈ d.callbacks, c.body ∉ entry.2)
    (found : d.callbacks.lookup id = some targets) (inside : body ∈ targets) : body ≠ c.body := by
  intro eq
  exact lookup_post (post := fun xs => c.body ∉ xs) found safe (eq ▸ inside)

theorem preserve_execute (decl : Foreign) (safe : ∀ entry ∈ decl.callbacks, c.body ∉ entry.2)
    (after : c.dest 1) :
    Keeps c (Foreign.execute decl) := by
  protect_all
  all_goals solve_by_elim [excludes_target]

theorem preserve_intrinsic (op args dst next)
    (allowed : c.term (.call (.intrinsic op) args dst next)) :
    Keeps c (intrinsic Extensions.hooks op args dst next) := by
  cases op <;> try contradiction
  case abort => simp only [intrinsic]; protect_all
  case len =>
    obtain ⟨size, next⟩ := allowed
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp size
    simp only [intrinsic]
    protect_all
    all_goals simp [localJob]

theorem preserve_terminator (term) (allowed : c.term term) :
    Returns c (terminator Extensions.hooks term) := by
  cases term <;> try contradiction
  case ret =>
    intro s hs v t moved
    exact preserve_returnFrame (hs.lower (Nat.zero_le _)) moved
  all_goals apply Returns.ofKeeps
  case branch =>
    obtain ⟨yes, no⟩ := allowed
    simp only [terminator]
    protect_all
  case switchTag p table =>
    simp only [terminator]
    protect_all
    rename_i h
    exact lookup_post (post := c.dest) h allowed
  case call target args dst next =>
    cases target <;> try contradiction
    case direct => exact preserve_startCall _ _ _ _ allowed.1 allowed.2
    case callable => exact preserve_callClosure _ _ _ _ _ allowed.1 allowed.2
    case intrinsic => simp only [terminator]; protect_all
  case external => exact preserve_execute _ allowed.1 allowed.2
  all_goals simp only [terminator]; protect_all

-- Instantiate the minimum distance for the body that owns this terminator.
theorem Cut.good.current {s : State} {term} (good : (Cut.mk a 0).good s)
    (found : s.currentTerm? = some term) :
    ∃ d, (Cut.mk a d).good s ∧ (Cut.mk a d).term term := by
  simp [State.currentTerm?, State.block?] at found
  obtain ⟨block, atBlock, ending⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨f, front, atBody⟩ := Option.bind_eq_some_iff.mp atBlock
  obtain ⟨_, _, atBody⟩ := Option.bind_eq_some_iff.mp atBody
  obtain ⟨_, code, slot⟩ := Option.bind_eq_some_iff.mp atBody
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ending
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.mp code
  obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.mp slot
  obtain ⟨fs, stack⟩ := List.head?_eq_some_iff.mp front
  cases eq
  have pos := good.2.1
  rw [stack, Site.stack] at pos
  have ok := good.1.2 _ i _ k
  split at ok
  · rename_i eq
    have loc := pos.1.1.resolve_left (· eq)
    exact ⟨0, good, (ok (loc.2.2.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1)).1⟩
  · rename_i ne
    refine ⟨1, ⟨good.1, ?_, good.2.2⟩, ok⟩
    rw [stack, Site.stack]
    exact ⟨⟨Or.inl ne, pos.1.2⟩, pos.2⟩

-- Keep the state read by get until we know which body owns the edge.
def At (a : Site) (s : State) (m : Eval α) : Prop :=
  ∀ ⦃v t⦄, m s = .ok (v,t) → (Cut.mk a 0).good t

theorem Keeps.atGet {k : State → Eval α}
    (h : ∀ s, (Cut.mk a 0).good s → At a s (k s)) :
    Keeps (Cut.mk a 0) (get >>= k) := by
  intro s hs v t moved
  exact h s hs moved

theorem At.ofKeeps {s : State} {m : Eval α} (hs : (Cut.mk a 0).good s)
    (h : Keeps (Cut.mk a 0) m) : At a s m := fun _ _ moved => h hs moved

theorem At.terminator {s : State} {term : Term} {k : Unit → Eval α}
    (hs : (Cut.mk a 0).good s) (atTerm : s.currentTerm? = some term)
    (rest : ∀ u, Keeps (Cut.mk a 0) (k u)) :
    At a s (Runtime.terminator Extensions.hooks term >>= k) := by
  intro v t moved
  obtain ⟨d, active, ok⟩ := hs.current atTerm
  exact onBind moved fun x _ first last => rest x (preserve_terminator term ok active first) last

theorem preserve_transition : Keeps (Cut.mk a 0) (transition Extensions.hooks) := by
  repeat' first
    | with_reducible apply Keeps.atGet; intro s hs; try split
    | with_reducible apply At.terminator
    | with_reducible apply At.ofKeeps
    | protect_step
    | assumption
    | trivial

theorem Cut.good.quiet {s : State} (good : c.good s) :
    event c.body c.site s none = .other := by
  unfold event observe
  cases stack : s.stack with
  | nil => rfl
  | cons f fs =>
    by_cases eq : f.body = c.body
    · simp only [eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases point : s.currentOp? with
      | none => rfl
      | some op =>
        have st := good.2.1
        rw [stack, Site.stack] at st
        have position := (st.1.1.resolve_left (· eq)).2.2
        simp [State.currentOp?, State.block?, State.point, Frame.point, stack, eq] at point
        obtain ⟨block, atBlock, found⟩ := Option.bind_eq_some_iff.mp point
        obtain ⟨_, _, atBody⟩ := Option.bind_eq_some_iff.mp atBlock
        obtain ⟨b, code, slot⟩ := Option.bind_eq_some_iff.mp atBody
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp slot
        obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp found
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp code
        have safe := good.1.2 _ hi _ hk
        rw [ite_eq_left rfl] at safe
        have ge := position.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
        have ok := (safe ge).2 _ hn (position.imp_right And.right)
        cases eventOp : s.program.bodies[c.body].blocks[f.block].ops[f.operation] <;> try rfl
        all_goals rw [eventOp] at ok; simp [Cut.silent] at ok; simp [ok]
    · simp [eq]

theorem Cut.good.idle {s : State} (good : c.good s) :
    Extensions.hooks.schedule none s = .ok ((),s) := by
  have dispatch := s.extra.dispatch_alone s.stack good.2.2.1 good.2.2.2
  simp [Extensions.hooks, Extensions.schedule, bind, StateT.bind, StateT.get, get,
    getThe, MonadStateOf.get, Except.bind, pure, Except.pure, dispatch, liftFault]
  split <;> rfl

theorem Cut.good.next {s t : State} (good : (Cut.mk a 0).good s) (move : step s = .running t) :
    (Cut.mk a 0).good t := by
  simp only [step] at move
  split at move <;> try contradiction
  rename_i after ran
  have preserved := preserve_transition good ran
  split at move <;> try contradiction
  rw [preserved.idle] at move
  cases move
  exact preserved

/-- A valid cut proves that the selected site cannot run again. -/
theorem Cut.good.terminal {s : State} (h : (Cut.mk a 0).good s) :
    Region a.body a.site s (fun _ => False) := by
  apply Region.ofInvariant (Cut.mk a 0).good h
  intro u good
  exact RegionStep.sole good.2.2.1 good.quiet fun _ step => .inl (good.next step)

instance (c : Cut) (n : Nat) : Decidable (c.dest n) := by unfold Cut.dest; infer_instance
instance (r : Resume) : Decidable (localResume r) := by
  cases r <;> simp only [localResume] <;> infer_instance
instance (x : Work) : Decidable (localJob x) := by
  cases x <;> simp only [localJob] <;> infer_instance
instance (c : Cut) (f : Frame) : Decidable (c.frame f) := by
  unfold Cut.frame; infer_instance
instance decStack (a : Site) (d : Nat) (fs : List Frame) : Decidable (a.stack d fs) :=
  match fs with
  | [] => isTrue True.intro
  | f :: fs =>
    letI := decStack a (max (d - 1) (a.guardDepth f.resume)) fs
    inferInstanceAs (Decidable
      ((Cut.mk a d).frame f ∧ a.stack (max (d - 1) (a.guardDepth f.resume)) fs))
instance (c : Cut) (op : Op) : Decidable (c.silent op) := by
  cases op <;> simp only [Cut.silent] <;> infer_instance
instance (c : Cut) (term : Term) : Decidable (c.term term) := by
  cases term
  case call target args dst next =>
    cases target
    case intrinsic op => cases op <;> simp only [Cut.term] <;> infer_instance
    all_goals simp only [Cut.term]; infer_instance
  all_goals simp only [Cut.term]; infer_instance
instance (c : Site) (p : Program) : Decidable (c.program p) := by
  unfold Site.program; infer_instance
instance (c : Cut) (s : State) : Decidable (c.good s) := by
  unfold Cut.good; infer_instance

-- A control-flow branch may skip the whole assertion block. Check the
-- same invariant on entry to any later block and after the result itself.
private def check (block offset : Nat) : CheckRegion := fun body site callee s =>
  let pt := s.point
  callee == body &&
    ((pt.block == block && pt.operation == offset) || (pt.operation == 0 && block < pt.block)) &&
    decide ((Cut.mk ⟨body, site, block, offset⟩ 0).good s)

private theorem sound (block offset : Nat) : TerminalSummary (check block offset) := by
  constructor
  intro body site callee s ok
  have good : (Cut.mk ⟨body, site, block, offset⟩ 0).good s :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact good.terminal

def location? (p : Program) (body site : Nat) : Option Site :=
  p.bodies[body]?.bind fun b =>
    b.blocks.zipIdx.findSome? fun (block, k) =>
      block.ops.zipIdx.findSome? fun
        | (.proofAssert id _, n) => if id == site then some ⟨body, site, k, n + 1⟩ else none
        | _ => none

/-- The source program proposes a cut. Its position carries no proof.
The terminal rule checks the actual program, stack and dispatch state. -/
def rule (p : Program) : Rule := fun body site =>
  match location? p body site with
  | some a => Rule.ofTerminal (sound a.block a.offset) none body site
  | none => .none body site

end SomeLang.Runtime.Assertion.Suffix
