import SomeLang.Runtime.Assertion.Local.Step

/-! Segment constructors for the ordinary scalar MIR instructions. -/
namespace SomeLang.Runtime.Assertion.Local
open Extensions (hooks)

variable {c : Scope} {b pc i j k a u v : Nat} {ty : Ty} {x y z : Value}
  {xs ys : List Cell} {reason : CleanupReason}

theorem copy (ok : c.Safe)
    (code : opAt c b pc = some (.copy {base := i} {base := j}))
    (hi : i < c.width) (hj : j < c.width)
    (src : xs[i]? = some (slot a ty (some x))) (dst : xs[j]? = some (slot u ty none))
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x) :
    Timed (c.state b pc xs) (c.state b (pc + 1) (xs.set j (slot u ty (some x)))) 1 := by
  apply immediate ok code rfl
  simp only [operation, destination?, bind_eval, resolve_id ok hi, resolve_id ok hj, no_old dst,
    Bool.false_eq_true, ↓reduceIte, copy_of ok hi src hj dst simple fits, head, List.isEmpty_nil]
  rfl

theorem constant (ok : c.Safe)
    (code : opAt c b pc = some (.constant x {base := i}))
    (hi : i < c.width) (dst : xs[i]? = some (slot a ty none))
    (lit : literal x (c.state b pc xs) = .ok (.scalar x, c.state b pc xs))
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x) :
    Timed (c.state b pc xs) (c.state b (pc + 1) (xs.set i (slot a ty (some x)))) 1 := by
  apply immediate ok code rfl
  simp only [operation, destination?, bind_eval, resolve_id ok hi, no_old dst, Bool.false_eq_true, ↓reduceIte, lit, List.isEmpty_nil]
  simp only [location, ↓reduceIte, install_value ok hi dst _ simple fits, head, List.isEmpty_nil]
  rfl

theorem binary {bin : BinaryOp} {srcTy : Ty} (ok : c.Safe)
    (code : opAt c b pc = some (.binary bin (.local i) (.local j) {base := k}))
    (hi : i < c.width) (hj : j < c.width) (hk : k < c.width)
    (lhs : xs[i]? = some (slot a srcTy (some x))) (rhs : xs[j]? = some (slot u srcTy (some y)))
    (dst : xs[k]? = some (slot v ty none)) (result : Numeric.binary bin x y = .ok z)
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty z = z) :
    Timed (c.state b pc xs) (c.state b (pc + 1) (xs.set k (slot v ty (some z)))) 1 := by
  apply immediate ok code rfl
  simp only [operation, destination?, bind_eval, resolve_id ok hk, no_old dst, Bool.false_eq_true, ↓reduceIte,
    read_local ok hi lhs, read_local ok hj rhs, result, liftFault, pure_eval, List.isEmpty_nil]
  simp only [location, ↓reduceIte, install_value ok hk dst _ simple fits, head, List.isEmpty_nil]
  rfl

theorem drop_empty (ok : c.Safe)
    (code : opAt c b pc = some (.drop {base := i} reason)) (hi : i < c.width)
    (dst : xs[i]? = some (slot a ty none)) :
    Timed (c.state b pc xs) (c.state b (pc + 1) xs) 1 := by
  apply immediate ok code rfl
  simp only [operation, destination?, bind_eval, resolve_id ok hi, dropLocation, location, Location.requireWritable,
    lookup dst, slot, Bool.false_eq_true, ↓reduceIte, pure_eval, Option.map_none, Option.isSome_none,
    Bool.and_false, head, List.isEmpty_nil]
  rfl

theorem go {target : Nat} (ok : c.Safe)
    (code : termAt c b pc = some (.goto target)) :
    Timed (c.state b pc xs) (c.state target 0 xs) 1 :=
  jumpTo ok code rfl

theorem branch {yes no : Nat} {test : Bool} (ok : c.Safe)
    (code : termAt c b pc = some (.branch (.local i) yes no))
    (hi : i < c.width) (value : xs[i]? = some (slot a .bool (some (.bool test)))) :
    Timed (c.state b pc xs) (c.state (if test then yes else no) 0 xs) 1 := by
  apply jumpTo ok code
  simp only [terminator, condition, bind_eval, read_local ok hi value, pure_eval]
  cases test <;> rfl

private theorem oneRoot (ok : c.Safe) (hi : i < c.width)
    (src : xs[i]? = some (slot a ty (some x))) (rev : Bool) (tail : List Work) :
    queueRoots [c.base + i] [] rev tail (c.state b pc xs) =
      .ok ((), c.state b pc xs (.visit (c.base + i) [] :: tail)) := by
  have valid : ∀ j ∈ [i], j < c.width ∧ ∃ a t v, xs[j]? = some (slot a t v) := by
    simp only [List.forall_mem_singleton]
    exact ⟨hi, a, ty, _, src⟩
  have queued := queue (b := b) (pc := pc) ok valid (by simpa using (show 1 ≤ c.width by omega))
    (by omega) rev tail
  simpa [addresses, active, src, slot] using queued

theorem drop (ok : c.Safe)
    (code : opAt c b pc = some (.drop {base := i} reason)) (hi : i < c.width)
    (room : 2 ≤ c.width) (src : xs[i]? = some (slot a ty (some x)))
    (scalar : Scope.scalarType ty := by rfl) :
    Timed (c.state b pc xs) (c.state b (pc + 1) (xs.set i (slot a ty none))) 1 := by
  refine queued ok code rfl ?_ (Drains.clear ok src scalar (.advance _)) (by omega)
  simp only [operation, destination?, bind_eval, resolve_id ok hi, dropLocation, location,
    Location.requireWritable, Bool.false_eq_true, ↓reduceIte, pure_eval, lookup src, List.isEmpty_nil]
  simp [slot, oneRoot ok hi src, head]
  rfl

theorem store (ok : c.Safe)
    (code : opAt c b pc = some (.store j (.local i)))
    (hi : i < c.width) (hj : j < c.width) (ne : i ≠ j)
    (src : xs[i]? = some (slot a ty (some x))) (dst : xs[j]? = some (slot u ty (some y)))
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x)
    (scalar : Scope.scalarType ty := by rfl) :
    let moved := xs.set i (slot a ty none)
    Timed (c.state b pc xs) (c.state b (pc + 1) (moved.set j (slot u ty (some x)))) 1 := by
  let moved := xs.set i (slot a ty none)
  have old : moved[j]? = some (slot u ty (some y)) := by simp [moved, ne, dst]
  have empty : (moved.set j (slot u ty none))[j]? = some (slot u ty none) := by
    simp [(List.getElem?_eq_some_iff.mp old).choose]
  have drain := Drains.clear (b := b) (pc := pc) ok old scalar (Drains.install ok hj empty simple fits)
  rw [List.set_set] at drain
  refine queued ok code rfl ?_ drain (by omega)
  dsimp only [moved] at old
  simp only [operation, destination?, bind_eval, Runtime.store, local_id ok hj, lookup dst,
    move_operand ok hi src scalar, lookup old]
  simp only [show (slot u ty (some y)).value.isSome = true from rfl, ↓reduceIte,
    scheduleCleanup, oneRoot ok hj old, head]
  rfl

private theorem local_ids (ok : c.Safe) {is : List Nat} (hi : ∀ i ∈ is, i < c.width) :
    is.mapM localCell (c.state b pc xs) = .ok (addresses c is, c.state b pc xs) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp hi
    simp only [List.mapM_cons, bind_eval, local_id ok first, ih rest, pure_eval]
    rfl

def jobs (c : Scope) (xs : List Cell) (is : List Nat) :=
  (addresses c (is.filter (active xs))).reverse.map fun id => Work.visit id []

theorem cleanup_op {is : List Nat} {n : Nat} (ok : c.Safe)
    (code : opAt c b pc = some (.cleanup is reason))
    (valid : ∀ i ∈ is, i < c.width ∧ ∃ a ty v, xs[i]? = some (slot a ty v))
    (fits : is.length ≤ c.width) (pos : 0 < c.width)
    (pending : (jobs c xs is).isEmpty = false)
    (drain : Drains c b pc xs (jobs c xs is ++ [.advance]) n ys) (bound : n ≤ 3 * c.width) :
    Timed (c.state b pc xs) (c.state b (pc + 1) ys) 1 := by
  refine queued ok code rfl ?_ drain bound
  have todo : scheduleCleanup (addresses c is) [] (c.state b pc xs) =
      .ok ((), c.state b pc xs (jobs c xs is)) := by
    simpa only [jobs, ↓reduceIte, List.append_nil, scheduleCleanup] using
      queue (b := b) (pc := pc) ok valid fits pos true []
  simp only [operation, destination?, bind_eval, local_ids ok (fun i h => (valid i h).1), todo,
    head, pending, Bool.false_eq_true, ↓reduceIte]
  rfl

end SomeLang.Runtime.Assertion.Local
