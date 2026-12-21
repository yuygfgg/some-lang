import SomeLang.Runtime.Assertion.Local.Access

/-! Exact runtime reads, writes and borrows for isolated scalar cells. -/
namespace SomeLang.Runtime.Assertion.Local

def slot (allocation : Nat) (ty : Ty) (v : Option Value) : Cell :=
  ⟨allocation, ty, true, v.map Datum.scalar⟩

variable {c : Scope} {b pc i a : Nat} {ty : Ty} {x : Value} {v : Option Value}
  {xs : List Cell} {ws : List Work}

theorem head (c : Scope) (b pc : Nat) (xs : List Cell) (ws : List Work) :
    top (c.state b pc xs ws) =
      .ok ({ c.frame with block := b, operation := pc, work := ws }, c.state b pc xs ws) := rfl

theorem lookup {value : Cell} (h : xs[i]? = some value) :
    cell (c.base + i) (c.state b pc xs ws) = .ok (value, c.state b pc xs ws) := by
  simp only [cell, bind_eval, get_eval, Scope.lookup h, pure_eval]

theorem replace {value : Cell} (h : xs[i]? = some value) (f : Cell → Cell) :
    updateCell (c.base + i) f (c.state b pc xs ws) =
      .ok ((), c.state b pc (xs.set i (f value)) ws) := by
  simp only [updateCell, bind_eval, lookup h, modify_eval]
  rw [Scope.write h]

theorem plain (h : xs[i]? = some (slot a ty v)) : Plain (c.state b pc xs ws) (c.base + i) := by
  refine ⟨_, Scope.lookup h, ?_⟩
  cases v <;> simp [slot]

theorem free (ok : c.Safe) (hi : i < c.width) : Free (c.state b pc xs ws) (c.base + i) :=
  fun g mem => ok.disjoint g mem i hi

theorem local_id (ok : c.Safe) (hi : i < c.width) :
    localCell i (c.state b pc xs ws) = .ok (c.base + i, c.state b pc xs ws) := by
  simp only [localCell, bind_eval, head, ok.locals _ hi, pure_eval]

def location (c : Scope) (i : Nat) : Location :=
  { cell := c.base + i, temporary := (c.code.locals[i]?.getD default).role == .temporary }

theorem resolve_id (ok : c.Safe) (hi : i < c.width) :
    resolve {base := i} (c.state b pc xs ws) = .ok (location c i, c.state b pc xs ws) := by
  have found : bodyAt c.frame.body (c.state b pc xs ws) = .ok (c.code, c.state b pc xs ws) := by
    simp only [bodyAt, bind_eval, get_eval, show (c.state b pc xs ws).program = c.initial.program from rfl,
      ok.found, pure_eval]
  have decl := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi ok.declared)
  simp only [resolve, bind_eval, head, found, decl, location, local_id ok hi]
  rfl

theorem read_value (h : xs[i]? = some (slot a ty (some x))) :
    Runtime.read (c.base + i) (c.state b pc xs ws) = .ok (.scalar x, c.state b pc xs ws) := by
  simp only [Runtime.read, bind_eval, lookup h]
  rfl

theorem read_local (ok : c.Safe) (hi : i < c.width) (h : xs[i]? = some (slot a ty (some x))) :
    scalar (.local i) (c.state b pc xs ws) = .ok (x, c.state b pc xs ws) := by
  have allowed := access (plain h) (free (b := b) (pc := pc) (ws := ws) ok hi)
    (by have := Scope.large (b := b) (pc := pc) (xs := xs) (ws := ws) ok; omega) false
  simp only [scalar, operand, bind_eval, local_id ok hi, allowed, read_value h, pure_eval]

theorem take_value (h : xs[i]? = some (slot a ty (some x))) :
    Runtime.take (c.base + i) (c.state b pc xs ws) =
      .ok (.scalar x, c.state b pc (xs.set i (slot a ty none)) ws) := by
  simp only [Runtime.take, bind_eval, read_value h, replace h, pure_eval]
  rfl

theorem install_value (ok : c.Safe) (hi : i < c.width)
    (h : xs[i]? = some (slot a ty none)) (tmp : Bool)
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x) :
    install { cell := c.base + i, temporary := tmp } (.scalar x) (c.state b pc xs ws) =
      .ok ((), c.state b pc (xs.set i (slot a ty (some x))) ws) := by
  have allowed := access (plain h) (free (b := b) (pc := pc) (ws := ws) ok hi)
    (by have := Scope.large (b := b) (pc := pc) (xs := xs) (ws := ws) ok; omega) true
  have putValue : put (c.base + i) (.scalar x) (c.state b pc xs ws) =
      .ok ((), c.state b pc (xs.set i (slot a ty (some x))) ws) := by
    simp [put, bind_eval, lookup h, get_eval, show (c.state b pc xs ws).program = c.initial.program from rfl,
      replace h, slot, simple, fits]
  simp only [install, Location.requireWritable, bind_eval, Bool.false_eq_true, ↓reduceIte,
    pure_eval, Option.isSome_none, allowed, putValue]
  rfl

theorem move_operand (ok : c.Safe) (hi : i < c.width) (h : xs[i]? = some (slot a ty (some x)))
    (simple : Scope.scalarType ty) (dst : Nat) :
    takeOperand (.local i) dst (c.state b pc xs ws) =
      .ok (.scalar x, c.state b pc (xs.set i (slot a ty none)) ws) := by
  have rel := Local.relocate (plain h) (free (b := b) (pc := pc) (ws := ws) ok hi)
    (by have := Scope.large (b := b) (pc := pc) (xs := xs) (ws := ws) ok; omega)
  have regular : (c.state b pc xs ws).isDropReceiver (c.base + i) = false := by
    simp [State.isDropReceiver, show (c.state b pc xs ws).program = c.initial.program from rfl,
      Scope.lookup h, slot, ok.plain ty simple]
  simp [takeOperand, bind_eval, local_id ok hi, lookup h, slot, takeForMove, get_eval, pure_eval,
    Location.requireWritable, regular, rel, take_value h, relocateValue, transport]

theorem copy_of (ok : c.Safe) (hi : i < c.width) (h : xs[i]? = some (slot a ty (some x)))
    {j owner : Nat} (hj : j < c.width) (dst : xs[j]? = some (slot owner ty none))
    (simple : c.initial.program.resource? ty = none) (fits : Numeric.adapt ty x = x) :
    copyValue (location c i) (location c j) (c.state b pc xs ws) =
      .ok ((), c.state b pc (xs.set j (slot owner ty (some x))) ws) := by
  have allowed := access (plain h) (free (b := b) (pc := pc) (ws := ws) ok hi)
    (by have := Scope.large (b := b) (pc := pc) (xs := xs) (ws := ws) ok; omega) false
  simp only [copyValue, location, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_eval,
    allowed, read_value h, lookup dst, get_eval, transport, pure_eval,
    install_value ok hj dst _ simple fits]

theorem no_old (h : xs[i]? = some (slot a ty none)) :
    prepareDestination (location c i) (c.state b pc xs ws) = .ok (false, c.state b pc xs ws) := by
  simp [prepareDestination, location, bind_eval, lookup h, slot, pure_eval]

end SomeLang.Runtime.Assertion.Local
