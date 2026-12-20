import SomeLang.Machine.State

/-!
Resolve a projected place and rebuild its ancestors after the operation.
The first access to a vacant record, tuple, or array creates its vacant
members. Only a constructor can choose the active variant of an enum.
-/

namespace SomeLang.Machine

abbrev Edit (α : Type) := Ty → Slot → Except Fault (α × Slot)

/-- A vector of 64-bit cell IDs needs fewer than 2^63 bytes. Check this
before materializing a type list from an untrusted array length. -/
private def checkCapacity : Layout → Except Fault Unit
  | .inlineArray _ n => if n < 2^60 then .ok () else .error .capacity
  | _ => .ok ()

def parts (layout : Layout) (id : Nat) : Slot → Except Fault (Option Nat × Fields)
  | .dead => .error .stale
  | .live none => do
    checkCapacity layout
    let some types := layout.members none | throw .moved
    return (none, Fields.empty types.length)
  | .live (some (.aggregate actual tag fields)) =>
    if id = actual then .ok (tag, fields) else .error .invalidLayout
  | _ => .error .invalidProjection

/-- A backing buffer has a runtime length. After opening the slot, it has
the same member semantics as a fixed-length inline array. -/
structure Components where
  layout : Layout
  tag : Option Nat
  fields : Fields
  pack : Fields → Value

def components (layouts : List Layout) (ty : Ty) (s : Slot) : Except Fault Components := do
  match ty with
  | .aggregate id =>
    let some layout := layouts[id]? | throw .invalidLayout
    let (tag, fields) ← parts layout id s
    return ⟨layout, tag, fields, .aggregate id tag⟩
  | .buffer element =>
    let .live (some (.buffer actual fields)) := s | throw .invalidLayout
    if element ≠ actual then throw .typeMismatch
    return ⟨.inlineArray element fields.length, none, fields, .buffer element⟩
  | .array element =>
    let .live (some (.array actual capacity fields)) := s | throw .moved
    if element ≠ actual then throw .typeMismatch
    return ⟨.inlineArray element fields.length, none, fields, .array element capacity⟩
  | .boxed target =>
    let .live (some (.boxed actual fields)) := s | throw .moved
    if target ≠ actual then throw .typeMismatch
    return ⟨.tuple [target], none, fields, .boxed target⟩
  | _ => throw .invalidProjection

def activeTag : Projection → Option Nat → Bool
  | .variantPayload expected _, tag => tag == some expected
  | _, _ => true

abbrev Locator (β : Type) := Layout → Option Nat → β → Except Fault (Nat × Ty)

def byProjection (index : Nat → Except Fault Int) : Locator Projection :=
  fun layout tag proj =>
    if activeTag proj tag then layout.locate proj index else .error .invalidProjection

def byPosition : Locator Nat :=
  fun layout tag i =>
    match layout with
    | .inlineArray elem n =>
      if tag.isNone && i < n then .ok (i, elem) else .error .invalidLayout
    | _ =>
      match (layout.members tag).bind (·[i]?) with
      | some ty => .ok (i, ty)
      | none => .error .invalidLayout

/-- Resolve the path, edit one slot, and rebuild each enclosing aggregate. -/
def walk {α β : Type} (layouts : List Layout) (locate : Locator β) (edit : Edit α) :
    List β → Ty → Slot → Except Fault (α × Slot)
  | [], ty, s => edit ty s
  | proj :: rest, ty, s => do
    let root ← components layouts ty s
    let (i, member) ← locate root.layout root.tag proj
    let some field := root.fields.get? i | throw .invalidLayout
    let (a, .live updated) ← walk layouts locate edit rest member (.live field)
      | throw .invalidLayout
    return (a, .present (root.pack (root.fields.set i updated)))

def project {α : Type} (layouts : List Layout) (index : Nat → Except Fault Int) (edit : Edit α) :=
  walk layouts (byProjection index) edit

/-- A loan stores positions captured before any later change to an index local. -/
def projectAt {α : Type} (layouts : List Layout) (edit : Edit α) :=
  walk layouts byPosition edit

end SomeLang.Machine
