import SomeLang.Numeric

/-!
Member positions follow the concrete layout. A projection identifies one
position even while that field is vacant. Only an enum has a variant tag.
-/

namespace SomeLang

namespace Layout

/-- Member types in storage order for the selected shape. -/
def members : Layout → Option Nat → Option (List Ty)
  | .tuple fields, none => some fields
  | .record _ fields, none => some (fields.map Prod.snd)
  | .enumTy _ variants, some tag => variants.lookup tag
  | .callable environments, some tag => environments[tag]?
  | .inlineArray elem length, none => some (List.replicate length elem)
  | _, _ => none

/-- Check an array length before expanding a type supplied by the caller. -/
def checkedMembers (layout : Layout) (tag : Option Nat) (arity : Nat) : Option (List Ty) :=
  match layout with
  | .inlineArray _ n => if arity = n then layout.members tag else none
  | _ => layout.members tag

/-- Static layout lookup. The machine separately checks the active enum tag. -/
def project : Layout → Projection → Option (Nat × Ty)
  | .tuple fields, .tupleField i => do
    return (i, ← fields[i]?)
  | .record _ fields, .field id => do
    let i := fields.findIdx (fun field => field.1 == id)
    return (i, (← fields[i]?).2)
  | .enumTy _ variants, .variantPayload tag i => do
    let fields ← variants.lookup tag
    return (i, ← fields[i]?)
  | .callable environments, .variantPayload tag i => do
    let fields ← environments[tag]?
    return (i, ← fields[i]?)
  | _, _ => none

/-- Dynamic indices and private iteration cursors share one bounds check. -/
def locate (layout : Layout) (proj : Projection) (index : Nat → Except Fault Int) :
    Except Fault (Nat × Ty) :=
  match layout, proj with
  | .inlineArray elem n, .index slot
  | .inlineArray elem n, .indexCursor slot => do
    let i ← index slot
    if 0 ≤ i ∧ i < n then return (i.toNat, elem)
    else throw (.abort .boundsFailure)
  | _, _ =>
    match layout.project proj with
    | some field => .ok field
    | none => .error .invalidProjection

end Layout

namespace Fields

def length : Fields → Nat
  | .nil => 0
  | .vacant rest | .present _ rest => rest.length + 1

/-- An absent position and a present but vacant slot have distinct results. -/
def get? : Fields → Nat → Option (Option Value)
  | .nil, _ => none
  | .vacant _, 0 => some none
  | .present v _, 0 => some (some v)
  | .vacant rest, i + 1 | .present _ rest, i + 1 => rest.get? i

def cons : Option Value → Fields → Fields
  | none, rest => .vacant rest
  | some v, rest => .present v rest

/-- Replace one slot without changing the number or order of fields. -/
def set : Fields → Nat → Option Value → Fields
  | .nil, _, _ => .nil
  | .vacant rest, 0, v | .present _ rest, 0, v => cons v rest
  | .vacant rest, i + 1, v => .vacant (rest.set i v)
  | .present x rest, i + 1, v => .present x (rest.set i v)

def append : Fields → Value → Fields
  | .nil, v => .present v .nil
  | .vacant rest, v => .vacant (rest.append v)
  | .present x rest, v => .present x (rest.append v)

/-- Remove a position and shift its successors. A missing index changes nothing. -/
def removeAt : Fields → Nat → Fields
  | .nil, _ => .nil
  | .vacant rest, 0 | .present _ rest, 0 => rest
  | .vacant rest, i + 1 => .vacant (rest.removeAt i)
  | .present x rest, i + 1 => .present x (rest.removeAt i)

def empty : Nat → Fields
  | 0 => .nil
  | n + 1 => .vacant (empty n)

def ofList (values : List Value) : Fields := values.foldr present .nil

def bytes (xs : List UInt8) : Fields :=
  .ofList (xs.map fun b => .int .u8 b.toNat)

def take? : Fields → Nat → Option Fields
  | _, 0 => some .nil
  | .nil, _ + 1 => none
  | .vacant rest, n + 1 => (rest.take? n).map vacant
  | .present v rest, n + 1 => (rest.take? n).map (present v)

/-- Copy a half-open range. Reject an out-of-bounds start even for an empty range. -/
def extract : Fields → Nat → Nat → Option Fields
  | fs, 0, n => fs.take? n
  | .nil, _ + 1, _ => none
  | .vacant rest, i + 1, n | .present _ rest, i + 1, n => rest.extract i n

/-- Restore a borrowed range in place. Reject an overrun before committing
any change. Reuse the suffix that follows the updated cells. -/
def replaceRange : Fields → Nat → Fields → Option Fields
  | fs, 0, .nil => some fs
  | .nil, _, _ => none
  | .vacant rest, i + 1, values => (rest.replaceRange i values).map vacant
  | .present v rest, i + 1, values => (rest.replaceRange i values).map (present v)
  | .vacant rest, 0, .vacant values | .present _ rest, 0, .vacant values =>
    (rest.replaceRange 0 values).map vacant
  | .vacant rest, 0, .present v values | .present _ rest, 0, .present v values =>
    (rest.replaceRange 0 values).map (present v)

def allVacant : Fields → Bool
  | .nil => true
  | .vacant rest => rest.allVacant
  | .present .. => false

end Fields

/-- A read-only byte slice for a function argument or a string literal. -/
def Value.bytes (xs : List UInt8) : Value := .frozenSlice (.int .u8) (.bytes xs)

mutual
  /-- Check the shape and initialization of every nested aggregate.
  Only machine slots may contain vacancies or frame-relative references. -/
  def Value.matchesLayout : Value → List Layout → Bool → Bool
    | .aggregate id tag fields, layouts, allowVacant =>
      match layouts[id]?.bind (·.checkedMembers tag fields.length) with
      | some tys => fields.matchesLayout tys layouts allowVacant
      | none => false
    | .borrowed .., _, internal => internal
    | .frozen value, layouts, allowVacant | .unique value, layouts, allowVacant =>
      !value.ty.isRef && !value.ty.isInternal && value.matchesLayout layouts allowVacant
    | .frozenSlice elem fields, layouts, allowVacant | .uniqueSlice elem fields, layouts, allowVacant =>
      !elem.isRef && !elem.isInternal &&
        fields.matchesLayout (List.replicate fields.length elem) layouts allowVacant
    | .buffer elem fields, layouts, allowVacant =>
      !elem.isRef && !elem.isInternal &&
        fields.matchesLayout (List.replicate fields.length elem) layouts allowVacant
    | .array elem capacity fields, layouts, allowVacant =>
      !elem.isRef && !elem.isInternal && fields.length ≤ capacity && capacity < 2^64 &&
        fields.matchesLayout (List.replicate fields.length elem) layouts allowVacant
    | .boxed target fields, layouts, allowVacant =>
      !target.isRef && !target.isInternal && fields.matchesLayout [target] layouts allowVacant
    | _, _, _ => true

  def Fields.matchesLayout : Fields → List Ty → List Layout → Bool → Bool
    | .nil, [], _, _ => true
    | .vacant rest, _ :: tys, layouts, allowVacant =>
      allowVacant && rest.matchesLayout tys layouts allowVacant
    | .present v rest, ty :: tys, layouts, allowVacant =>
      decide (v.ty = ty) && v.matchesLayout layouts allowVacant &&
        rest.matchesLayout tys layouts allowVacant
    | _, _, _, _ => false
end

/-- Only byte strings can supply a shared view directly from a MIR constant. -/
def Value.literalShape : Value → Bool
  | .int .. | .float .. | .bool _ | .unit => true
  | v@(.frozenSlice (.int .u8) _) => v.matchesLayout [] false
  | _ => false

end SomeLang
