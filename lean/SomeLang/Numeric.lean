import SomeLang.Mir

/-!
Integer operations use mathematical values. Only bitwise operations and
representation changes need a bit vector. The machine checks the range of
arguments and constants before passing them to this module.
-/

namespace SomeLang

namespace IntTy

/-- Width in bits. All supported targets use a 64-bit `usize`. -/
def width : IntTy → Nat
  | .i8  | .u8  => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 | .usize => 64

def signed : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 | .usize => false

def minValue (t : IntTy) : Int :=
  if t.signed then -(2 ^ (t.width - 1)) else 0

def maxValue (t : IntTy) : Int :=
  if t.signed then 2 ^ (t.width - 1) - 1 else 2 ^ t.width - 1

def inRange (t : IntTy) (x : Int) : Prop :=
  t.minValue ≤ x ∧ x ≤ t.maxValue

instance (t : IntTy) (x : Int) : Decidable (t.inRange x) := by
  unfold inRange
  infer_instance

-- Expand a concrete range into linear inequalities without splitting symbolic tags.
@[simp] theorem inRange_i8 (x : Int) : i8.inRange x ↔ -128 ≤ x ∧ x ≤ 127 := Iff.rfl
@[simp] theorem inRange_i16 (x : Int) : i16.inRange x ↔ -32768 ≤ x ∧ x ≤ 32767 := Iff.rfl
@[simp] theorem inRange_i32 (x : Int) :
    i32.inRange x ↔ -2147483648 ≤ x ∧ x ≤ 2147483647 := Iff.rfl
@[simp] theorem inRange_i64 (x : Int) :
    i64.inRange x ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := Iff.rfl
@[simp] theorem inRange_u8 (x : Int) : u8.inRange x ↔ 0 ≤ x ∧ x ≤ 255 := Iff.rfl
@[simp] theorem inRange_u16 (x : Int) : u16.inRange x ↔ 0 ≤ x ∧ x ≤ 65535 := Iff.rfl
@[simp] theorem inRange_u32 (x : Int) : u32.inRange x ↔ 0 ≤ x ∧ x ≤ 4294967295 := Iff.rfl
@[simp] theorem inRange_u64 (x : Int) :
    u64.inRange x ↔ 0 ≤ x ∧ x ≤ 18446744073709551615 := Iff.rfl
@[simp] theorem inRange_usize (x : Int) :
    usize.inRange x ↔ 0 ≤ x ∧ x ≤ 18446744073709551615 := Iff.rfl

/-- Interpret a word of the declared width with the target signedness. -/
def decode (t : IntTy) (word : BitVec t.width) : Int :=
  if t.signed then word.toInt else word.toNat

def fromBits (t : IntTy) (bits : Nat) : Int :=
  t.decode (BitVec.ofNat t.width bits)

def toBits (t : IntTy) (x : Int) : Nat :=
  (BitVec.ofInt t.width x).toNat

end IntTy

def NumTy.width : NumTy → Nat
  | .int t => t.width
  | .float t => t.width

/-- Store a floating word in the destination format. -/
def FloatTy.toBits (t : FloatTy) (bits : Nat) : Nat := bits % 2 ^ t.width

mutual
  /-- Host values and constants must fit their source type. -/
  def Value.valid : Value → Prop
    | .int ty n => ty.inRange n
    | .float ty bits => bits < 2 ^ ty.width
    | .bool _ | .unit | .borrowed .. => True
    | .frozen value | .unique value => value.valid
    | .aggregate _ _ fields | .frozenSlice _ fields
    | .uniqueSlice _ fields | .buffer _ fields
    | .array _ _ fields | .boxed _ fields => fields.valid

  def Fields.valid : Fields → Prop
    | .nil => True
    | .vacant rest => rest.valid
    | .present value rest => value.valid ∧ rest.valid
end

mutual
  @[instance_reducible] def Value.decValid : (v : Value) → Decidable v.valid
    | .int ty n => inferInstanceAs (Decidable (ty.inRange n))
    | .float ty bits => inferInstanceAs (Decidable (bits < 2 ^ ty.width))
    | .bool _ | .unit | .borrowed .. => isTrue True.intro
    | .frozen value | .unique value => value.decValid
    | .aggregate _ _ fields | .frozenSlice _ fields
    | .uniqueSlice _ fields | .buffer _ fields
    | .array _ _ fields | .boxed _ fields => fields.decValid

  @[instance_reducible] def Fields.decValid : (fields : Fields) → Decidable fields.valid
    | .nil => isTrue True.intro
    | .vacant rest => rest.decValid
    | .present value rest => @instDecidableAnd _ _ value.decValid rest.decValid
end

attribute [instance] Value.decValid Fields.decValid

namespace Numeric

/-- Only the bits of the specified format are observable. -/
def floating (t : FloatTy) (bits : Nat) : Value := .float t (t.toBits bits)

def reinterpret (width bits : Nat) (target : NumTy) : Except Fault Value :=
  if width = target.width then
    .ok (match target with
      | .int t => .int t (t.fromBits bits)
      | .float t => floating t bits)
  else .error .typeMismatch

/-- Reinterpret the bits when the source and target have equal widths. -/
def bitCast (v : Value) (target : NumTy) : Except Fault Value :=
  match v with
  | .int t x => reinterpret t.width (t.toBits x) target
  | .float t x => reinterpret t.width x target
  | _ => .error .typeMismatch

/-- On a write, the Rust machine retags same-width integer literals. -/
def adapt (dest : Ty) (v : Value) : Value :=
  match dest, v with
  | .int target, .int t x =>
    if t = target then v
    else if t.width = target.width then .int target (target.fromBits (t.toBits x))
    else v
  | _, _ => v

/-- Checked arithmetic and conversions use distinct abort categories. -/
def checked (t : IntTy) (x : Int) (reason := AbortReason.arithmeticOverflow) :
    Except Fault Value :=
  if t.inRange x then .ok (.int t x) else .error (.abort reason)

def convert : Value → NumTy → Except Fault Value
  | .int _ x, .int t => checked t x .conversionFailure
  | .int _ x, .float t => .ok (floating t (t.ofInt x))
  | .float src x, .float t => .ok (floating t (src.cast t x))
  | .float src x, .int t =>
    match src.trunc? x with
    | some n => checked t n .conversionFailure
    | none => .error (.abort .conversionFailure)
  | _, _ => .error .typeMismatch

def unary : UnaryOp → Value → Except Fault Value
  | .not, .bool b => .ok (.bool (!b))
  | .plus, .int t x => .ok (.int t x)
  | .plus, .float t x => .ok (.float t x)
  | .neg, .float t x => .ok (floating t (t.neg x))
  | .neg, .int t x => if t.signed then checked t (-x) else .error .typeMismatch
  | .bitNot, .int t x => .ok (.int t (t.decode (~~~BitVec.ofInt t.width x)))
  | _, _ => .error .typeMismatch

-- Both division and remainder trap on signed MIN and -1.
def divide (f : Int → Int → Int) (t : IntTy) (x y : Int) : Except Fault Value :=
  if y = 0 then .error (.abort .divisionByZero)
  else if t.signed ∧ x = t.minValue ∧ y = -1 then .error (.abort .arithmeticOverflow)
  else checked t (f x y)

def shift (f : Int → Nat → Int) (t : IntTy) (x y : Int) : Except Fault Value :=
  if 0 ≤ y ∧ y < t.width then checked t (f x y.toNat)
  else .error (.abort .invalidShift)

/-- Integer division truncates toward zero. Signed right shifts round down. -/
def binaryInt (op : BinaryOp) (t : IntTy) (x y : Int) : Except Fault Value :=
  match op with
  | .add => checked t (x + y)
  | .sub => checked t (x - y)
  | .mul => checked t (x * y)
  | .div => divide Int.tdiv t x y
  | .remainder => divide Int.tmod t x y
  | .bitAnd => .ok (.int t (t.decode (BitVec.ofInt t.width x &&& BitVec.ofInt t.width y)))
  | .bitXor => .ok (.int t (t.decode (BitVec.ofInt t.width x ^^^ BitVec.ofInt t.width y)))
  | .bitOr => .ok (.int t (t.decode (BitVec.ofInt t.width x ||| BitVec.ofInt t.width y)))
  | .shl => shift (· <<< ·) t x y
  | .shr => shift (· >>> ·) t x y
  | .eq => .ok (.bool (decide (x = y)))
  | .ne => .ok (.bool (decide (x ≠ y)))
  | .lt => .ok (.bool (decide (x < y)))
  | .le => .ok (.bool (decide (x ≤ y)))
  | .gt => .ok (.bool (decide (x > y)))
  | .ge => .ok (.bool (decide (x ≥ y)))

def binaryFloat (op : BinaryOp) (t : FloatTy) (x y : Nat) : Except Fault Value :=
  match op with
  | .add => .ok (floating t (t.add x y))
  | .sub => .ok (floating t (t.add x y true))
  | .mul => .ok (floating t (t.mul x y))
  | .div => .ok (floating t (t.div x y))
  | .eq => .ok (.bool (t.compare? x y == some .eq))
  | .ne => .ok (.bool (t.compare? x y != some .eq))
  | .lt => .ok (.bool (t.compare? x y == some .lt))
  | .le => .ok (.bool ((t.compare? x y).any (· != .gt)))
  | .gt => .ok (.bool (t.compare? x y == some .gt))
  | .ge => .ok (.bool ((t.compare? x y).any (· != .lt)))
  | _ => .error .typeMismatch

/-- MIR lowers Boolean equality to a branch and negation. -/
def binary (op : BinaryOp) : Value → Value → Except Fault Value
  | .int t x, .int u y => if t = u then binaryInt op t x y else .error .typeMismatch
  | .float t x, .float u y => if t = u then binaryFloat op t x y else .error .typeMismatch
  | _, _ => .error .typeMismatch

end Numeric

end SomeLang
