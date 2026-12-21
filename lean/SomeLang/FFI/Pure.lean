import SomeLang.FFI.Basic

/-!
Adapt an ordinary Lean value or curried function to a total, deterministic
foreign call. Each Lean type fixes a single ABI type. Use a `Shadow` directly
for writable buffers, callbacks, floating-point bit patterns or partial calls.
-/

namespace SomeLang.FFI

/-- An opaque C handle carries an identity. Zero denotes the null handle. -/
structure Handle where
  id : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Some-lang targets use a 64-bit `usize`. Lean's native `USize` depends on the host. -/
structure Size where
  value : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

instance {n : Nat} : OfNat Size n where
  ofNat := ⟨UInt64.ofNat n⟩

class PureScalar (α : Type) where
  kind : Scalar
  decode : Data → Option α
  encode : α → Data

@[instance_reducible]
private def integer (ty : IntTy) (ofInt : Int → α) (toInt : α → Int) : PureScalar α where
  kind := .int ty
  decode
    | .int n => if ty.inRange n then some (ofInt n) else none
    | _ => none
  encode a := .int (toInt a)

@[instance_reducible]
private def unsigned (ty : IntTy) (ofNat : Nat → α) (toNat : α → Nat) : PureScalar α :=
  integer ty (fun n => ofNat n.toNat) (fun a => toNat a)

instance : PureScalar Int8 := integer .i8 Int8.ofInt Int8.toInt
instance : PureScalar Int16 := integer .i16 Int16.ofInt Int16.toInt
instance : PureScalar Int32 := integer .i32 Int32.ofInt Int32.toInt
instance : PureScalar Int64 := integer .i64 Int64.ofInt Int64.toInt
instance : PureScalar UInt8 := unsigned .u8 UInt8.ofNat UInt8.toNat
instance : PureScalar UInt16 := unsigned .u16 UInt16.ofNat UInt16.toNat
instance : PureScalar UInt32 := unsigned .u32 UInt32.ofNat UInt32.toNat
instance : PureScalar UInt64 := unsigned .u64 UInt64.ofNat UInt64.toNat
instance : PureScalar Size :=
  unsigned .usize (fun n => ⟨UInt64.ofNat n⟩) (·.value.toNat)

instance : PureScalar Bool where
  kind := .bool
  decode
    | .bool b => some b
    | _ => none
  encode := .bool

instance : PureScalar Handle where
  kind := .handle
  decode
    | .handle id => some ⟨id⟩
    | _ => none
  encode a := .handle a.id

class PureArgument (α : Type) where
  param : Param
  decode : Data → Option α

instance [s : PureScalar α] : PureArgument α where
  param := .scalar s.kind
  decode := s.decode

instance : PureArgument (List UInt8) where
  param := .bytes false
  decode
    | .bytes data => some data
    | _ => none

/-- Each arrow consumes one ABI argument. A scalar or `Unit` ends the signature. -/
class PureFunction (α : Type) where
  params : List Param
  result : Scalar
  apply : α → List Data → Option Data

@[instance_reducible]
private def returns (kind : Scalar) (encode : α → Data) : PureFunction α where
  params := []
  result := kind
  apply a
    | [] => some (encode a)
    | _ => none

instance [s : PureScalar α] : PureFunction α := returns s.kind s.encode
instance : PureFunction Unit := returns .unit (fun _ => .unit)

instance [arg : PureArgument α] [rest : PureFunction β] : PureFunction (α → β) where
  params := arg.param :: rest.params
  result := rest.result
  apply f
    | [] => none
    | x :: xs => (arg.decode x).bind fun a => rest.apply (f a) xs

/-- The host checks the inferred parameter list and result against the C declaration. -/
def pureShadow {α : Type} [abi : PureFunction α] (f : α) : Shadow abi.params abi.result where
  run input _ :=
    match abi.apply f input.args with
    | some result => .ret result
    | none => .invalid

section

private def millis (n : UInt32) : UInt64 := n.toUInt64 * 1000

example : Shadow [.scalar (.int .u32)] (.int .u64) := pureShadow millis
example (sample : Sample) :
    (pureShadow millis).run { args := [.int 3] } sample = .ret (.int 3000) := rfl
example (sample : Sample) :
    (pureShadow millis).run { args := [.int (-1)] } sample = .invalid := rfl
example (sample : Sample) :
    (pureShadow (fun (n : Int8) (bytes : List UInt8) => n < 0 && !bytes.isEmpty)).run
      { args := [.int (-128), .bytes [255]] } sample = .ret (.bool true) := rfl
example : Shadow [.scalar .handle, .scalar .bool] .unit :=
  pureShadow (fun (_ : Handle) (_ : Bool) => ())
example : Shadow [] (.int .usize) := pureShadow (1 : Size)
example (sample : Sample) :
    (pureShadow (fun x : Size => x)).run { args := [.int 4294967296] } sample =
      .ret (.int 4294967296) := rfl

end

end SomeLang.FFI
