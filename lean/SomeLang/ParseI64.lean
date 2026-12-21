import SomeLang.Aggregate

/-!
Read a signed decimal integer from a byte slice. Invalid text is a normal
Result value. An invalid reference or a missing byte is a machine fault.
-/

namespace SomeLang.ParseI64

def digit (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57

def accumulate (acc : Nat) (b : UInt8) : Nat := 10 * acc + (b.toNat - 48)

/-- Stop at the first non-digit or out-of-range prefix. -/
def scan (limit acc : Nat) (bytes : List UInt8) : Option Nat :=
  if acc ≤ limit then
    match bytes with
    | [] => some acc
    | b :: rest => if digit b then scan limit (accumulate acc b) rest else none
  else none

def signed (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else n

def digits (negative : Bool) (bytes : List UInt8) : Option Int :=
  if bytes.isEmpty then none
  else (scan (if negative then 2^63 else 2^63 - 1) 0 bytes).map (signed negative)

def parse : List UInt8 → Option Int
  | [] => none
  | b :: rest =>
    if b = 43 then digits false rest
    else if b = 45 then digits true rest
    else digits false (b :: rest)

/-- Read the entire view before parsing. Even a byte after a syntax
error must be present and initialized. -/
def decode (fields : Fields) (rev : List UInt8 := []) : Except Fault (List UInt8) :=
  match fields with
  | .nil => .ok rev.reverse
  | .vacant _ => .error .moved
  | .present (.int .u8 n) rest =>
    if IntTy.u8.inRange n then decode rest (UInt8.ofNat n.toNat :: rev) else .error .typeMismatch
  | .present _ _ => .error .typeMismatch

structure Shape where
  result : Nat
  error : Nat
  okTag : Nat
  errTag : Nat
  invalidTag : Nat
  deriving Repr, BEq, DecidableEq

/-- Verify the nominal variant identities supplied by the compiler.
The layout table determines the concrete Result and ParseError indices. -/
def resolve (layouts : List Layout) (dst : Ty) (okTag errTag invalidTag : Nat) :
    Option Shape := do
  let .aggregate result := dst | none
  let .enumTy _ variants ← layouts[result]? | none
  guard (variants.length == 2 && variants.lookup okTag == some [.int .i64])
  let [.aggregate error] ← variants.lookup errTag | none
  let .enumTy _ errors ← layouts[error]? | none
  guard (errors.length == 1 && errors.lookup invalidTag == some [])
  return ⟨result, error, okTag, errTag, invalidTag⟩

def Shape.encode (shape : Shape) : Option Int → Value
  | some n => .aggregate shape.result (some shape.okTag) (.present (.int .i64 n) .nil)
  | none => .aggregate shape.result (some shape.errTag)
    (.present (.aggregate shape.error (some shape.invalidTag) .nil) .nil)

end SomeLang.ParseI64
