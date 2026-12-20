import Std

/-!
Binary floating point on raw words. A finite input has the exact magnitude
`significand * 2^exponent`. Arithmetic keeps the exact ratio until the last
rounding operation. No host floating-point primitive enters a proof.
-/

namespace SomeLang

inductive FloatTy where
  | f32 | f64
  deriving Repr, BEq, DecidableEq, Inhabited

namespace FloatTy

def width : FloatTy → Nat
  | .f32 => 32
  | .f64 => 64

def fractionBits : FloatTy → Nat
  | .f32 => 23
  | .f64 => 52

def bias : FloatTy → Nat
  | .f32 => 127
  | .f64 => 1023

def signBit (t : FloatTy) := 2 ^ (t.width - 1)
def implicitBit (t : FloatTy) := 2 ^ t.fractionBits
def quietBit (t : FloatTy) := t.implicitBit / 2
def infinity (t : FloatTy) := t.signBit - t.implicitBit
def nan (t : FloatTy) := t.infinity + t.quietBit

def negative (t : FloatTy) (x : Nat) : Bool := x ≥ t.signBit
def magnitude (t : FloatTy) (x : Nat) := x % t.signBit
def isNaN (t : FloatTy) (x : Nat) : Bool := t.magnitude x > t.infinity
def isInf (t : FloatTy) (x : Nat) : Bool := t.magnitude x == t.infinity
def isZero (t : FloatTy) (x : Nat) : Bool := t.magnitude x == 0

def signed (t : FloatTy) (neg : Bool) (mag : Nat) : Nat :=
  if neg then t.signBit + mag else mag

def neg (t : FloatTy) (x : Nat) := t.signed (!t.negative x) (t.magnitude x)

def significand (t : FloatTy) (x : Nat) : Nat :=
  let mag := t.magnitude x
  if mag < t.implicitBit then mag else t.implicitBit + mag % t.implicitBit

def exponent (t : FloatTy) (x : Nat) : Int :=
  (max 1 (t.magnitude x / t.implicitBit) : Nat) - (t.bias : Int) - t.fractionBits

/-- Round an exact nonnegative ratio to the nearest integer. At a tie
choose the even endpoint. The denominator is positive for finite inputs. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if d < twice ∨ (d = twice ∧ q % 2 = 1) then q + 1 else q

/-- For a nonzero ratio, the difference of the two integer logarithms
is either the desired exponent or one larger. -/
def ratioExponent (n d : Nat) : Int :=
  let k : Int := (n.log2 : Int) - d.log2
  if n <<< (-k).toNat < d <<< k.toNat then k - 1 else k

/-- Round `n / d * 2^e` at the destination precision. The minimum normal
exponent fixes the spacing for subnormals. A carry into the exponent field
naturally handles the largest subnormal and a full significand. -/
def round (t : FloatTy) (negative : Bool) (n d : Nat) (e : Int) : Nat :=
  if n = 0 then t.signed negative 0
  else
    let exp := max (1 - (t.bias : Int)) (ratioExponent n d + e)
    let shift := e - exp + t.fractionBits
    let m := roundEven (n <<< shift.toNat) (d <<< (-shift).toNat)
    let field := (exp + t.bias - 1).toNat
    t.signed negative (min t.infinity (field * t.implicitBit + m))

def ofInt (t : FloatTy) (x : Int) : Nat := t.round (x < 0) x.natAbs 1 0

/-- Truncate toward zero. The destination integer type checks its own range. -/
def trunc? (t : FloatTy) (x : Nat) : Option Int :=
  if t.magnitude x ≥ t.infinity then none
  else
    let e := t.exponent x
    let n := (t.significand x <<< e.toNat) >>> (-e).toNat
    some (if t.negative x then -(n : Int) else n)

/-- Preserve every bit on an identity cast. A format change quiets a NaN
and keeps the most significant payload bits that fit. -/
def cast (t dst : FloatTy) (x : Nat) : Nat :=
  if t == dst then x
  else if t.isNaN x then
    let payload := (t.magnitude x % t.implicitBit) * dst.implicitBit / t.implicitBit
    dst.signed (t.negative x) (dst.infinity + (payload ||| dst.quietBit))
  else if t.isInf x then dst.signed (t.negative x) dst.infinity
  else dst.round (t.negative x) (t.significand x) 1 (t.exponent x)

/-- NaNs are unordered. Both signs of zero compare equal. -/
def compare? (t : FloatTy) (x y : Nat) : Option Ordering :=
  if t.isNaN x || t.isNaN y then none
  else if t.isZero x && t.isZero y then some .eq
  else if t.negative x then some (if t.negative y then compare y x else .lt)
  else some (if t.negative y then .gt else compare x y)

-- Choose the first signaling input before a quiet NaN. Arithmetic makes
-- the selected NaN quiet. Invalid operations with no NaN input use t.nan.
def propagated (t : FloatTy) (x y : Nat) : Option Nat :=
  if t.isNaN x && t.magnitude x < t.nan then some (x + t.quietBit)
  else if t.isNaN y && t.magnitude y < t.nan then some (y + t.quietBit)
  else if t.isNaN x then some x
  else if t.isNaN y then some y
  else none

def scaled (t : FloatTy) (x : Nat) (base : Int) : Int :=
  let m := t.significand x <<< (t.exponent x - base).toNat
  if t.negative x then -(m : Int) else m

def add (t : FloatTy) (x y : Nat) (subtract : Bool := false) : Nat :=
  if let some v := t.propagated x y then v
  else
    let y := if subtract then t.neg y else y
    if t.isInf x then
      if t.isInf y && t.negative x != t.negative y then t.nan else x
    else if t.isInf y then y
    else
      let e := min (t.exponent x) (t.exponent y)
      let s := t.scaled x e + t.scaled y e
      let negative := s < 0 || (s == 0 && t.negative x && t.negative y)
      t.round negative s.natAbs 1 e

def mul (t : FloatTy) (x y : Nat) : Nat :=
  if let some v := t.propagated x y then v
  else
    let negative := t.negative x != t.negative y
    if t.isInf x || t.isInf y then
      if t.isZero x || t.isZero y then t.nan else t.signed negative t.infinity
    else t.round negative (t.significand x * t.significand y) 1 (t.exponent x + t.exponent y)

def div (t : FloatTy) (x y : Nat) : Nat :=
  if let some v := t.propagated x y then v
  else
    let negative := t.negative x != t.negative y
    if (t.isZero x && t.isZero y) || (t.isInf x && t.isInf y) then t.nan
    else if t.isInf x || t.isZero y then t.signed negative t.infinity
    else if t.isZero x || t.isInf y then t.signed negative 0
    else t.round negative (t.significand x) (t.significand y) (t.exponent x - t.exponent y)

end SomeLang.FloatTy
