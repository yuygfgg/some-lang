import SomeLang.Aggregate
import SomeLang.Runtime.IR

/-! Inputs shared by direct execution and step-by-step comparison. -/

namespace SomeLang.Compiler

private def hexBits (ty : FloatTy) (s : String) : Except String Nat := do
  unless 0 < s.length && 4 * s.length ≤ ty.width && s.toList.all Char.isHexDigit do
    throw s!"expected a hexadecimal word of at most {ty.width} bits"
  return s.toList.foldl (fun n c =>
    let d := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    n * 16 + d) 0

-- Parse a decimal as an exact fraction. A binary32 input must undergo one
-- rounding step even when the nearest binary64 is a binary32 midpoint.
private def floatBits (ty : FloatTy) (arg : String) : Except String Nat := do
  let text := arg.toLower
  if let some s := text.dropPrefix? "0x" then return ← hexBits ty s.toString
  let negative := text.startsWith "-"
  let unsigned := if negative || text.startsWith "+" then (text.drop 1).toString else text
  if unsigned == "inf" then return ty.signed negative ty.infinity
  if unsigned == "nan" then return ty.signed negative ty.nan
  let invalid := s!"expected a floating-point value, got {arg}"
  let (mantissa, exp) ← match unsigned.splitOn "e" with
    | [m] => pure (m, (0 : Int))
    | [m, e] => do
      let exponent := if e.startsWith "+" then (e.drop 1).toString.toNat?.map Int.ofNat else e.toInt?
      let some k := exponent | throw invalid
      pure (m, k)
    | _ => throw invalid
  let (digits, scale) ← match mantissa.splitOn "." with
    | [n] => pure (n, exp)
    | [a, b] => pure (a ++ b, exp - b.length)
    | _ => throw invalid
  let some n := digits.toNat? | throw invalid
  -- Both formats lie strictly between 10^-400 and 10^400 at finite,
  -- nonzero magnitudes. Avoid materializing a huge power for extreme inputs.
  if n == 0 || scale + digits.length < -400 then return ty.signed negative 0
  if scale > 400 then return ty.signed negative ty.infinity
  return ty.round negative (n * 10 ^ scale.toNat) (10 ^ (-scale).toNat) 0

private def scalar (ty : Ty) (arg : String) : Except String Value := do
  match ty with
  | .int t =>
    let some n := arg.toInt? | throw s!"expected an integer, got {arg}"
    unless t.inRange n do throw s!"{n} is outside [{t.minValue}, {t.maxValue}]"
    return .int t n
  | .float t => return .float t (← floatBits t arg)
  | .bool =>
    unless arg == "true" || arg == "false" do throw "expected true or false"
    return .bool (arg == "true")
  | .unit =>
    unless arg == "()" do throw "expected ()"
    return .unit
  | _ => throw "use a Lean program to supply structured arguments"

private def sequence (element : Ty) (arg : String) : Except String Fields := do
  unless arg.startsWith "[" && arg.endsWith "]" do throw "expected a list such as [1,2,3]"
  let body := ((arg.drop 1).dropEnd 1).trimAscii.toString
  let parts := if body.isEmpty then [] else body.splitOn ","
  return Fields.ofList (← parts.mapM fun s => scalar element s.trimAscii.toString)

private def argument (p : Runtime.Program) (ty : Ty) (arg : String) : Except String Value := do
  match ty with
  | .shared target => return .frozen (← argument p target arg)
  | .exclusive target => return .unique (← argument p target arg)
  | .sharedSlice elem | .exclusiveSlice elem =>
    let fields ← if elem == .int .u8 then pure (Fields.bytes arg.toUTF8.data.toList)
      else sequence elem arg
    return if ty.isExclusive then .uniqueSlice elem fields else .frozenSlice elem fields
  | .boxed elem => return .boxed elem (.present (← scalar elem arg) .nil)
  | .array elem =>
    let fields ← sequence elem arg
    return .array elem fields.length fields
  | .aggregate id =>
    let some (.inlineArray elem n) := p.layouts[id]?
      | throw "use a Lean program to supply records, tuples and enum values"
    let fields ← sequence elem arg
    unless fields.length == n do throw s!"expected {n} elements, got {fields.length}"
    return .aggregate id none fields
  | _ => scalar ty arg

/-- Parse function arguments from left to right in parameter order. -/
def parseArgs (p : Runtime.Program) (args : List String) : Except String (List Value) := do
  let some body := p.bodies[p.entry]? | throw "missing function entry"
  let params := body.locals.filter (·.role.isParameter)
  unless params.length == args.length do
    throw s!"expected {params.length} arguments, got {args.length}"
  (params.zip args).mapM fun (param, arg) => argument p param.ty arg

end SomeLang.Compiler
