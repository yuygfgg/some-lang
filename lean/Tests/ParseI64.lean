import SomeLang.Runtime

/-!
Check exact signed boundaries, syntax failures, reference release, and
the concrete Result and ParseError variants supplied by the compiler.
-/

namespace SomeLang.Tests.ParseI64

open SomeLang.ParseI64

private def ascii (s : String) : List UInt8 := s.toList.map fun c => .ofNat c.toNat

example : parse (ascii "-9223372036854775808") = some (-9223372036854775808) := by rfl
example : parse (ascii "+9223372036854775807") = some 9223372036854775807 := by rfl
example : parse (ascii "-9223372036854775809") = none := by rfl
example : parse (ascii "9223372036854775808") = none := by rfl
example : parse (ascii "99999999999999999999999999999999") = none := by rfl
example : parse (ascii "-0") = some 0 := by rfl
example : parse (ascii "+000000000000000000000000000000042") = some 42 := by rfl
example : parse [] = none := by rfl
example : parse (ascii "-") = none := by rfl
example : parse (ascii "+") = none := by rfl
example : parse (ascii "++2") = none := by rfl
example : parse (ascii " -1") = none := by rfl
example : parse (ascii "2\n") = none := by rfl
example : parse (ascii "0x10") = none := by rfl
example : parse (ascii "1_2") = none := by rfl
example : parse [49, 0, 50] = none := by rfl
example : parse [255, 49] = none := by rfl

-- Deliberately place the error variant first. Tags need not match positions.
private def layouts : List Layout := [
  .enumTy 17 [(35, [.aggregate 1]), (34, [.int .i64])],
  .enumTy 18 [(36, [])]]
private def ok (x : Int) := Value.aggregate 0 (some 34) (.ofList [.int .i64 x])
private def invalid := Value.aggregate 0 (some 35) (.ofList [.aggregate 1 (some 36) .nil])
private def text (s : String) := Value.bytes (ascii s)

private def parsed (body : Body) : Program where
  bodies := [body]
  entry := 0
  layouts := layouts
  tags := { (default : Runtime.Tags) with resultOk := 34, resultErr := 35, parseInvalid := 36 }

private def direct (arg : Operand) : Program := parsed {
  locals := [⟨.sharedSlice (.int .u8), .parameter⟩, ⟨.aggregate 0, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1], .call (.intrinsic .parseI64) [arg] 1 1⟩, ⟨[], .ret⟩]
}

private def program := direct (.local 0)

#guard execute program [text "-42"] 3 == .stopped (.returned (ok (-42)))
#guard execute program [text ""] 3 == .stopped (.returned invalid)
#guard execute program [text "9223372036854775808"] 3 == .stopped (.returned invalid)
#guard execute (direct (.constant (text "+012"))) [text "bad"] 3 == .stopped (.returned (ok 12))

-- The runtime verifies the declared variant identities before encoding a result.
#guard execute { program with tags := { program.tags with parseInvalid := 37 } } [text "x"] 3 ==
  .stopped (.failed ⟨0, 0, 1⟩ .invalidLayout)

private def sliceBody : Body where
  locals := [⟨.array (.int .u8), .parameter⟩, ⟨.sharedSlice (.int .u8), .temporary⟩,
    ⟨.int .usize, .temporary⟩, ⟨.int .usize, .temporary⟩, ⟨.aggregate 0, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [⟨[.storageLive 1, .storageLive 2, .storageLive 3, .storageLive 4,
    .constant (.int .usize 1) 2, .constant (.int .usize 4) 3,
    .borrowShared ⟨0, [.subslice (some 2) (some 3)]⟩ 1], .call (.intrinsic .parseI64) [.local 1] 4 1⟩,
    ⟨[.drop 0 .explicitDrop], .ret⟩]

private def vector (s : String) := Value.array (.int .u8) 8 (.bytes (ascii s))

-- Dropping the owner after the call tests that the parser released the view.
#guard execute (parsed sliceBody) [vector "a-17z"] 10 == .stopped (.returned (ok (-17)))
#guard execute (parsed sliceBody) [vector "a1+7z"] 10 == .stopped (.returned invalid)
#guard execute (parsed sliceBody) [vector "123"] 10 ==
  .stopped (.failed ⟨0, 0, 6⟩ (.abort .boundsFailure))

example : decode (.present (.int .u8 120) (.vacant .nil)) = .error .moved := by rfl
example : decode (.present (.int .u8 256) .nil) = .error .typeMismatch := by rfl
example : decode (.present (.int .i64 49) .nil) = .error .typeMismatch := by rfl

end SomeLang.Tests.ParseI64
