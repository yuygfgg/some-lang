import SomeLang.Machine.Invariant
import SomeLang.Validate

/-!
An error can leave an opted-in target vacant. The obligation follows
the original parameter when the holder moves or reaches its last use.
-/

namespace SomeLang.Tests.Vacancy

private def layouts : List Layout := [
  .enumTy 10 [(8, [.unit]), (9, [.int .i64])],
  .record 11 [(5, .int .i64), (7, .int .i64)]]

private def integer (n : Int) := Value.int .i64 n
private def errorValue (n : Int) := Value.aggregate 0 (some 9) (.ofList [integer n])
private def okValue := Value.aggregate 0 (some 8) (.ofList [.unit])
private def resultDecl := Local.mk (.aggregate 0) .returnValue
private def input := Value.unique (integer 7)
private def marked := LocalRole.vacantParameter 9

private def consume (role : LocalRole) (ok : Bool) : Body where
  locals := [⟨.exclusive (.int .i64), role⟩, resultDecl, ⟨.int .i64, .temporary⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .storageLive 2, .move ⟨0, [.dereference]⟩ 2,
    .drop 0 .lastUse,
    if ok then .construct (some 8) [.constant .unit] 1 else .construct (some 9) [.local 2] 1],
    .ret⟩]

private def one (body : Body) : Program := ⟨[body], 0, layouts⟩
private def failed := one (consume marked false)
private def rejected (p : Program) : Bool := p.validate.toOption.isNone

example : failed.validate = .ok () := by rfl
example : execute failed [input] 6 = .stopped (.returned (errorValue 7) [.vacant]) := by rfl
example : execute (one (consume marked true)) [input] 6 =
    .stopped (.failed ⟨0, 0, 5⟩ .unrestored) := by rfl
example : execute (one (consume .parameter false)) [input] 6 =
    .stopped (.failed ⟨0, 0, 5⟩ .unrestored) := by rfl
example : init failed 0 [] = .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl

private def mixed : Body := { (consume marked false) with
  locals := (consume marked false).locals ++ [⟨.exclusive (.int .i64), .parameter⟩] }

example : execute (one mixed) [input, .unique (integer 8)] 6 =
    .stopped (.returned (errorValue 7) [.vacant, .present (integer 8)]) := by rfl
example : execute (one { mixed with blocks := [⟨[.storageLive 1, .drop ⟨3, [.dereference]⟩ .explicitDrop,
    .construct (some 9) [.constant (integer 8)] 1], .ret⟩] }) [input, input] 4 =
    .stopped (.failed ⟨0, 0, 3⟩ .unrestored) := by rfl

-- Write back to the originally selected field. The caller repairs that
-- field without changing its sibling.
private def pair (x y : Int) := Value.aggregate 1 none (.ofList [integer x, integer y])
private def partialPair := Value.aggregate 1 none (.vacant (.present (integer 8) .nil))
private def field : Place := ⟨0, [.field 5]⟩

private def repair : Body where
  locals := [⟨.aggregate 1, .parameter⟩, ⟨.exclusive (.int .i64), .temporary⟩,
    ⟨.aggregate 0, .temporary⟩, ⟨.aggregate 1, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 1, .storageLive 2, .borrowExclusive field 1], .call 0 [.local 1] 2 1⟩,
    ⟨[.constant (integer 9) field, .storageLive 3, .move 0 3], .ret⟩]

private def repairs : Program := ⟨[consume marked false, repair], 1, layouts⟩

example : repairs.validate = .ok () := by rfl
example : execute repairs [pair 7 8] 10 =
    .running ⟨⟨1, 1, 0, [.present partialPair, .vacant, .present (errorValue 7), .dead]⟩, []⟩ :=
    by rfl
example : execute repairs [pair 7 8] 14 = .stopped (.returned (pair 9 8)) := by rfl

private def partialError : Body where
  locals := [⟨.exclusive (.aggregate 1), marked⟩, resultDecl]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .drop ⟨0, [.dereference, .field 5]⟩ .explicitDrop,
    .construct (some 9) [.constant (integer 2)] 1], .ret⟩]

example : execute (one partialError) [.unique (pair 7 8)] 4 =
    .stopped (.returned (errorValue 2) [.present partialPair]) := by rfl
example : execute (one partialError) [.unique partialPair] 4 =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl

example : rejected (one (consume (.vacantParameter 12) false)) := by rfl
example : rejected (one { mixed with
    locals := mixed.locals ++ [⟨.exclusive (.int .i64), .vacantParameter 8⟩] }) := by rfl
example : rejected (one { mixed with
    locals := mixed.locals ++ [⟨.shared (.int .i64), marked⟩] }) := by rfl
example : rejected (one { mixed with
    locals := mixed.locals.set 1 ⟨.unit, .returnValue⟩ }) := by rfl

-- A vacancy reveals the active result variant without executing the body.
example {args : List Value} {fuel : Nat} {result : Value} {updates : List Slot}
    (h : execute failed args fuel = .stopped (.returned result updates))
    (vacant : updates[0]? = some .vacant) :
    ∃ id fields, result = .aggregate id (some 9) fields := by
  obtain ⟨body, hb, signature⟩ := execute_signature h
  have same : body = consume marked false := (Option.some.inj hb).symm
  subst body
  obtain ⟨tag, id, fields, role, _, eq⟩ := signature.exception
    (i := 0) (decl := ⟨.int .i64, marked⟩) rfl vacant rfl
  cases LocalRole.vacantParameter.inj role
  exact ⟨id, fields, eq⟩

end SomeLang.Tests.Vacancy
