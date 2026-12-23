import SomeLang

/-!
Instantiate a polymorphic entry with two implementations of one signature.
The callback mutates its hidden environment. Source-level laws still supply
only the two explicit arguments.
-/

namespace SomeLang.LawTests
open SomeLang.Proof SomeLang.Runtime

@[some_law "T: type"]
def NoMethods (t : Law.TypeBinding) : Prop := t.operations = []

@[some_law "T: type"]
def NoResources (t : Law.TypeBinding) : Prop := t.program.resources = []

-- Local law hypotheses are sufficient even without a registered theorem.
example (t : Law.TypeBinding) (a : NoMethods t) (b : NoResources t) :
    NoMethods t ∧ NoResources t := by some_auto fuel 0

example (t : Law.TypeBinding) (h : NoMethods t ∧ NoResources t) :
    NoMethods t := by some_auto fuel 0

private def plain (p : Program) : Law.TypeBinding := ⟨p, .bool, []⟩

@[some_contract]
theorem plainLaws (p : Program) (h : p.resources = []) :
    NoMethods (plain p) ∧ NoResources (plain p) := ⟨rfl, h⟩

example (p : Program) (h : p.resources = []) : NoResources (plain p) := by some_auto fuel 0

-- A projection must keep the premise and the original program.
example (_p q : Program) (_h : q.resources = []) : True := by
  fail_if_success
    have : NoResources (plain _p) := by some_auto fuel 0
  trivial

private def caller : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.aggregate 0, .parameter⟩,
    ⟨.aggregate 1, .parameter⟩, ⟨.bool, .returnValue⟩,
    ⟨.exclusive (.aggregate 1), .temporary⟩,
    ⟨.shared (.aggregate 0), .temporary⟩, ⟨.shared (.aggregate 0), .temporary⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 3, .storageLive 4, .storageLive 5, .storageLive 6,
      .borrow .exclusive 2 4, .borrow .shared 0 5, .borrow .shared 1 6],
      .call (.callable 2 [1]) [.local 4, .local 5, .local 6] 3 1⟩,
    ⟨[], .ret⟩]

private def callback (t : Ty) (relation : BinaryOp) : Body where
  locals := [⟨.exclusive (.aggregate 1), .parameter⟩, ⟨.shared t, .parameter⟩, ⟨.shared t, .parameter⟩,
    ⟨.bool, .returnValue⟩, ⟨t, .temporary⟩, ⟨t, .temporary⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[.storageLive 3, .storageLive 4, .storageLive 5,
    .drop ⟨0, [.dereference, .tupleField 0]⟩ .assignmentOverwrite,
    .constant (.bool true) ⟨0, [.dereference, .tupleField 0]⟩,
    .copy ⟨1, [.dereference]⟩ 4, .copy ⟨2, [.dereference]⟩ 5,
    .binary relation (.local 4) (.local 5) 3], .ret⟩]

private def template : Program where
  bodies := [caller, {callback (.aggregate 0) .lt with blocks := [⟨[], .abort⟩]}]
  layouts := [.tuple [], .callable [[]]]
  entry := 0

private def family : Family := {types := [0], operations := [1], captures := [(1, 0, 1)]}

private def instantiate (w : IntTy) (op : BinaryOp) : family.Instance template where
  subst := {
    typeAt := fun _ => .int w
    method := fun _ => callback (.int w) op
    environment := fun _ => [.bool] }
  compatible := by
    intro i mem
    obtain rfl : i = 1 := List.mem_singleton.mp mem
    exact ⟨_, rfl, rfl⟩
  independent := by
    intro t mem
    change t ∈ [Ty.int w, .int w, .aggregate 1] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> try exact .int w
    · apply Assertion.Independent.aggregate rfl (show _ = some (.callable [[.bool]]) from rfl)
      intro u hu
      obtain rfl : u = .bool := List.mem_singleton.mp hu
      exact .bool
  inhabited := by
    refine ⟨[.int w 0, .int w 0, .aggregate 1 (some 0) (.present (.bool false) .nil)], rfl, ?_⟩
    intro v mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      try exact ⟨show w.inRange 0 by cases w <;> decide +kernel, rfl⟩
    · exact ⟨by simp [Value.valid, Fields.valid], rfl⟩

private def binding (i : family.Instance template) : Law.TypeBinding :=
  ⟨i.program, i.ty (.aggregate 0), []⟩

private def testOp (i : family.Instance template) : Law.Operation :=
  { program := i.program, body := 1, bindings := [], environment := some ⟨1, 0⟩ }

@[some_law "T: type, less: fn(&T, &T) -> bool"]
def ByteAscending (t : Law.TypeBinding) (less : Law.Operation) : Prop :=
  t.ty = .int .u8 ∧ ∀ x y, IntTy.u8.inRange x → IntTy.u8.inRange y →
    less.Returns [.frozen (.int .u8 x), .frozen (.int .u8 y)] (.bool (decide (x < y)))

private def asc := instantiate .u8 .lt

@[some_contract]
theorem ascending : ByteAscending (binding asc) (testOp asc) := by
  refine ⟨rfl, ?_⟩
  intro x y hx hy
  apply Law.Operation.Returns.ofCheck 24
  refine ⟨?_, ⟨.present (.bool false) .nil, by simp [Law.Closure.value, Value.valid, Fields.valid], rfl⟩, ?_⟩
  · apply Assertion.Independent.aggregate rfl (show _ = some (.callable [[.bool]]) from rfl)
    intro u hu
    obtain rfl : u = .bool := List.mem_singleton.mp hu
    exact .bool
  · intro fields valid oracle
    have shape := valid.2
    change fields.matchesLayout [.bool] _ false = true at shape
    cases fields with
    | nil | vacant => contradiction
    | present v rest =>
      cases v <;> try contradiction
      case bool =>
        cases rest <;> try contradiction
        mir_step

@[some_law "T: type"]
def Byte (t : Law.TypeBinding) : Prop := t.ty = .int .u8

@[some_contract]
theorem valueType (i : family.Instance template)
    (ascending : ByteAscending (binding i) (testOp i)) : Byte (binding i) :=
  ascending.1

theorem combined : Byte (binding asc) ∧ ByteAscending (binding asc) (testOp asc) := by
  some_auto fuel 0

example : True := by
  fail_if_success
    have : ByteAscending (binding asc) (testOp (instantiate .u8 .gt)) := by some_auto fuel 0
  fail_if_success
    have : Byte (binding (instantiate .i16 .lt)) := by some_auto fuel 0
  trivial

-- A nonexistent capture tag cannot turn a law into an empty universal statement.
example : ¬ ({testOp asc with environment := some ⟨1, 1⟩} : Law.Operation).Returns [] .unit := by
  rintro ⟨_, ⟨fs, _, invalid⟩, _⟩
  contradiction

private def pair (w : IntTy) : List Value :=
  [.int w 1, .int w 2, .aggregate 1 (some 0) (.present (.bool false) .nil)]

example : SomeLang.execute asc.program (pair .u8) 40 =
    .stopped (.returned (.bool true)) := by decide +kernel

example : SomeLang.execute (instantiate .i16 .gt).program (pair .i16) 40 =
    .stopped (.returned (.bool false)) := by decide +kernel

-- The early failure below is unreachable when the actual type is a byte.
-- Keep the rest of the program abstract, including external operations.
private def input (t : Ty) : Body where
  locals := [⟨t, .parameter⟩, ⟨.bool, .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 1, .binary .lt (.local 0) (.constant (.int .u8 0)) 1],
    .branch (.local 1) 1 2⟩, ⟨[], .abort⟩, ⟨[.proofStart 4], .ret⟩]

private def unsigned : Family := {types := [0]}
private def parameter : Program where
  bodies := [input (.aggregate 0)]
  entry := 0
  layouts := [.tuple []]

private def concrete (s : Family.Substitution) (ty : Ty) : Program :=
  { bodies := input ty :: s.bodies, layouts := .tuple [] :: s.layouts,
    entry := 0, resources := s.resources, destructors := s.destructors }

private def byte : unsigned.Instance parameter where
  subst := {typeAt := fun _ => .int .u8, method := fun _ => default}
  compatible := by simp [unsigned]
  independent := by
    intro t ht
    obtain rfl : t = .int .u8 := List.mem_singleton.mp ht
    exact .int _
  inhabited := by
    refine ⟨[.int .u8 0], rfl, ?_⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨by decide +kernel, rfl⟩

@[some_contract]
theorem ready (i : unsigned.Instance parameter)
    (h : Byte ⟨i.program, i.ty (.aggregate 0), []⟩) :
    ReachHoldsWith i.program 0 4 (some []) [] := by
  have eq : i.program = concrete i.subst (.int .u8) := by
    rw [← show i.ty (.aggregate 0) = .int .u8 from h]
    rfl
  rw [eq]
  some_auto

example : ReachHoldsWith byte.program 0 4 (some []) [] := ready byte rfl

example : ∀ i : unsigned.Instance parameter,
    Byte ⟨i.program, i.ty (.aggregate 0), []⟩ →
    ReachHoldsWith i.program 0 4 (some []) [] := by some_auto fuel 0

end SomeLang.LawTests
