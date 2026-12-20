import SomeLang.Validate

namespace SomeLang.Tests.Validate

private def unitBody : Body := ⟨[⟨.unit, .returnValue⟩], 0, 0, [⟨[], .ret⟩]⟩

private def one (b : Body) : Program := ⟨[b], 0, []⟩

private def single (op : Op) : Program :=
  one { unitBody with
    locals := [⟨.unit, .returnValue⟩, ⟨.int .i8, .parameter⟩, ⟨.bool, .temporary⟩]
    blocks := [⟨[op], .ret⟩] }

private def rejected (p : Program) : Bool :=
  match p.validate with
  | .ok _ => false
  | .error _ => true

example : (one unitBody).validate = .ok () := by rfl
example : rejected ⟨[], 0, []⟩ := by rfl
example : rejected (one { unitBody with entry := 1 }) := by rfl
example : rejected (one { unitBody with returnLocal := 1 }) := by rfl
example : rejected (one { unitBody with locals := [⟨.unit, .temporary⟩] }) := by rfl
example : rejected (one { unitBody with
    locals := [⟨.unit, .returnValue⟩, ⟨.bool, .returnValue⟩] }) := by rfl

-- Validation visits cold blocks too. Dynamic faults remain the machine's job.
example : (one { unitBody with
    blocks := [⟨[], .ret⟩, ⟨[.drop 1 .scopeExit], .unreachable⟩] }).validate =
    .error "body 0, block 1, operation 0, unknown local 1" := by rfl
example : (single (.copy 1 1)).validate = .ok () := by rfl
example : (single (.binary .gt (.local 1) (.constant (.int .i8 1)) 2)).validate =
    .ok () := by rfl
example : (single (.cleanup [1, 2] .scopeExit)).validate = .ok () := by rfl
example : rejected (single (.constant (.int .i8 128) 1)) := by rfl
example : rejected (single (.store 1 (.constant (.int .u8 12)))) := by rfl
example : rejected (single (.move 2 1)) := by rfl
example : rejected (single (.unary .not (.local 1) 2)) := by rfl
example : rejected (single (.unary .neg (.constant (.int .u8 1)) 1)) := by rfl
example : rejected (single (.binary .add (.local 1) (.local 1) 2)) := by rfl
example : rejected (single (.binary .eq (.local 2) (.local 2) 2)) := by rfl
example : rejected (single (.binary .eq (.local 1) (.constant (.int .u8 1)) 2)) := by rfl
example : rejected (single (.convert (.local 1) (.int .u8) 1)) := by rfl
example : rejected (single (.convert (.local 2) (.int .i8) 1)) := by rfl
example : rejected (single (.checkPlace 3)) := by rfl
example : rejected (single (.cleanup [1, 1] .scopeExit)) := by rfl
example : rejected (single (.cleanup [1, 0] .scopeExit)) := by rfl
example : rejected (single (.cleanup [1, 3] .scopeExit)) := by rfl

private def control (t : Term) (callee := unitBody) : Program :=
  let caller : Body := {
    locals := [⟨.unit, .returnValue⟩, ⟨.int .u8, .temporary⟩, ⟨.never, .temporary⟩]
    entry := 0, returnLocal := 0
    blocks := [⟨[], t⟩, ⟨[], .ret⟩, ⟨[], .unreachable⟩] }
  ⟨[caller, callee], 0, []⟩

private def diverges : Body :=
  { unitBody with locals := [⟨.never, .returnValue⟩], blocks := [⟨[], .abort⟩] }

example : (control (.goto 0)).validate = .ok () := by rfl
example : rejected (control (.goto 3)) := by rfl
example : rejected (control (.branch (.local 1) 0 1)) := by rfl
example : rejected (control (.branch (.constant (.bool true)) 0 2)) := by rfl
example : (control (.call 1 [] 0 1)).validate = .ok () := by rfl
example : rejected (control (.call 2 [] 0 1)) := by rfl
example : rejected (control (.call 1 [.local 1] 0 1)) := by rfl
example : rejected (control (.call 1 [] 1 1)) := by rfl
example : rejected (control (.call 1 [] 0 3)) := by rfl
example : (control (.call 1 [] 2 2) diverges).validate = .ok () := by rfl
example : rejected (control (.call 1 [] 2 2)) := by rfl
example : rejected (one { diverges with blocks := [⟨[], .ret⟩] }) := by rfl
example : (control (.bitCast (.constant (.int .i8 (-1))) (.int .u8) 1 1)).validate =
    .ok () := by rfl
example : rejected (control (.bitCast (.constant (.int .i32 0)) (.int .u8) 1 1)) := by rfl

private def withLayout (layout : Layout) (ops : List Op := []) (t : Term := .ret) : Program :=
  ⟨[{ unitBody with
      locals := [⟨.unit, .returnValue⟩, ⟨.aggregate 0, .temporary⟩]
      blocks := [⟨ops, t⟩] }], 0, [layout]⟩

private def choice := Layout.enumTy 5 [(2, [.bool]), (8, [])]

-- A function type can occur without a constructor. The table then
-- accepts no closure tag, including zero.
example : (withLayout (.callable [])).validate = .ok () := by rfl
example : rejected (withLayout (.callable []) [.construct (some 0) [] 1]) := by rfl

example : (withLayout choice [.construct (some 2) [.constant (.bool true)] 1]
    (.switchTag 1 [(2, 0), (8, 0)])).validate = .ok () := by rfl
example : rejected (withLayout choice [.construct (some 2) [] 1]) := by rfl
example : rejected (withLayout choice [.construct (some 8) [.constant (.bool true)] 1]) := by rfl
example : rejected (withLayout choice [.construct none [] 1]) := by rfl
example : rejected (withLayout choice [.checkPlace ⟨1, [.variantPayload 8 0]⟩]) := by rfl
example : rejected (withLayout choice [] (.switchTag 1 [(2, 0), (2, 0)])) := by rfl
example : rejected (withLayout choice [] (.switchTag 1 [(9, 0)])) := by rfl
example : rejected (withLayout (.tuple [.bool]) [] (.switchTag 1 [])) := by rfl
example : rejected (withLayout (.record 5 [(4, .bool), (4, .unit)])) := by rfl
example : rejected (withLayout (.enumTy 5 [(4, []), (4, [.unit])])) := by rfl
example : rejected (withLayout (.tuple [.aggregate 1])) := by rfl
example : rejected (withLayout (.tuple [.aggregate 0])) := by rfl
example : rejected { (one unitBody) with
    layouts := [.tuple [.aggregate 1], .tuple [.aggregate 0]] } := by rfl

example : (withLayout (.inlineArray .bool 0) [.construct none [] 1]).validate =
    .ok () := by rfl
example : rejected (withLayout (.inlineArray .bool 2) [.checkPlace ⟨1, [.index 0]⟩]) := by rfl
example : rejected (withLayout (.inlineArray .bool 2) [.checkPlace ⟨1, [.indexCursor 8]⟩]) := by rfl
example : rejected (withLayout (.inlineArray .bool 1) [.construct none [.constant .unit] 1]) := by rfl
-- Invalid arity on a large layout must fail before materializing its elements.
example : rejected (withLayout (.inlineArray .bool (2^63)) [.construct none [] 1]) := by rfl
example : rejected (withLayout (.inlineArray .bool (2^64))) := by rfl

private def read (ty : Ty) (op : Op := .checkPlace 1) : Body :=
  { unitBody with
    locals := [⟨.unit, .returnValue⟩, ⟨ty, .parameter⟩, ⟨.int .u8, .temporary⟩]
    blocks := [⟨[op], .ret⟩] }

private def byteCall (v : Value) :=
  control (.call 1 [.constant v] 0 1) (read (.sharedSlice (.int .u8)))

example : (one (read (.shared (.int .u8)) (.copy ⟨1, [.dereference]⟩ 2))).validate =
    .ok () := by rfl
example : rejected (one (read (.shared (.int .u8)) (.move ⟨1, [.dereference]⟩ 2))) := by rfl
example : rejected (one (read (.shared (.int .u8)) (.copy 2 ⟨1, [.dereference]⟩))) := by rfl
example : rejected (one (read (.sharedSlice (.int .u8)) (.copy ⟨1, [.dereference]⟩ 2))) := by rfl
example : rejected (one (read (.shared (.shared .bool)))) := by rfl
example : rejected (one (read (.sharedSlice (.shared .bool)))) := by rfl
example : rejected (one (read (.shared (.aggregate 5)))) := by rfl
example : rejected (one { unitBody with locals := [⟨.shared .bool, .returnValue⟩] }) := by rfl
example : rejected (withLayout (.tuple [.shared .bool])) := by rfl
example : rejected (withLayout (.inlineArray (.sharedSlice .bool) 2)) := by rfl
example : (byteCall (.frozenSlice (.int .u8) (.present (.int .u8 255) .nil))).validate =
    .ok () := by rfl
example : rejected (byteCall (.frozenSlice (.int .u8) (.vacant .nil))) := by rfl
example : rejected (byteCall (.frozenSlice (.int .u8) (.present (.int .u8 256) .nil))) := by rfl
example : rejected (byteCall (.frozenSlice (.int .u8) (.present (.int .i8 0) .nil))) := by rfl
example : rejected (byteCall (.sharedSlice (.int .u8) ⟨0, []⟩ 0 0)) := by rfl
example : rejected (control (.call 1 [.constant (.frozen .unit)] 0 1)
    (read (.shared .unit))) := by rfl

private def exclusive (op : Op) := one { unitBody with
  locals := [⟨.unit, .returnValue⟩, ⟨.bool, .binding⟩,
    ⟨.exclusive .bool, .temporary⟩, ⟨.shared .bool, .temporary⟩]
  blocks := [⟨[op], .ret⟩] }

example : (exclusive (.borrowExclusive 1 2)).validate = .ok () := by rfl
example : (exclusive (.borrowShared ⟨2, [.dereference]⟩ 3)).validate = .ok () := by rfl
example : (exclusive (.copy 1 ⟨2, [.dereference]⟩)).validate = .ok () := by rfl
example : rejected (exclusive (.borrowExclusive ⟨3, [.dereference]⟩ 2)) := by rfl
example : rejected (exclusive (.copy 2 2)) := by rfl
example : (one (read (.exclusiveSlice .bool))).validate = .ok () := by rfl
example : rejected (one (read (.buffer .bool))) := by rfl
example : rejected (one (read (.shared (.buffer .bool)))) := by rfl
example : rejected (one (read (.exclusiveSlice (.buffer .bool)))) := by rfl
example : rejected (withLayout (.tuple [.buffer .bool])) := by rfl
example : rejected (one { unitBody with locals := [⟨.exclusive .bool, .returnValue⟩] }) := by rfl
example : rejected (withLayout (.tuple [.exclusive .bool])) := by rfl

-- The transitive closure follows every layout field, including enum
-- payloads that are not selected by any particular test value.
private def owners (ty : Ty) : Program :=
  ⟨[read ty], 0, [.tuple [.aggregate 1], .enumTy 7 [(3, []), (6, [.aggregate 2])],
      .record 8 [(10, .array .bool)]]⟩

example : (owners (.aggregate 0)).validate = .ok () := by rfl
example : (owners (.boxed (.aggregate 0))).validate = .ok () := by rfl
example : (owners (.exclusive (.array (.aggregate 1)))).validate = .ok () := by rfl
example : (owners (.array (.boxed .bool))).validate = .ok () := by rfl
example : (owners (.boxed (.boxed (.array (.array .bool))))).validate = .ok () := by rfl
example : rejected (owners (.boxed (.array (.boxed (.exclusiveSlice .bool))))) := by rfl
example : rejected (owners (.array (.boxed (.buffer .bool)))) := by rfl
example : rejected (owners (.boxed (.array (.aggregate 7)))) := by rfl
example : rejected (owners (.boxed (.shared .bool))) := by rfl
example : rejected (owners (.array (.aggregate 7))) := by rfl
example : rejected { owners (.aggregate 0) with bodies := [read (.aggregate 0) (.copy 1 1)] } :=
    by rfl
example : rejected (withLayout (.tuple [.boxed (.aggregate 0)])) := by rfl
example : rejected (withLayout (.inlineArray (.array (.aggregate 0)) 0)) := by rfl
example : rejected { (one unitBody) with
    layouts := [.record 0 [(0, .array (.boxed (.aggregate 1)))],
                .tuple [.boxed (.aggregate 0)]] } := by rfl
example : rejected (withLayout (.tuple [.array (.array (.shared .bool))])) := by rfl
example : (one (read (.array .bool) (.construct none [.constant (.bool true)] 1))).validate =
    .ok () := by rfl
example : rejected (one (read (.boxed .bool) (.construct none [] 1))) := by rfl
example : rejected (one (read (.array .bool) (.construct (some 1) [] 1))) := by rfl

private def collection (ty : Ty) (op : Intrinsic) (dst := 0) : Program :=
  one { read ty with blocks := [⟨[], .intrinsic op dst 1⟩, ⟨[], .ret⟩] }

example : (collection (.array .bool) .array 1).validate = .ok () := by rfl
example : rejected (collection (.boxed .bool) .array 1) := by rfl
example : (collection (.boxed (.int .u8)) (.boxed (.local 2)) 1).validate = .ok () := by rfl
example : (collection (.boxed (.int .u8)) (.unbox (.local 1)) 2).validate = .ok () := by rfl
example : rejected (collection (.array (.int .u8)) (.unbox (.local 1)) 2) := by rfl
example : (collection (.exclusive (.array (.int .u8))) (.push (.local 1) (.local 2))).validate =
    .ok () := by rfl
example : rejected (collection (.exclusive (.array .bool)) (.push (.local 1) (.local 2))) := by rfl
example : rejected (collection (.shared (.array (.int .u8))) (.push (.local 1) (.local 2))) := by rfl
example : rejected (collection (.exclusiveSlice (.int .u8)) (.clear (.local 1))) := by rfl
example : rejected (collection (.exclusive (.array .unit))
    (.remove (.local 1) (.constant (.bool true)))) := by rfl

private def floating (op : Op) : Program :=
  one { unitBody with
    locals := [⟨.unit, .returnValue⟩, ⟨.float .f32, .parameter⟩, ⟨.float .f32, .temporary⟩,
      ⟨.bool, .temporary⟩, ⟨.float .f64, .temporary⟩, ⟨.int .u32, .temporary⟩]
    blocks := [⟨[op], .ret⟩] }

example : (floating (.constant (.float .f32 0x7fc00000) 2)).validate = .ok () := by rfl
example : rejected (floating (.constant (.float .f32 (2^32)) 2)) := by rfl
example : (floating (.unary .neg (.local 1) 2)).validate = .ok () := by rfl
example : rejected (floating (.unary .bitNot (.local 1) 2)) := by rfl
example : (floating (.binary .add (.local 1) (.local 1) 2)).validate = .ok () := by rfl
example : (floating (.binary .gt (.local 1) (.local 1) 3)).validate = .ok () := by rfl
example : rejected (floating (.binary .add (.local 1) (.local 4) 2)) := by rfl
example : rejected (floating (.binary .mul (.local 1) (.local 5) 2)) := by rfl
example : rejected (floating (.binary .remainder (.local 1) (.local 2) 2)) := by rfl
example : rejected (floating (.binary .bitAnd (.local 1) (.local 2) 2)) := by rfl
example : (floating (.convert (.local 1) (.int .u32) 5)).validate = .ok () := by rfl
example : (floating (.convert (.local 1) (.float .f64) 4)).validate = .ok () := by rfl
example : (floating (.convert (.local 5) (.float .f32) 2)).validate = .ok () := by rfl
example : rejected (floating (.convert (.local 1) (.float .f32) 5)) := by rfl

end SomeLang.Tests.Validate
