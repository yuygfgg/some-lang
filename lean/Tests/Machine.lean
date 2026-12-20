import SomeLang.Machine.Invariant
import SomeLang.Validate

namespace SomeLang.Tests.Machine

open SomeLang.Machine

private def scalar : Body :=
  { locals := [⟨.int .i64, .parameter⟩, ⟨.int .i64, .returnValue⟩, ⟨.int .i64, .temporary⟩]
    entry := 0, returnLocal := 1
    blocks := [⟨[.storageLive 0, .storageLive 1, .copy 0 1], .ret⟩] }

private def v (n : Int) : Slot := .present (.int .i64 n)

-- Operations preserve dead storage and distinguish vacancy from an invalid ID.
example (x : Option Value) :
    operation scalar [.live x, .dead, v 2] (.cleanup [0, 1] .scopeExit) =
      .ok [.vacant, .dead, v 2] := by rfl
example : operation scalar [v 1] (.storageLive 0) = .ok [v 1] := by rfl
example : operation scalar [v 1] (.storageDead 0) = .ok [.dead] := by rfl
example : operation scalar [.dead] (.drop 0 .lastUse) = .ok [.dead] := by rfl
example : operation scalar [.vacant] (.checkPlace 0) = .ok [.vacant] := by rfl
example : operation scalar [.dead] (.checkPlace 0) = .ok [.dead] := by rfl
example : operation scalar [] (.storageLive 0) = .error .unknownLocal := by rfl
example : operation scalar [.dead, .vacant] (.copy 0 1) = .error .stale := by rfl
example : operation scalar [.dead, .vacant] (.move 0 1) = .error .moved := by rfl
example : operation scalar [.vacant, .vacant] (.copy 0 1) = .error .moved := by rfl

-- Destination preparation precedes source access for Copy and Move.
example : operation scalar [.vacant, v 2] (.move 0 1) = .error .occupied := by rfl
example : operation scalar [v 1, v 2] (.copy 0 1) = .error .occupied := by rfl
example : operation scalar [v 1, v 2] (.store 1 (.local 0)) = .ok [.vacant, v 1] := by rfl
example : operation scalar [v 1] (.store 0 (.local 0)) = .ok [v 1] := by rfl
example : operation scalar [v 1] (.move 0 0) = .ok [v 1] := by rfl
example : operation scalar [v 1, .dead, v 2] (.copy 0 2) = .ok [v 1, .dead, v 1] := by rfl
example : operation scalar [v 1, .dead, v 2] (.move 0 2) = .ok [.vacant, .dead, v 1] := by rfl

private def identity : Program := ⟨[scalar], 0, []⟩

example : execute identity [] 5 = .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl
example : execute identity [.bool true] 5 =
    .stopped (.failed ⟨0, 0, 0⟩ .typeMismatch) := by rfl
example : execute identity [.int .i64 (2^63)] 5 =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl
example : init identity 1 [] = .stopped (.failed ⟨1, 0, 0⟩ .unknownBody) := by rfl
example : step identity ⟨⟨0, 0, 4, []⟩, []⟩ =
    .stopped (.failed ⟨0, 0, 4⟩ .invalidPoint) := by rfl
example : step identity ⟨⟨0, 0, 3, [.vacant, .vacant, .dead]⟩, []⟩ =
    .stopped (.failed ⟨0, 0, 3⟩ .uninitialized) := by rfl

-- The caller moves its argument. The return writes directly to its result slot.
private def caller : Body :=
  { scalar with blocks := [⟨[.storageLive 1], .call 0 [.local 0] 1 1⟩, ⟨[], .ret⟩] }
private def call : Program := ⟨[scalar, caller], 1, []⟩

example : call.validate = .ok () := by rfl
example : execute call [.int .i64 7] 2 =
    .running ⟨⟨0, 0, 0, [v 7, .dead, .dead]⟩,
      [⟨⟨1, 0, 1, [.vacant, .vacant, .dead]⟩, 1, 1, []⟩]⟩ := by rfl
example : execute call [.int .i64 7] 6 =
    .running ⟨⟨1, 1, 0, [.vacant, v 7, .dead]⟩, []⟩ := by rfl
example (n : Int) (h : IntTy.i64.inRange n) :
    execute call [.int .i64 n] 7 = .stopped (.returned (.int .i64 n)) := by
  have start : init call 1 [.int .i64 n] =
      .running ⟨⟨1, 0, 0, [v n, .dead, .dead]⟩, []⟩ := by
    apply init_eq_running (body := caller) rfl _ rfl
    simpa [Value.valid] using h
  unfold execute
  rw [show call.entry = 1 by rfl, start]
  rfl

-- An abort in the callee retains its own point. It cannot return or unwind.
private def abortCall : Program :=
  ⟨[{ scalar with blocks := [⟨[], .abort⟩] }, caller], 1, []⟩

example : execute abortCall [.int .i64 7] 10 =
    .stopped (.failed ⟨0, 0, 0⟩ (.abort .sourceAbort)) := by rfl
example : (runTrace abortCall 10 (init abortCall 1 [.int .i64 7])).1.map
    (·.frame.point) = [⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨0, 0, 0⟩] := by rfl

private def cast : Program :=
  ⟨[⟨[⟨.int .i8, .parameter⟩, ⟨.int .u8, .returnValue⟩], 0, 1,
    [⟨[.storageLive 1], .bitCast (.local 0) (.int .u8) 1 1⟩, ⟨[], .ret⟩]⟩], 0, []⟩

example : execute cast [.int .i8 (-1)] 3 = .stopped (.returned (.int .u8 255)) := by rfl
example : step ⟨[{ scalar with blocks := [⟨[], .unreachable⟩] }], 0, []⟩
    ⟨⟨0, 0, 0, []⟩, []⟩ = .stopped (.failed ⟨0, 0, 0⟩ .unreachable) := by rfl

private def layouts : List Layout :=
  [.tuple [.int .i64], .record 7 [(41, .aggregate 0), (12, .bool)],
    .enumTy 8 [(3, [.aggregate 1]), (4, [])]]

private def composite : Body where
  locals := [⟨.aggregate 0, .binding⟩, ⟨.aggregate 1, .binding⟩,
    ⟨.aggregate 2, .parameter⟩, ⟨.int .i64, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [
    ⟨[.storageLive 3], .switchTag 2 [(3, 1), (4, 2)]⟩,
    ⟨[.move ⟨2, [.variantPayload 3 0, .field 41, .tupleField 0]⟩ 3], .ret⟩,
    ⟨[.constant (.int .i64 (-1)) 3], .ret⟩]

private def nested : Program := ⟨[composite], 0, layouts⟩
private def tuple (n : Int) : Value := .aggregate 0 none (.present (.int .i64 n) .nil)
private def record (nested : Fields) : Value := .aggregate 1 none nested
private def variant (v : Value) : Value := .aggregate 2 (some 3) (.present v .nil)
private def item (n : Int) : Value := variant (record (.ofList [tuple n, .bool false]))

example : nested.validate = .ok () := by rfl
example : execute nested [item 9] 4 = .stopped (.returned (.int .i64 9)) := by rfl
example : execute nested [.aggregate 2 (some 4) .nil] 4 =
    .stopped (.returned (.int .i64 (-1))) := by rfl
example : execute nested [variant (record (.empty 2))] 4 =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl
example : execute nested [item (2^63)] 4 =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl

-- Projecting through a vacant record lazily creates both ancestors.
private def field : Place := ⟨1, [.field 41, .tupleField 0]⟩
private def shell := record (.present (.aggregate 0 none (.empty 1)) (.vacant .nil))
private def partialRecord := record (.present (tuple 3) (.vacant .nil))
private def edit (xs : Slots) (op : Op) := operation composite xs op layouts

example : edit [.dead, .vacant] (.checkPlace field) =
    .ok [.dead, .present shell] := by rfl
example : edit [.dead, .vacant] (.constant (.int .i64 3) field) =
    .ok [.dead, .present partialRecord] := by rfl
example : edit [.dead, .present partialRecord, .dead, .vacant] (.move field 3) =
    .ok [.dead, .present shell, .dead, v 3] := by rfl
example : edit [.dead, .present shell, .dead, v 3] (.move 3 field) =
    .ok [.dead, .present partialRecord, .dead, .vacant] := by rfl
example : edit [.dead, .present shell, .dead, .vacant] (.copy field 3) =
    .error .moved := by rfl
example : edit [.dead, .dead, .present (.aggregate 2 (some 4) .nil)]
    (.checkPlace ⟨2, [.variantPayload 3 0]⟩) = .error .invalidProjection := by rfl

-- The last move vacates a root tuple. A record retains its remaining slots.
example : edit [.present (tuple 7), .dead, .dead, .vacant] (.move ⟨0, [.tupleField 0]⟩ 3) =
    .ok [.vacant, .dead, .dead, v 7] := by rfl
example : edit [.vacant, .present partialRecord] (.move ⟨1, [.field 41]⟩ 0) =
    .ok [.present (tuple 3), .present (record (.empty 2))] := by rfl
example : edit [.present (tuple 7), .present partialRecord] (.cleanup [0, 1] .scopeExit) =
    .ok [.vacant, .vacant] := by rfl
example : edit [.vacant, .dead, .dead, v 7] (.construct none [.local 3] 0) =
    .ok [.present (tuple 7), .dead, .dead, .vacant] := by rfl
example : edit [.vacant] (.construct none [] 0) = .error .invalidLayout := by rfl

private def indexed : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.int .usize, .temporary⟩, ⟨.int .usize, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[.storageLive 3, .copy ⟨0, [.index 1]⟩ 3], .ret⟩]

private def arrays : Program := ⟨[indexed], 0, [.inlineArray (.int .usize) 2]⟩
private def array := Value.aggregate 0 none (.ofList [.int .usize 7, .int .usize 8])
private def partialArray := Value.aggregate 0 none (.present (.int .usize 7) (.vacant .nil))
private def index (slots : Slots) (op : Op) := operation indexed slots op arrays.layouts
private def elem : Place := ⟨0, [.index 1]⟩
private def cursor : Place := ⟨0, [.indexCursor 2]⟩
private def last := Slot.present (.int .usize 1)

example : arrays.validate = .ok () := by rfl
example : execute arrays [array, .int .usize 1] 3 = .stopped (.returned (.int .usize 8)) := by rfl
example : execute arrays [array, .int .usize 2] 3 =
    .stopped (.failed ⟨0, 0, 1⟩ (.abort .boundsFailure)) := by rfl
example : index [.present array, v (-1)] (.checkPlace elem) =
    .error (.abort .boundsFailure) := by rfl
example : index [.present array, .vacant] (.checkPlace elem) = .error .moved := by rfl
example : index [.present array, .dead] (.drop elem .explicitDrop) = .error .stale := by rfl
example : operation indexed [.vacant, last] (.checkPlace elem)
    [.inlineArray (.int .usize) (2^60)] = .error .capacity := by rfl
example : index [.present array, .dead, last, .vacant] (.move cursor 3) =
    .ok [.present partialArray, .dead, last, .present (.int .usize 8)] := by rfl
-- The same cell can be addressed by different evaluated index locals.
example : index [.present array, last, last] (.move cursor elem) =
    .ok [.present array, last, last] := by rfl
-- The destination retains the original index when the move consumes it.
example : index [.present partialArray, last] (.move 1 elem) =
    .ok [.present (.aggregate 0 none (.ofList [.int .usize 7, .int .usize 1])), .vacant] := by rfl

private def viewBody : Body where
  locals := [⟨.aggregate 0, .binding⟩, ⟨.int .usize, .binding⟩, ⟨.int .usize, .binding⟩,
    ⟨.sharedSlice (.int .usize), .temporary⟩, ⟨.sharedSlice (.int .usize), .binding⟩,
    ⟨.shared (.int .usize), .temporary⟩, ⟨.int .usize, .returnValue⟩,
    ⟨.shared (.aggregate 0), .temporary⟩, ⟨.aggregate 0, .temporary⟩]
  entry := 0
  returnLocal := 6
  blocks := [⟨[], .ret⟩]

private def views (xs : Slots) (op : Op) := operation viewBody xs op arrays.layouts
private def n (i : Int) := Slot.present (.int .usize i)
private def window (start length : Nat) := Slot.present
  (.sharedSlice (.int .usize) ⟨0, []⟩ start length)
private def firstElement := Slot.present (.shared (.int .usize) ⟨0, [0]⟩)
private def sub : Place := ⟨0, [.subslice (some 1) (some 2)]⟩
private def deref : Place := ⟨5, [.dereference]⟩

-- Reassigning the index local does not change the borrowed address.
example : views [.present array, n 0, n 1, .vacant, .dead, .vacant] (.borrowShared elem 5) =
    .ok [.present array, n 0, n 1, .vacant, .dead, firstElement] := by rfl
example : views [.present array, n 1, n 1, .vacant, .dead, firstElement, .vacant] (.copy deref 6) =
    .ok [.present array, n 1, n 1, .vacant, .dead, firstElement, n 7] := by rfl
example : views [.present array, n 1, n 2, .vacant] (.borrowShared sub 3) =
    .ok [.present array, n 1, n 2, window 1 1] := by rfl
example : views [.present array, n 1, n 0, .vacant] (.borrowShared sub 3) =
    .error (.abort .boundsFailure) := by rfl
example : views [.present array, n 0, n 3, .vacant] (.borrowShared sub 3) =
    .error (.abort .boundsFailure) := by rfl
example : views [.present array, n 1, n 2, window 0 2, .vacant]
    (.borrowShared ⟨3, [.dereference, .subslice (some 1) (some 2)]⟩ 4) =
    .ok [.present array, n 1, n 2, window 0 2, .present (.borrowed (.int .usize)
      ⟨.slice ⟨0, []⟩ 1 1, .shared, [(.slice ⟨0, []⟩ 0 2, .shared)]⟩)] := by rfl
example : views [.present array, n 0, n 1, window 1 1, .dead, .vacant]
    (.borrowShared ⟨3, [.dereference, .indexCursor 1]⟩ 5) =
    .ok [.present array, n 0, n 1, window 1 1, .dead,
      .present (.borrowed (.int .usize)
        ⟨.cell ⟨0, [1]⟩, .shared, [(.slice ⟨0, []⟩ 1 1, .shared)]⟩)] := by rfl
example : views [.present array, n 0, n 1, window 1 1, .dead, .vacant]
    (.borrowShared ⟨3, [.dereference, .index 2]⟩ 5) =
    .error (.abort .boundsFailure) := by rfl

-- The loan survives a copy. Last use and simultaneous cleanup release holders.
example : views [.present array, n 0, n 1, window 0 1, .vacant] (.copy 3 4) =
    .ok [.present array, n 0, n 1, window 0 1, window 0 1] := by rfl
example : views [.present array, n 0, n 1, window 0 1, window 0 1] (.drop 3 .lastUse) =
    .ok [.present array, n 0, n 1, .vacant, window 0 1] := by rfl
example : views [.present array, n 0, n 1, .vacant, window 0 1] (.drop elem .explicitDrop) =
    .error .externalSurvivor := by rfl
example : views [.present array, n 0, n 1, .vacant, window 0 1] (.drop cursor .explicitDrop) =
    .ok [.present partialArray, n 0, n 1, .vacant, window 0 1] := by rfl
example : views [.present array, n 0, n 1, .vacant, window 0 1] (.cleanup [0, 4] .scopeExit) =
    .ok [.vacant, n 0, n 1, .vacant, .vacant] := by rfl
example : views [.present array, n 0, n 1, .vacant, window 0 1] (.cleanup [0, 3] .scopeExit) =
    .error .externalSurvivor := by rfl
example : views [.present array, n 0, n 1, window 0 1, .dead, .dead, .vacant] (.move elem 6) =
    .error .moveBlockedByLoan := by rfl

-- An empty slice protects the descriptor but does not freeze any elements.
example : views [.present array, n 1, n 1, .vacant] (.borrowShared sub 3) =
    .ok [.present array, n 1, n 1, window 1 0] := by rfl
example : views [.present array, n 1, n 1, window 1 0] (.drop elem .explicitDrop) =
    .ok [.present partialArray, n 1, n 1, window 1 0] := by rfl
example : views [.present array, n 1, n 1, window 1 0] (.storageDead 0) =
    .error .externalSurvivor := by rfl

-- Local borrows remain active while every argument is evaluated.
example : takeArgs viewBody [.present array, n 0, n 1, window 0 1] [.local 3, .local 0] =
    .error .moveBlockedByLoan := by rfl
example : takeArgs viewBody [.present array, n 0, n 1, window 0 1] [.local 0, .local 3] =
    .error .moveBlockedByLoan := by rfl

private def readSlice : Body where
  locals := [⟨.sharedSlice (.int .usize), .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.int .usize, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 2, .copy ⟨0, [.dereference, .index 1]⟩ 2], .ret⟩]

private def sendSlice : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.sharedSlice (.int .usize), .temporary⟩, ⟨.int .usize, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[.storageLive 2, .storageLive 3, .borrowShared ⟨0, [.subslice (some 1) none]⟩ 2],
     .call 0 [.local 2, .constant (.int .usize 0)] 3 1⟩,
    ⟨[.storageDead 0], .ret⟩]

private def cross : Program := ⟨[readSlice, sendSlice], 1, arrays.layouts⟩
private def slice (fields : Fields) := Value.frozenSlice (.int .usize) fields
private def oneElement := slice (.present (.int .usize 8) .nil)

-- The callee sees the selected window at offset zero. The caller retains
-- the complete owned array until it resumes.
example : cross.validate = .ok () := by rfl
example : execute cross [array, .int .usize 1] 4 =
    .running ⟨⟨0, 0, 0, [.present oneElement, n 0, .dead]⟩,
      [⟨⟨1, 0, 3, [.present array, n 1, .vacant, .vacant]⟩, 3, 1, []⟩]⟩ := by rfl
example : execute cross [array, .int .usize 1] 9 = .stopped (.returned (.int .usize 8)) := by rfl
example : execute cross [array, .int .usize 2] 9 =
    .stopped (.failed ⟨0, 0, 1⟩ (.abort .boundsFailure)) := by rfl
example : run cross 3 (init cross 0 [oneElement, .int .usize 0]) =
    .stopped (.returned (.int .usize 8)) := by rfl
example : init cross 0 [.sharedSlice (.int .usize) ⟨0, []⟩ 0 1, .int .usize 0] =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl
example : init cross 0 [slice (.vacant .nil), .int .usize 0] =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl
example : init cross 0 [slice (.present (.int .i64 7) .nil), .int .usize 0] =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl
example : init cross 0 [slice (.present (.int .usize (-1)) .nil), .int .usize 0] =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl

-- An internal call passes the view. Only an actual read needs the selected
-- cell to be present. The corresponding external input remains invalid.
private def partialWindow (length : Nat) (term : Term) : Status :=
  let f : Frame := ⟨1, 0, 3, [.present partialArray, n 1, window 0 length, .vacant]⟩
  dispatch cross.bodies cross.layouts f.point [] (terminator cross.bodies cross.layouts f sendSlice term)

private def callPartial (length : Nat) (index : Int := 0) :=
  partialWindow length (.call 0 [.local 2, .constant (.int .usize index)] 3 1)

example : callPartial 1 =
    .running ⟨⟨0, 0, 0, [.present (slice (.present (.int .usize 7) .nil)), n 0, .dead]⟩,
      [⟨⟨1, 0, 3, [.present partialArray, n 1, .vacant, .vacant]⟩, 3, 1, []⟩]⟩ := by rfl
example : run cross 5 (callPartial 2) = .stopped (.returned (.int .usize 7)) := by rfl
example : run cross 2 (callPartial 2 1) = .stopped (.failed ⟨0, 0, 1⟩ .moved) := by rfl
example : run cross 2 (partialWindow 2 (.len (.local 2) 3 1)) =
    .stopped (.returned (.int .usize 2)) := by rfl

-- Reborrowing a snapshot preserves its contents after the source slot dies.
private def reborrow : Body where
  locals := [⟨.shared (.aggregate 0), .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.sharedSlice (.int .usize), .temporary⟩, ⟨.shared (.int .usize), .temporary⟩,
    ⟨.int .usize, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [⟨[.storageLive 2, .storageLive 3, .storageLive 4,
    .borrowShared ⟨0, [.dereference, .subslice (some 1) none]⟩ 2,
    .drop 0 .lastUse, .store 1 (.constant (.int .usize 0)),
    .borrowShared ⟨2, [.dereference, .index 1]⟩ 3, .drop 2 .lastUse,
    .copy ⟨3, [.dereference]⟩ 4], .ret⟩]

private def reborrowProgram : Program := ⟨[reborrow], 0, arrays.layouts⟩

example : reborrowProgram.validate = .ok () := by rfl
example : execute reborrowProgram [.frozen array, .int .usize 1] 10 =
    .stopped (.returned (.int .usize 8)) := by rfl
example : execute reborrowProgram [.frozen partialArray, .int .usize 1] 10 =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl
example : execute reborrowProgram [.frozen (.frozen array), .int .usize 1] 10 =
    .stopped (.failed ⟨0, 0, 0⟩ .invalidLayout) := by rfl

private def bytesLength (arg : Operand) : Program :=
  ⟨[⟨[⟨.int .usize, .returnValue⟩], 0, 0,
    [⟨[.storageLive 0], .len arg 0 1⟩, ⟨[], .ret⟩]⟩], 0, []⟩
private def bytes (fs : Fields) := Operand.constant (.frozenSlice (.int .u8) fs)

example : execute (bytesLength (bytes .nil)) [] 3 =
    .stopped (.returned (.int .usize 0)) := by rfl
example : execute (bytesLength (bytes (.ofList [.int .u8 0, .int .u8 255]))) [] 3 =
    .stopped (.returned (.int .usize 2)) := by rfl
example : execute (bytesLength (bytes (.vacant .nil))) [] 3 =
    .stopped (.failed ⟨0, 0, 1⟩ .typeMismatch) := by rfl
example : execute (bytesLength (bytes (.present (.int .u8 256) .nil))) [] 3 =
    .stopped (.failed ⟨0, 0, 1⟩ .typeMismatch) := by rfl
example : execute (bytesLength (.constant oneElement)) [] 3 =
    .stopped (.failed ⟨0, 0, 1⟩ .typeMismatch) := by rfl

private def mutableViews : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.int .usize, .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.exclusiveSlice (.int .usize), .binding⟩, ⟨.exclusive (.int .usize), .temporary⟩,
    ⟨.shared (.int .usize), .temporary⟩, ⟨.int .usize, .returnValue⟩,
    ⟨.exclusive (.int .usize), .binding⟩]
  entry := 0
  returnLocal := 6
  blocks := [⟨[.storageLive 3, .storageLive 4, .storageLive 6,
    .borrowExclusive ⟨0, [.subslice none none]⟩ 3,
    .borrowExclusive ⟨3, [.dereference, .index 2]⟩ 4,
    .drop ⟨4, [.dereference]⟩ .assignmentOverwrite,
    .constant (.int .usize 99) ⟨4, [.dereference]⟩,
    .drop 4 .lastUse, .copy ⟨3, [.dereference, .index 2]⟩ 6,
    .drop 3 .lastUse], .ret⟩]

private def mutableProgram : Program := ⟨[mutableViews], 0, arrays.layouts⟩
private def change (xs : Slots) (op : Op) := operation mutableViews xs op arrays.layouts
private def parentLoan : Loan := ⟨.slice ⟨0, []⟩ 0 2, .exclusive, []⟩
private def parent := Slot.present (.borrowed (.int .usize) parentLoan)
private def child (mode : RefMode) (i : Nat) := Slot.present (.borrowed (.int .usize)
  ⟨.cell ⟨0, [i]⟩, mode, parentLoan.chain⟩)
private def fromParent (i : Nat) : Place := ⟨3, [.dereference, .index i]⟩
private def fromChild : Place := ⟨4, [.dereference]⟩

-- Exclusive descendants can write, then release authority back to the parent.
example : mutableProgram.validate = .ok () := by rfl
example : execute mutableProgram [array, .int .usize 0, .int .usize 1] 11 =
    .stopped (.returned (.int .usize 99)) := by rfl
example : change [.present array, n 0, n 1, parent, child .exclusive 1, .dead, .vacant]
    (.copy (fromParent 2) 6) = .error .suspendedAuthority := by rfl
example : change [.present array, n 0, n 1, parent, child .exclusive 1, .dead, .vacant]
    (.copy (fromParent 1) 6) =
    .ok [.present array, n 0, n 1, parent, child .exclusive 1, .dead, n 7] := by rfl
example : change [.present array, n 0, n 1, parent, child .exclusive 1, .dead, .vacant]
    (.move fromChild 6) =
    .ok [.present partialArray, n 0, n 1, parent, child .exclusive 1, .dead, n 8] := by rfl
example : change [.present array, n 0, n 1, parent, child .exclusive 1, .dead, .dead, .vacant]
    (.copy 4 7) = .error .exclusiveConflict := by rfl
example : change [.present array, n 0, n 1, parent, child .exclusive 1, .dead, .dead, .vacant]
    (.move 4 7) = .ok [.present array, n 0, n 1, parent, .vacant, .dead, .dead,
      child .exclusive 1] := by rfl

-- A shared child blocks parent writes. Removing the parent holder narrows
-- protection to the selected element without releasing the child's loan.
example : change [.present array, n 0, n 1, parent, .dead, child .shared 1, .vacant]
    (.copy (fromParent 2) 6) =
    .ok [.present array, n 0, n 1, parent, .dead, child .shared 1, n 8] := by rfl
example : change [.present array, n 0, n 1, parent, .dead, child .shared 1]
    (.drop (fromParent 2) .assignmentOverwrite) = .error .suspendedAuthority := by rfl
example : change [.present array, n 0, n 1, .vacant, .dead, child .shared 1, .vacant]
    (.copy cursor 6) = .error .exclusiveConflict := by rfl
example : change [.present array, n 0, n 1, .vacant, .dead, child .shared 1, .vacant]
    (.copy elem 6) = .ok [.present array, n 0, n 1, .vacant, .dead, child .shared 1, n 7] := by rfl
example : change [.present array, n 0, n 1, .vacant, .vacant, child .shared 1]
    (.borrowExclusive ⟨5, [.dereference]⟩ 4) = .error .sharedConflict := by rfl

private def referent : Place := ⟨0, [.dereference]⟩
private def replace : Body where
  locals := [⟨.exclusive (.int .usize), .parameter⟩, ⟨.int .usize, .returnValue⟩]
  entry := 0
  returnLocal := 1
  blocks := [⟨[.storageLive 1, .move referent 1, .constant (.int .usize 42) referent,
    .drop 0 .lastUse], .ret⟩]

private def forward : Body :=
  { replace with blocks := [⟨[.storageLive 1], .call 0 [.local 0] 1 1⟩, ⟨[], .ret⟩] }

private def updateAt : Body where
  locals := [⟨.aggregate 0, .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.exclusive (.int .usize), .temporary⟩, ⟨.int .usize, .temporary⟩,
    ⟨.aggregate 0, .returnValue⟩]
  entry := 0
  returnLocal := 4
  blocks := [⟨[.storageLive 2, .storageLive 3, .borrowExclusive elem 2],
      .call 1 [.local 2] 3 1⟩, ⟨[.storageLive 4, .move 0 4], .ret⟩]

private def nestedCalls : Program := ⟨[replace, forward, updateAt], 2, arrays.layouts⟩
private def input := Value.unique (.int .usize 7)
private def hidden := Slot.present (.borrowed (.int .usize) ⟨.cell ⟨2, []⟩, .exclusive, []⟩)

-- Forwarding consumes the holder. Each suspended caller still knows exactly
-- which private cell must receive the callee's restored value.
example : nestedCalls.validate = .ok () := by rfl
example : init nestedCalls 0 [input] =
    .running ⟨⟨0, 0, 0, [hidden, .dead, n 7]⟩, []⟩ := by rfl
example : run nestedCalls 5 (init nestedCalls 0 [input]) =
    .stopped (.returned (.int .usize 7) [n 42]) := by rfl
example : run nestedCalls 8 (init nestedCalls 1 [input]) =
    .stopped (.returned (.int .usize 7) [n 42]) := by rfl
example : execute nestedCalls [array, .int .usize 1] 15 =
    .stopped (.returned (.aggregate 0 none (.ofList [.int .usize 7, .int .usize 42]))) := by rfl
example : init nestedCalls 0 [.unique (.int .usize (-1))] =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl
example : init nestedCalls 0 [.frozen (.int .usize 1)] =
    .stopped (.failed ⟨0, 0, 0⟩ .typeMismatch) := by rfl

private def abandoned : Program :=
  ⟨[{ replace with blocks := [⟨[.storageLive 1, .move referent 1, .drop 0 .lastUse], .ret⟩] }],
    0, []⟩

example : execute abandoned [input] 4 =
    .stopped (.failed ⟨0, 0, 3⟩ .unrestored) := by rfl
example : passArgument mutableViews [.present array, n 0, n 1, parent, child .exclusive 1]
    (.borrowed (.int .usize) parentLoan) = .error .suspendedAuthority := by rfl

private def mutableSlice (fields : Fields) := Value.uniqueSlice (.int .usize) fields
private def buffer (fields : Fields) := Slot.present (.buffer (.int .usize) fields)
private def pair (x y : Int) := Fields.ofList [.int .usize x, .int .usize y]
private def first : Place := ⟨0, [.dereference, .index 1]⟩

private def changeFirst : Body where
  locals := [⟨.exclusiveSlice (.int .usize), .parameter⟩,
    ⟨.int .usize, .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 2
  blocks := [⟨[.storageLive 1, .constant (.int .usize 0) 1, .drop first .assignmentOverwrite,
    .constant (.int .usize 99) first, .drop 0 .lastUse], .ret⟩]

private def changeSuffix : Body where
  locals := [⟨.exclusiveSlice (.int .usize), .parameter⟩, ⟨.int .usize, .parameter⟩,
    ⟨.exclusiveSlice (.int .usize), .temporary⟩, ⟨.unit, .returnValue⟩]
  entry := 0
  returnLocal := 3
  blocks := [⟨[.storageLive 2, .storageLive 3,
    .borrowExclusive ⟨0, [.dereference, .subslice (some 1) none]⟩ 2, .drop 0 .lastUse],
    .call 0 [.local 2] 3 1⟩, ⟨[], .ret⟩]

private def sliceCalls : Program := ⟨[changeFirst, changeSuffix], 1, []⟩

-- A reborrow of a caller's private buffer is rebased to zero on entry.
-- The write to element zero returns to the original offset.
example : sliceCalls.validate = .ok () := by rfl
example : execute sliceCalls [mutableSlice (pair 7 8), .int .usize 1] 12 =
    .stopped (.returned .unit [buffer (pair 7 99)]) := by rfl
example : execute sliceCalls [mutableSlice (pair 7 8), .int .usize 2] 12 =
    .stopped (.failed ⟨0, 0, 2⟩ (.abort .boundsFailure)) := by rfl
example : execute sliceCalls [mutableSlice (.vacant .nil), .int .usize 0] 12 =
    .stopped (.failed ⟨1, 0, 0⟩ .invalidLayout) := by rfl

private def leaveHole : Body :=
  { changeFirst with blocks :=
    [⟨[.storageLive 1, .constant (.int .usize 0) 1, .drop first .explicitDrop], .ret⟩] }
private def holeCalls : Program := ⟨[leaveHole, changeSuffix], 1, []⟩

example : execute holeCalls [mutableSlice (pair 7 8), .int .usize 1] 10 =
    .stopped (.returned .unit [buffer (.present (.int .usize 7) (.vacant .nil))]) := by rfl

-- Disjoint arguments can update one owner. Each restoration preserves
-- values outside its selected interval, including earlier updates.
private def half (start length : Nat) : Loan :=
  ⟨.slice ⟨0, []⟩ start length, .exclusive, []⟩
private def putSlices (writes : List Loan) (updates : Slots) :=
  restoreArgs arrays.layouts indexed [.present array] writes updates

example : putSlices [half 0 1, half 1 1]
    [buffer (.present (.int .usize 4) .nil), buffer (.present (.int .usize 5) .nil)] =
    .ok [.present (.aggregate 0 none (pair 4 5))] := by rfl
example : putSlices [half 1 1] [buffer (.vacant .nil)] = .ok [.present partialArray] := by rfl
example : putSlices [half 2 0] [buffer .nil] = .ok [.present array] := by rfl
example : putSlices [half 3 0] [buffer .nil] = .error (.abort .boundsFailure) := by rfl
example : putSlices [half 0 1] [buffer .nil] = .error .unrestored := by rfl
example : putSlices [half 0 1] [.present (.buffer .bool (.present (.bool true) .nil))] =
    .error .typeMismatch := by rfl
example : putSlices [half 0 1] [] = .error .badArguments := by rfl

-- An ordinary field must be restored. Element holes remain observable
-- after returning a nested array to its caller.
private def rowLayouts := [Layout.tuple [.aggregate 1], Layout.inlineArray .bool 2]
private def holeRow := Value.aggregate 1 none (.vacant (.present (.bool true) .nil))
example : restored rowLayouts (.present (.aggregate 0 none (.present holeRow .nil))) =
    true := by rfl
example : restored rowLayouts (.present (.aggregate 0 none (.vacant .nil))) =
    false := by rfl
example : restored rowLayouts (.present (.boxed .bool (.vacant .nil))) = false := by rfl

private def floatBits : Program :=
  ⟨[⟨[⟨.float .f32, .parameter⟩, ⟨.float .f32, .temporary⟩, ⟨.int .u32, .returnValue⟩], 0, 2,
    [⟨[.storageLive 1, .storageLive 2, .unary .neg (.local 0) 1],
      .bitCast (.local 1) (.int .u32) 2 1⟩, ⟨[], .ret⟩]⟩], 0, []⟩

example : floatBits.validate = .ok () := by rfl
example : execute floatBits [.float .f32 0] 5 =
    .stopped (.returned (.int .u32 0x80000000)) := by rfl
example : execute floatBits [.float .f32 (2^32)] 5 =
    .stopped (.failed ⟨0, 0, 0⟩ .badArguments) := by rfl

end SomeLang.Tests.Machine
