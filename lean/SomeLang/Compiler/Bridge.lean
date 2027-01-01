import SomeLang.Source
import SomeLang.Numeric

/-!
The Rust driver calls these constructors on a Lean thread. Rust never inspects a Lean object layout
or relies on the position of an MIR constructor in an inductive type.
-/

namespace SomeLang.Compiler

namespace Bridge

-- Export named values so inserting or reordering constructors cannot change
-- which operation the compiler passes to the interpreter.
@[export sl_int_I8] def i8 := IntTy.i8
@[export sl_int_I16] def i16 := IntTy.i16
@[export sl_int_I32] def i32 := IntTy.i32
@[export sl_int_I64] def i64 := IntTy.i64
@[export sl_int_U8] def u8 := IntTy.u8
@[export sl_int_U16] def u16 := IntTy.u16
@[export sl_int_U32] def u32 := IntTy.u32
@[export sl_int_U64] def u64 := IntTy.u64
@[export sl_int_Usize] def usize := IntTy.usize

@[export sl_parameter] def parameter (ty : Ty) : Local := ⟨ty, .parameter⟩
@[export sl_vacant_parameter] def vacantParameter (ty : Ty) (err : Nat) : Local :=
  ⟨ty, .vacantParameter err⟩
@[export sl_binding_local] def binding (ty : Ty) : Local := ⟨ty, .binding⟩
@[export sl_temporary] def temporary (ty : Ty) : Local := ⟨ty, .temporary⟩
@[export sl_return_local] def result (ty : Ty) : Local := ⟨ty, .returnValue⟩

@[export sl_unary_Not] def not := UnaryOp.not
@[export sl_unary_BitNot] def bitNot := UnaryOp.bitNot
@[export sl_unary_Neg] def neg := UnaryOp.neg
@[export sl_unary_Plus] def plus := UnaryOp.plus

@[export sl_binary_Add] def add := BinaryOp.add
@[export sl_binary_Sub] def sub := BinaryOp.sub
@[export sl_binary_Mul] def mul := BinaryOp.mul
@[export sl_binary_Div] def div := BinaryOp.div
@[export sl_binary_Remainder] def remainder := BinaryOp.remainder
@[export sl_binary_BitAnd] def bitAnd := BinaryOp.bitAnd
@[export sl_binary_BitXor] def bitXor := BinaryOp.bitXor
@[export sl_binary_BitOr] def bitOr := BinaryOp.bitOr
@[export sl_binary_Shl] def shl := BinaryOp.shl
@[export sl_binary_Shr] def shr := BinaryOp.shr
@[export sl_binary_Eq] def eq := BinaryOp.eq
@[export sl_binary_Ne] def ne := BinaryOp.ne
@[export sl_binary_Lt] def lt := BinaryOp.lt
@[export sl_binary_Le] def le := BinaryOp.le
@[export sl_binary_Gt] def gt := BinaryOp.gt
@[export sl_binary_Ge] def ge := BinaryOp.ge

@[export sl_reason_ScopeExit] def scopeExit := CleanupReason.scopeExit
@[export sl_reason_AssignmentOverwrite] def overwrite := CleanupReason.assignmentOverwrite
@[export sl_reason_ExplicitDrop] def explicitDrop := CleanupReason.explicitDrop
@[export sl_reason_Break] def onBreak := CleanupReason.break
@[export sl_reason_Continue] def onContinue := CleanupReason.continue
@[export sl_reason_Return] def onReturn := CleanupReason.return
@[export sl_reason_ErrorReturn] def errorReturn := CleanupReason.errorReturn
@[export sl_reason_Temporary] def temp := CleanupReason.temporary
@[export sl_reason_LastUse] def lastUse := CleanupReason.lastUse

@[export sl_float_F32] def f32 := FloatTy.f32
@[export sl_float_F64] def f64 := FloatTy.f64
@[export sl_type_float] def typeFloat := Ty.float
@[export sl_num_int] def numInt := NumTy.int
@[export sl_num_float] def numFloat := NumTy.float
@[export sl_value_float] def valueFloat (ty : FloatTy) (bits : UInt64) :=
  Value.float ty bits.toNat
@[export sl_type_int] def typeInt := Ty.int
@[export sl_type_bool] def typeBool := Ty.bool
@[export sl_type_unit] def typeUnit := Ty.unit
@[export sl_type_never] def typeNever := Ty.never
@[export sl_value_int] def valueInt (ty : IntTy) (bits : UInt64) :=
  Value.int ty (ty.fromBits bits.toNat)
@[export sl_value_bool] def valueBool := Value.bool
@[export sl_value_unit] def valueUnit := Value.unit
@[export sl_operand_local] def operandLocal := Operand.local
@[export sl_operand_constant] def operandConstant := Operand.constant

@[export sl_mode_Shared] def modeShared := RefMode.shared
@[export sl_mode_Exclusive] def modeExclusive := RefMode.exclusive
@[export sl_type_ref] def typeRef := RefMode.ty
@[export sl_type_array] def typeArray := Ty.array
@[export sl_type_box] def typeBox := Ty.boxed
@[export sl_value_array] def valueArray := Value.array
@[export sl_value_box] def valueBox := Value.boxed
@[export sl_frozen_slice] def frozenSlice := Value.frozenSlice
@[export sl_unique] def unique := Value.unique
@[export sl_unique_slice] def uniqueSlice := Value.uniqueSlice
@[export sl_projection_deref] def dereference := Projection.dereference
@[export sl_projection_slice] def subslice := Projection.subslice
@[export sl_borrow] def borrow := Op.borrow
@[export sl_assumption_Disjoint] def disjoint := AssumptionKind.disjoint
@[export sl_assumption_Target] def targetAssumption := AssumptionKind.target
@[export sl_assumption_Initialized] def initializedAssumption := AssumptionKind.initialized
@[export sl_assumption] def makeAssumption := Assumption.mk
@[export sl_assumed_borrow] def assumedBorrow := Op.assumedBorrow
@[export sl_assumed_read] def assumedRead := Op.assumedRead
@[export sl_type_aggregate] def typeAggregate := Ty.aggregate
@[export sl_layout_array] def layoutArray := Layout.inlineArray
@[export sl_layout_tuple] def layoutTuple := Layout.tuple
@[export sl_layout_record] def layoutRecord := Layout.record
@[export sl_layout_callable] def layoutCallable := Layout.callable
@[export sl_layout_enum] def layoutEnum := Layout.enumTy
@[export sl_field_decl] def fieldDecl (id : Nat) (ty : Ty) := (id, ty)
@[export sl_variant_decl] def variantDecl (id : Nat) (fields : List Ty) := (id, fields)
@[export sl_projection_index] def projectionIndex := Projection.index
@[export sl_projection_cursor] def projectionCursor := Projection.indexCursor
@[export sl_projection_field] def projectionField := Projection.field
@[export sl_projection_tuple] def projectionTuple := Projection.tupleField
@[export sl_projection_variant] def projectionVariant := Projection.variantPayload
@[export sl_place] def place := Place.mk
@[export sl_tag] def tag (v : Nat) := some v
@[export sl_no_tag] def noTag : Option Nat := none
@[export sl_value_aggregate] def valueAggregate := Value.aggregate
@[export sl_fields_nil] def nil := Fields.nil
@[export sl_fields_vacant] def vacant := Fields.vacant
@[export sl_fields_present] def present := Fields.present

@[export sl_storage_live] def storageLive := Op.storageLive
@[export sl_storage_dead] def storageDead := Op.storageDead
@[export sl_check_place] def checkPlace := Op.checkPlace
@[export sl_constant] def constant := Op.constant
@[export sl_copy] def copy := Op.copy
@[export sl_move_value] def move := Op.move
@[export sl_construct] def construct := Op.construct
@[export sl_unary] def unary := Op.unary
@[export sl_binary] def binary := Op.binary
@[export sl_convert] def convert := Op.convert
@[export sl_store] def store := Op.store
@[export sl_drop_value] def drop := Op.drop
@[export sl_cleanup] def cleanup := Op.cleanup

@[export sl_goto_block] def goto := Runtime.Term.goto
@[export sl_branch] def branch := Runtime.Term.branch
@[export sl_switch_tag] def switchTag := Runtime.Term.switchTag
@[export sl_target] def target (variant block : Nat) := (variant, block)
@[export sl_call] def call := Runtime.Term.call
@[export sl_direct] def direct := Runtime.Target.direct
@[export sl_invoke] def invoke := Runtime.Target.callable
@[export sl_intrinsic] def intrinsic := Runtime.Target.intrinsic
@[export sl_generator_constructor] def generatorConstructor := Runtime.Target.generatorConstructor
@[export sl_generator_resume] def generatorResume := Runtime.Target.generatorResume
@[export sl_spawn] def spawn := Runtime.Target.spawn
@[export sl_spawn_in] def spawnIn := Runtime.Target.spawnIn
@[export sl_join] def join := Runtime.Target.join
@[export sl_suspend] def suspend := Runtime.Term.suspend
@[export sl_complete_generator] def completeGenerator := Runtime.Term.completeGenerator
@[export sl_ret] def ret := Runtime.Term.ret
@[export sl_abort] def abort := Runtime.Term.abort
@[export sl_unreachable] def unreachable := Runtime.Term.unreachable

@[export sl_builtin_Array] def builtinArray := Runtime.Intrinsic.array
@[export sl_builtin_Len] def builtinLen := Runtime.Intrinsic.len
@[export sl_builtin_Push] def builtinPush := Runtime.Intrinsic.push
@[export sl_builtin_AppendBytes] def builtinAppendBytes := Runtime.Intrinsic.appendBytes
@[export sl_builtin_Remove] def builtinRemove := Runtime.Intrinsic.remove
@[export sl_builtin_Clear] def builtinClear := Runtime.Intrinsic.clear
@[export sl_builtin_Boxed] def builtinBoxed := Runtime.Intrinsic.boxed
@[export sl_builtin_Unbox] def builtinUnbox := Runtime.Intrinsic.unbox
@[export sl_builtin_MatrixFromValues] def builtinMatrixFromValues := Runtime.Intrinsic.matrixFromValues
@[export sl_builtin_MatrixRows] def builtinMatrixRows := Runtime.Intrinsic.matrixRows
@[export sl_builtin_RowCount] def builtinRowCount := Runtime.Intrinsic.rowCount
@[export sl_builtin_ColumnCount] def builtinColumnCount := Runtime.Intrinsic.columnCount
@[export sl_builtin_SplitRows] def builtinSplitRows := Runtime.Intrinsic.splitRows
@[export sl_builtin_TakeRow] def builtinTakeRow := Runtime.Intrinsic.takeRow
@[export sl_builtin_AppendRows] def builtinAppendRows := Runtime.Intrinsic.appendRows
@[export sl_builtin_TryRowLayout] def builtinTryRowLayout := Runtime.Intrinsic.tryRowLayout
@[export sl_builtin_ElementMut] def builtinElementMut := Runtime.Intrinsic.elementMut
@[export sl_builtin_RecombineRows] def builtinRecombineRows := Runtime.Intrinsic.recombineRows
@[export sl_builtin_BitCast] def builtinBitCast := Runtime.Intrinsic.bitCast
@[export sl_builtin_ParseI64] def builtinParseI64 := Runtime.Intrinsic.parseI64
@[export sl_builtin_Abort] def builtinAbort := Runtime.Intrinsic.abort
@[export sl_builtin_SplitAt] def builtinSplitAt := Runtime.Intrinsic.splitAt
@[export sl_builtin_RecombineSlices] def builtinRecombineSlices := Runtime.Intrinsic.recombineSlices
@[export sl_builtin_Strided] def builtinStrided := Runtime.Intrinsic.strided
@[export sl_builtin_StridedMut] def builtinStridedMut := Runtime.Intrinsic.stridedMut
@[export sl_builtin_StridedLen] def builtinStridedLen := Runtime.Intrinsic.stridedLen
@[export sl_builtin_StridedStride] def builtinStridedStride := Runtime.Intrinsic.stridedStride
@[export sl_builtin_StridedSelect] def builtinStridedSelect := Runtime.Intrinsic.stridedSelect
@[export sl_builtin_StridedSelectMut] def builtinStridedSelectMut := Runtime.Intrinsic.stridedSelectMut
@[export sl_builtin_StridedSlice] def builtinStridedSlice := Runtime.Intrinsic.stridedSlice
@[export sl_builtin_StridedSliceMut] def builtinStridedSliceMut := Runtime.Intrinsic.stridedSliceMut
@[export sl_builtin_SplitStrided] def builtinSplitStrided := Runtime.Intrinsic.splitStrided
@[export sl_builtin_LanesMut] def builtinLanesMut := Runtime.Intrinsic.lanesMut
@[export sl_builtin_LaneCount] def builtinLaneCount := Runtime.Intrinsic.laneCount
@[export sl_builtin_SplitLane] def builtinSplitLane := Runtime.Intrinsic.splitLane
@[export sl_builtin_AtomicNew] def builtinAtomicNew := Runtime.Intrinsic.atomicNew
@[export sl_builtin_AtomicLoad] def builtinAtomicLoad := Runtime.Intrinsic.atomicLoad
@[export sl_builtin_AtomicStore] def builtinAtomicStore := Runtime.Intrinsic.atomicStore
@[export sl_builtin_AtomicExchange] def builtinAtomicExchange := Runtime.Intrinsic.atomicExchange
@[export sl_builtin_AtomicCompareExchange] def builtinAtomicCompareExchange := Runtime.Intrinsic.atomicCompareExchange
@[export sl_builtin_AtomicFetchAdd] def builtinAtomicFetchAdd := Runtime.Intrinsic.atomicFetchAdd
@[export sl_builtin_AtomicFetchSub] def builtinAtomicFetchSub := Runtime.Intrinsic.atomicFetchSub
@[export sl_builtin_TaskGroupNew] def builtinTaskGroupNew := Runtime.Intrinsic.taskGroupNew
@[export sl_builtin_TaskGroupWait] def builtinTaskGroupWait := Runtime.Intrinsic.taskGroupWait
@[export sl_builtin_RequestCancel] def builtinRequestCancel := Runtime.Intrinsic.requestCancel
@[export sl_builtin_CancelRequested] def builtinCancelRequested := Runtime.Intrinsic.cancelRequested
@[export sl_builtin_SharedNew] def builtinSharedNew := Runtime.Intrinsic.sharedNew
@[export sl_builtin_SharedRetain] def builtinSharedRetain := Runtime.Intrinsic.sharedRetain
@[export sl_builtin_SharedTryClaim] def builtinSharedTryClaim := Runtime.Intrinsic.sharedTryClaim
@[export sl_builtin_ClaimMut] def builtinClaimMut := Runtime.Intrinsic.claimMut
@[export sl_builtin_SharedPublish] def builtinSharedPublish := Runtime.Intrinsic.sharedPublish
@[export sl_builtin_SharedRelease] def builtinSharedRelease := Runtime.Intrinsic.sharedRelease

@[export sl_generator] def generator := Runtime.Resource.generator
@[export sl_matrix] def matrix := Runtime.Resource.matrix
@[export sl_row_view] def rowView := Runtime.Resource.rowView
@[export sl_atomic] def atomic := Runtime.Resource.atomic
@[export sl_shared] def shared := Runtime.Resource.shared
@[export sl_claim] def claim := Runtime.Resource.claim
@[export sl_task] def task := Runtime.Resource.task
@[export sl_task_group] def taskGroup := Runtime.Resource.taskGroup
@[export sl_builtin_FfiIsNull] def builtinFfiIsNull := Runtime.Intrinsic.ffiIsNull
@[export sl_foreign_handle] def foreignHandle := Runtime.Resource.foreignHandle
@[export sl_ffi_handle] def ffiHandle := FFI.Scalar.handle
@[export sl_ffi_unit] def ffiUnit := FFI.Scalar.unit
@[export sl_ffi_bool] def ffiBool := FFI.Scalar.bool
@[export sl_ffi_int] def ffiInt := FFI.Scalar.int
@[export sl_ffi_float] def ffiFloat := FFI.Scalar.float
@[export sl_ffi_field] def ffiField (name : String) (ty : FFI.Scalar) := (name, ty)
@[export sl_ffi_record] def ffiRecord := FFI.Scalar.record
@[export sl_ffi_array] def ffiArray := FFI.Scalar.array
@[export sl_ffi_ref] def ffiRef := FFI.Param.ref
@[export sl_ffi_slice] def ffiSlice := FFI.Param.slice
@[export sl_ffi_value] def ffiValue := FFI.Param.scalar
@[export sl_ffi_bytes] def ffiBytes := FFI.Param.bytes
@[export sl_ffi_callback] def ffiCallback := FFI.Param.callback
@[export sl_ffi_signature] def ffiSignature := FFI.Signature.mk
@[export sl_ffi_targets] def ffiTargets (slot : Nat) (targets : List Nat) := (slot, targets)

-- A foreign frame owns its arguments for the duration of the call. The
-- ordinary return instruction drops them and resumes the caller.
@[export sl_ffi_body] def ffiBody (symbol : String) (signature : FFI.Signature)
    (targets : List (Nat × List Nat)) (args : List Ty) (ret : Ty) :
    Runtime.Body :=
  let locals := args.map parameter ++ [Bridge.result ret]
  let decl : Runtime.Foreign := ⟨symbol, signature, targets⟩
  ⟨locals, 0, args.length, [⟨[.storageLive args.length], .external decl⟩, ⟨[], .ret⟩]⟩

@[export sl_type_only] def typeOnly := Runtime.Resource.typeOnly
@[export sl_resource] def resource (layout : Nat) (r : Runtime.Resource) := (layout, r)
@[export sl_destructor] def destructor (ty : Ty) (body : Nat) := (ty, body)
@[export sl_tags] def tags := Runtime.Tags.mk
@[export sl_block] def block := Runtime.Block.mk
@[export sl_body] def body := Runtime.Body.mk
@[export sl_location] def location := Location.mk
@[export sl_binding] def bindingName (name : String) (slot : Nat) := (name, slot)
@[export sl_body_info] def bodyInfo := BodyInfo.mk
@[export sl_variant_name] def variantName := VariantName.mk
@[export sl_layout_info] def layoutInfo := LayoutInfo.mk
@[export sl_capture] def capture (bodies : List Runtime.Body) (infos : List BodyInfo)
    (layouts : List Layout) (names : List LayoutInfo) (variants : List VariantName)
    (hooks : List (Ty × Nat)) (resources : List (Nat × Runtime.Resource))
    (tags : Runtime.Tags) : Capture :=
  ⟨⟨bodies, 0, layouts, hooks, resources, tags⟩, infos, names, variants⟩

@[export sl_proof_start] def proofStart := Op.proofStart
@[export sl_proof_assert] def proofAssert := Op.proofAssert

end Bridge
end SomeLang.Compiler
