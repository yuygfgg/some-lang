//! Test-only builder for typed MIR bodies and programs.
//!
//! The builder never lowers source. It lets integration tests register
//! signatures, allocate explicitly typed locals, build CFGs, intern constants,
//! and produce a [`TestProgram`] that can be run through the MIR verifier.

use some_lang::diagnostic::Diagnostic;
use some_lang::ids::{
    BlockId, BodyId, CallSiteId, CleanupSetId, ConstantId, FrameStateId, IdCounter, LocalId,
    PlaceId, ScopeId, SignatureId, SourceRef, Span, TypeDefId, TypeId, VariantId,
};
use some_lang::mir::{
    verify_program, AggregateKind, ArgumentConvention, BasicBlock, BindingMutability, BodyKind,
    CallArgument, CallTarget, CleanupReason, Constant, ConstantPool, FrameState, LocalDecl,
    LocalRole, NumericType, Operation, OperationKind, Place, Projection, ScopeData, Signature,
    SignatureTable, Terminator, TerminatorKind, TypedBody,
};
use some_lang::source::SourceMap;
use some_lang::types::interner::TypeInterner;
use some_lang::types::{FloatType, IntType, ParameterContract, RefMode};

/// A program assembled by [`ProgramBuilder`].
pub struct TestProgram {
    /// Source map used for diagnostics and spans.
    pub sources: SourceMap,
    /// Registered signatures.
    pub signatures: SignatureTable,
    /// Interned constants shared by all bodies.
    pub constants: ConstantPool,
    /// Interned types used by bodies.
    pub types: TypeInterner,
    /// Bodies in construction order.
    pub bodies: Vec<TypedBody>,
}

impl TestProgram {
    /// Resolve a body by ID.
    pub fn body(&self, id: BodyId) -> Option<&TypedBody> {
        self.bodies.iter().find(|body| body.id == id)
    }

    /// Resolve a signature by ID.
    pub fn signature(&self, id: SignatureId) -> Option<&Signature> {
        self.signatures.get(id)
    }

    /// Resolve a constant by ID.
    pub fn constant(&self, id: ConstantId) -> Option<&Constant> {
        self.constants.get(id)
    }

    /// Verify the bodies with the program's signatures, types, and constants.
    pub fn verify(&self) -> Vec<Diagnostic> {
        let bodies: Vec<&TypedBody> = self.bodies.iter().collect();
        verify_program(&bodies, &self.signatures, &self.types, &self.constants)
    }
}

/// Builds several typed bodies that share signatures, types, and constants.
pub struct ProgramBuilder {
    sources: SourceMap,
    file: some_lang::ids::FileId,
    next_offset: u32,
    signatures: SignatureTable,
    constants: ConstantPool,
    types: TypeInterner,
    body_counter: IdCounter<BodyId>,
    bodies: Vec<TypedBody>,
}

impl ProgramBuilder {
    /// Create an empty program builder with a synthetic source file.
    pub fn new() -> Self {
        let mut sources = SourceMap::new();
        let file = sources
            .add_file("mir-builder.lang", "")
            .expect("create builder source file");
        Self {
            sources,
            file,
            next_offset: 0,
            signatures: SignatureTable::new(),
            constants: ConstantPool::new(),
            types: TypeInterner::new(),
            body_counter: IdCounter::new(),
            bodies: Vec::new(),
        }
    }

    /// Borrow the source map.
    pub fn sources(&self) -> &SourceMap {
        &self.sources
    }

    /// Borrow the type interner.
    pub fn types(&self) -> &TypeInterner {
        &self.types
    }

    /// Mutably borrow the type interner.
    pub fn types_mut(&mut self) -> &mut TypeInterner {
        &mut self.types
    }

    /// Determine the next deterministic source reference.
    pub fn source(&mut self) -> SourceRef {
        let start = self.next_offset;
        self.next_offset = self.next_offset.saturating_add(1);
        SourceRef::new(Span::new(self.file, start, start.saturating_add(1)))
    }

    /// Register a complete signature.
    pub fn add_signature(&mut self, signature: Signature) -> SignatureId {
        self.signatures
            .alloc(signature)
            .expect("signature ID space exhausted")
    }

    /// Register a non-generic signature and return its ID.
    pub fn register_signature(
        &mut self,
        parameters: Vec<ParameterContract>,
        result: TypeId,
        kind: BodyKind,
    ) -> SignatureId {
        self.add_signature(Signature::simple(parameters, result, kind))
    }

    /// Register a generator signature with an explicit yielded type.
    pub fn register_generator_signature(
        &mut self,
        parameters: Vec<ParameterContract>,
        result: TypeId,
        yielded: TypeId,
    ) -> SignatureId {
        self.add_signature(Signature::new(
            parameters,
            result,
            BodyKind::Generator,
            Vec::new(),
            Some(yielded),
        ))
    }

    /// Intern an arbitrary constant.
    pub fn add_constant(&mut self, constant: Constant) -> ConstantId {
        self.constants
            .alloc(constant)
            .expect("constant ID space exhausted")
    }

    /// Intern an integer constant.
    pub fn int_constant(&mut self, ty: TypeId, bits: u128) -> ConstantId {
        self.constants
            .int(ty, bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a Boolean constant.
    pub fn bool_constant(&mut self, value: bool) -> ConstantId {
        self.constants
            .bool(value)
            .expect("constant ID space exhausted")
    }

    /// Intern the unit constant.
    pub fn unit_constant(&mut self) -> ConstantId {
        self.constants.unit().expect("constant ID space exhausted")
    }

    /// Intern a binary32 bit pattern.
    pub fn f32_bits_constant(&mut self, bits: u32) -> ConstantId {
        self.constants
            .f32_bits(bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a binary64 bit pattern.
    pub fn f64_bits_constant(&mut self, bits: u64) -> ConstantId {
        self.constants
            .f64_bits(bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a byte-string constant.
    pub fn byte_string_constant(&mut self, bytes: &[u8]) -> ConstantId {
        self.constants
            .byte_string(bytes)
            .expect("constant ID space exhausted")
    }

    /// Intern a primitive integer type.
    pub fn integer_type(&mut self, ty: IntType) -> TypeId {
        self.types.integer(ty)
    }

    /// Intern a primitive floating type.
    pub fn float_type(&mut self, ty: FloatType) -> TypeId {
        self.types.float(ty)
    }

    /// Intern the Boolean type.
    pub fn bool_type(&mut self) -> TypeId {
        self.types.bool()
    }

    /// Intern the void type.
    pub fn void_type(&mut self) -> TypeId {
        self.types.void()
    }

    /// Intern a tuple type.
    pub fn tuple_type(&mut self, elements: Vec<TypeId>) -> TypeId {
        self.types.tuple(elements)
    }

    /// Intern a nominal type.
    pub fn nominal_type(&mut self, definition: TypeDefId, arguments: Vec<TypeId>) -> TypeId {
        self.types.nominal(definition, arguments)
    }

    /// Intern a reference type.
    pub fn reference_type(&mut self, mode: RefMode, target: TypeId) -> TypeId {
        self.types.reference(mode, target)
    }

    /// Intern a slice type.
    pub fn slice_type(&mut self, element: TypeId) -> TypeId {
        self.types.slice(element)
    }

    /// Intern an inline array type.
    pub fn inline_array_type(&mut self, element: TypeId, length: u64) -> TypeId {
        self.types.inline_array(element, length)
    }

    /// Start a body builder. The caller must add the finished body.
    pub fn body_builder(&mut self, signature: SignatureId, kind: BodyKind) -> BodyBuilder<'_> {
        let body_id = self.body_counter.alloc().expect("body ID space exhausted");
        let source = self.source();
        BodyBuilder::new(
            body_id,
            signature,
            kind,
            source,
            &self.signatures,
            &mut self.constants,
        )
    }

    /// Build one body and add it to the program.
    pub fn build_body<F>(&mut self, signature: SignatureId, kind: BodyKind, build: F) -> BodyId
    where
        F: for<'b> FnOnce(&mut BodyBuilder<'b>),
    {
        let mut builder = self.body_builder(signature, kind);
        build(&mut builder);
        let body = builder.finish();
        let id = body.id;
        self.add_body(body);
        id
    }

    /// Add an already finished body.
    pub fn add_body(&mut self, body: TypedBody) {
        let id = body.id;
        assert!(
            self.bodies.iter().all(|existing| existing.id != id),
            "duplicate body ID {id}"
        );
        self.bodies.push(body);
    }

    /// Finish the program builder.
    pub fn finish(self) -> TestProgram {
        TestProgram {
            sources: self.sources,
            signatures: self.signatures,
            constants: self.constants,
            types: self.types,
            bodies: self.bodies,
        }
    }
}

impl Default for ProgramBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Builds one typed body with explicit locals, scopes, blocks, and operations.
pub struct BodyBuilder<'a> {
    signatures: &'a SignatureTable,
    constants: &'a mut ConstantPool,
    body_id: BodyId,
    signature: SignatureId,
    kind: BodyKind,
    file: some_lang::ids::FileId,
    next_offset: u32,
    root_scope: ScopeId,
    locals: some_lang::support::Arena<LocalId, LocalDecl<TypeId>>,
    places: some_lang::support::Arena<PlaceId, Place>,
    blocks: some_lang::support::Arena<BlockId, BasicBlock<Operation>>,
    scopes: some_lang::support::Arena<ScopeId, ScopeData>,
    entry: Option<BlockId>,
    return_local: Option<LocalId>,
    current: Option<BlockId>,
}

impl<'a> BodyBuilder<'a> {
    fn new(
        body_id: BodyId,
        signature: SignatureId,
        kind: BodyKind,
        source: SourceRef,
        signatures: &'a SignatureTable,
        constants: &'a mut ConstantPool,
    ) -> Self {
        let mut scopes = some_lang::support::Arena::new();
        let root_scope = scopes
            .alloc(ScopeData::new(None, None))
            .expect("scope ID space exhausted");
        Self {
            signatures,
            constants,
            body_id,
            signature,
            kind,
            file: source.primary.file,
            next_offset: source.primary.start,
            root_scope,
            locals: some_lang::support::Arena::new(),
            places: some_lang::support::Arena::new(),
            blocks: some_lang::support::Arena::new(),
            scopes,
            entry: None,
            return_local: None,
            current: None,
        }
    }

    /// The body ID assigned by the program builder.
    pub fn body_id(&self) -> BodyId {
        self.body_id
    }

    /// The body's signature ID.
    pub fn signature_id(&self) -> SignatureId {
        self.signature
    }

    /// The body kind.
    pub fn kind(&self) -> BodyKind {
        self.kind
    }

    /// The automatically created root scope.
    pub fn root_scope(&self) -> ScopeId {
        self.root_scope
    }

    /// Resolve the body's signature.
    pub fn signature(&self) -> Option<&Signature> {
        self.signatures.get(self.signature)
    }

    /// Determine the next deterministic source reference.
    pub fn source(&mut self) -> SourceRef {
        let start = self.next_offset;
        self.next_offset = self.next_offset.saturating_add(1);
        SourceRef::new(Span::new(self.file, start, start.saturating_add(1)))
    }

    /// Allocate a lexical scope.
    pub fn scope(&mut self, parent: Option<ScopeId>, cleanup_set: Option<CleanupSetId>) -> ScopeId {
        self.scopes
            .alloc(ScopeData::new(parent, cleanup_set))
            .expect("scope ID space exhausted")
    }

    /// Allocate a local with an explicit type, scope, role, and mutability.
    pub fn local(
        &mut self,
        ty: TypeId,
        scope: ScopeId,
        role: LocalRole,
        binding_mutability: BindingMutability,
    ) -> LocalId {
        let source = self.source();
        self.locals
            .alloc(LocalDecl::new(ty, source, scope, role, binding_mutability))
            .expect("local ID space exhausted")
    }

    /// Allocate an immutable parameter local.
    pub fn parameter(&mut self, ty: TypeId, scope: ScopeId) -> LocalId {
        self.local(
            ty,
            scope,
            LocalRole::Parameter,
            BindingMutability::Immutable,
        )
    }

    /// Allocate a mutable source binding.
    pub fn binding(&mut self, ty: TypeId, scope: ScopeId) -> LocalId {
        self.local(ty, scope, LocalRole::Binding, BindingMutability::Mutable)
    }

    /// Allocate a mutable compiler temporary.
    pub fn temporary(&mut self, ty: TypeId, scope: ScopeId) -> LocalId {
        self.local(ty, scope, LocalRole::Temporary, BindingMutability::Mutable)
    }

    /// Allocate the return local and mark it as the body's return carrier.
    pub fn return_local(&mut self, ty: TypeId, scope: ScopeId) -> LocalId {
        let local = self.local(ty, scope, LocalRole::Return, BindingMutability::Immutable);
        self.return_local = Some(local);
        local
    }

    /// Set an existing local as the body's return carrier.
    pub fn set_return_local(&mut self, local: LocalId) {
        self.return_local = Some(local);
    }

    /// Allocate a place with an explicit projection path.
    pub fn place(&mut self, base: LocalId, projections: Vec<Projection>) -> PlaceId {
        self.places
            .alloc(Place::new(base, projections))
            .expect("place ID space exhausted")
    }

    /// Allocate a direct place that names only a local.
    pub fn direct_place(&mut self, base: LocalId) -> PlaceId {
        self.place(base, Vec::new())
    }

    /// Allocate a block, select it, and make it the entry when it is first.
    pub fn block(&mut self) -> BlockId {
        let block = BasicBlock::new(Terminator::new(
            SourceRef::new(Span::synthetic()),
            TerminatorKind::Unreachable,
        ));
        let id = self.blocks.alloc(block).expect("block ID space exhausted");
        if self.entry.is_none() {
            self.entry = Some(id);
        }
        self.current = Some(id);
        id
    }

    /// Select the block that subsequent emissions target.
    pub fn set_current(&mut self, block: BlockId) {
        assert!(
            self.blocks.get(block).is_some(),
            "selected block is missing"
        );
        self.current = Some(block);
    }

    /// The currently selected block.
    pub fn current_block(&self) -> Option<BlockId> {
        self.current
    }

    /// Set the body entry block.
    pub fn set_entry(&mut self, block: BlockId) {
        assert!(self.blocks.get(block).is_some(), "entry block is missing");
        self.entry = Some(block);
    }

    /// Push one operation into the current block.
    pub fn emit(&mut self, kind: OperationKind) {
        let block = self.current.expect("no current block for operation");
        let source = self.source();
        self.blocks
            .get_mut(block)
            .expect("current block is missing")
            .operations
            .push(Operation::new(source, kind));
    }

    /// Replace the current block's terminator.
    pub fn terminate(&mut self, kind: TerminatorKind) {
        let block = self.current.expect("no current block for terminator");
        let source = self.source();
        self.blocks
            .get_mut(block)
            .expect("current block is missing")
            .terminator = Terminator::new(source, kind);
    }

    /// Replace one block's terminator.
    pub fn terminate_block(&mut self, block: BlockId, kind: TerminatorKind) {
        let source = self.source();
        self.blocks
            .get_mut(block)
            .expect("terminator block is missing")
            .terminator = Terminator::new(source, kind);
    }

    /// Emit `StorageLive`.
    pub fn emit_storage_live(&mut self, local: LocalId) {
        self.emit(OperationKind::StorageLive(local));
    }

    /// Emit `StorageDead`.
    pub fn emit_storage_dead(&mut self, local: LocalId) {
        self.emit(OperationKind::StorageDead(local));
    }

    /// Emit `ResolvePlace`.
    pub fn emit_resolve_place(&mut self, source: PlaceId, handle: LocalId) {
        self.emit(OperationKind::ResolvePlace { source, handle });
    }

    /// Emit `Constant`.
    pub fn emit_constant(&mut self, value: ConstantId, destination: PlaceId) {
        self.emit(OperationKind::Constant { value, destination });
    }

    /// Emit `Copy`.
    pub fn emit_copy(&mut self, source: PlaceId, destination: PlaceId) {
        self.emit(OperationKind::Copy {
            source,
            destination,
        });
    }

    /// Emit `Move`.
    pub fn emit_move(&mut self, source: PlaceId, destination: PlaceId) {
        self.emit(OperationKind::Move {
            source,
            destination,
        });
    }

    /// Emit `Borrow`.
    pub fn emit_borrow(&mut self, source: PlaceId, mode: RefMode, destination: PlaceId) {
        self.emit(OperationKind::Borrow {
            source,
            mode,
            destination,
        });
    }

    /// Emit `Construct`.
    pub fn emit_construct(
        &mut self,
        kind: AggregateKind,
        fields: Vec<some_lang::mir::Operand>,
        destination: PlaceId,
    ) {
        self.emit(OperationKind::Construct {
            kind,
            fields,
            destination,
        });
    }

    /// Emit `Unary`.
    pub fn emit_unary(
        &mut self,
        op: some_lang::mir::UnaryOp,
        argument: some_lang::mir::Operand,
        destination: PlaceId,
    ) {
        self.emit(OperationKind::Unary {
            op,
            argument,
            destination,
        });
    }

    /// Emit `Binary`.
    pub fn emit_binary(
        &mut self,
        op: some_lang::mir::BinaryOp,
        left: some_lang::mir::Operand,
        right: some_lang::mir::Operand,
        destination: PlaceId,
    ) {
        self.emit(OperationKind::Binary {
            op,
            left,
            right,
            destination,
        });
    }

    /// Emit `Convert`.
    pub fn emit_convert(
        &mut self,
        argument: some_lang::mir::Operand,
        target: NumericType,
        destination: PlaceId,
    ) {
        self.emit(OperationKind::Convert {
            argument,
            target,
            destination,
        });
    }

    /// Emit `Store`.
    pub fn emit_store(&mut self, destination: LocalId, incoming: some_lang::mir::Operand) {
        self.emit(OperationKind::Store {
            destination,
            incoming,
        });
    }

    /// Emit `Drop`.
    pub fn emit_drop(&mut self, target: PlaceId, reason: CleanupReason) {
        self.emit(OperationKind::Drop { target, reason });
    }

    /// Emit `Cleanup`.
    pub fn emit_cleanup(&mut self, set: CleanupSetId, reason: CleanupReason) {
        self.emit(OperationKind::Cleanup { set, reason });
    }

    /// Intern an integer constant on this body's shared pool.
    pub fn int_constant(&mut self, ty: TypeId, bits: u128) -> ConstantId {
        self.constants
            .int(ty, bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a Boolean constant on this body's shared pool.
    pub fn bool_constant(&mut self, value: bool) -> ConstantId {
        self.constants
            .bool(value)
            .expect("constant ID space exhausted")
    }

    /// Intern the unit constant on this body's shared pool.
    pub fn unit_constant(&mut self) -> ConstantId {
        self.constants.unit().expect("constant ID space exhausted")
    }

    /// Intern a binary32 bit pattern on this body's shared pool.
    pub fn f32_bits_constant(&mut self, bits: u32) -> ConstantId {
        self.constants
            .f32_bits(bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a binary64 bit pattern on this body's shared pool.
    pub fn f64_bits_constant(&mut self, bits: u64) -> ConstantId {
        self.constants
            .f64_bits(bits)
            .expect("constant ID space exhausted")
    }

    /// Intern a byte-string constant on this body's shared pool.
    pub fn byte_string_constant(&mut self, bytes: &[u8]) -> ConstantId {
        self.constants
            .byte_string(bytes)
            .expect("constant ID space exhausted")
    }

    /// Terminate the current block with `Goto`.
    pub fn goto(&mut self, target: BlockId) {
        self.terminate(TerminatorKind::Goto(target));
    }

    /// Terminate the current block with `Branch`.
    pub fn branch(
        &mut self,
        condition: some_lang::mir::Operand,
        then_block: BlockId,
        else_block: BlockId,
    ) {
        self.terminate(TerminatorKind::Branch {
            condition,
            then_block,
            else_block,
        });
    }

    /// Terminate the current block with `SwitchTag`.
    pub fn switch_tag(&mut self, value: PlaceId, targets: Vec<(VariantId, BlockId)>) {
        self.terminate(TerminatorKind::SwitchTag { value, targets });
    }

    /// Terminate the current block with a non-generic `Call`.
    pub fn call(
        &mut self,
        site: CallSiteId,
        target: CallTarget,
        arguments: Vec<CallArgument>,
        destination: PlaceId,
        continuation: BlockId,
    ) {
        self.call_with_type_args(
            site,
            target,
            arguments,
            destination,
            continuation,
            Vec::new(),
        );
    }

    /// Terminate the current block with a `Call` carrying generic type arguments.
    pub fn call_with_type_args(
        &mut self,
        site: CallSiteId,
        target: CallTarget,
        arguments: Vec<CallArgument>,
        destination: PlaceId,
        continuation: BlockId,
        type_arguments: Vec<TypeId>,
    ) {
        self.terminate(TerminatorKind::Call {
            site,
            target,
            arguments,
            destination,
            continuation,
            type_arguments,
        });
    }

    /// Terminate the current block with `Return`.
    pub fn return_(&mut self) {
        self.terminate(TerminatorKind::Return);
    }

    /// Terminate the current block with `Suspend`.
    pub fn suspend(
        &mut self,
        yielded: some_lang::mir::Operand,
        state: FrameStateId,
        continuation: BlockId,
    ) {
        self.terminate(TerminatorKind::Suspend {
            yielded,
            state,
            continuation,
        });
    }

    /// Terminate the current block with `CompleteGenerator`.
    pub fn complete_generator(&mut self) {
        self.terminate(TerminatorKind::CompleteGenerator);
    }

    /// Terminate the current block with `Abort`.
    pub fn abort(&mut self) {
        self.terminate(TerminatorKind::Abort);
    }

    /// Terminate the current block with `Unreachable`.
    pub fn unreachable(&mut self) {
        self.terminate(TerminatorKind::Unreachable);
    }

    /// Finish the body.
    pub fn finish(self) -> TypedBody {
        TypedBody {
            id: self.body_id,
            signature: self.signature,
            kind: self.kind,
            locals: self.locals,
            places: self.places,
            blocks: self.blocks,
            scopes: self.scopes,
            entry: self.entry.expect("body entry block was not set"),
            return_local: self.return_local.expect("body return local was not set"),
        }
    }
}

/// Construct a frame layout value without running preparation.
pub fn frame_layout(
    generator: BodyId,
    constructor_entry: FrameStateId,
    completed_state: FrameStateId,
    states: Vec<FrameState>,
) -> some_lang::mir::FrameLayout {
    let mut layout =
        some_lang::mir::FrameLayout::new(generator, constructor_entry, completed_state);
    layout.states = states;
    layout
}

/// Construct a call argument that passes a local by value.
pub fn value_argument(operand: some_lang::mir::Operand) -> CallArgument {
    CallArgument {
        operand,
        convention: ArgumentConvention::Value,
    }
}
