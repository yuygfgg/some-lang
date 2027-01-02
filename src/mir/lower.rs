//! Lowering from the AST to draft MIR.
//!
//! Lowering walks each function body exactly once. Names are resolved with
//! [`ScopeStack`], type constraints are emitted to [`TypeInference`], and every
//! effect becomes an explicit MIR operation or a compact unresolved request.
//! Finalization, frame preparation, and execution are deliberately out of scope.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode, ResourceLimitCode, TypeCode};
use crate::frontend::assumption::AssumptionAccess;
use crate::frontend::ast::{self, PatternKind, StmtKind};
use crate::frontend::resolve::{
    let_mutability, BindingId, BindingKind, BindingMutability as ResolveMutability,
    ClosureCaptures, ExplicitCaptureInput, Resolution, ScopeStack,
};
use crate::frontend::token::{IntBase, PrimitiveType};
use crate::ids::{
    BlockId, BodyId, CallSiteId, CleanupSetId, DefId, FrameStateId, GenericParamId, IdCounter,
    LocalId, PlaceId, ProgramPoint, ProofSiteId, ScopeId, SignatureId, SourceRef, Span, TypeId,
};
use crate::mir::body::{
    AggregateKind, ArgumentConvention, BasicBlock, BindingMutability, BodyKind, CallArgument,
    CallTarget, CleanupReason, LocalDecl, LocalRole, NumericType as MirNumericType, OperationKind,
    ScopeData, Signature, SignatureTable, Terminator, TerminatorKind,
};
use crate::mir::draft::{
    BodyRequests, DraftBody, DraftFrameState, DraftGenerator, DraftOperation, DraftProgram,
    UnresolvedOp,
};
use crate::mir::patterns::{is_irrefutable, DeferredMatch, PatternMode};
use crate::mir::{Assumption, AssumptionKind, ConstantPool, Operand, Place, Projection};
use crate::support::Arena;
use crate::types::definitions::{
    resolve_ast_type, BuiltinType, DeclaredSignature, Definitions, ValueDef, ValueKind,
};
use crate::types::infer::{
    ExpectedSource, InferenceResult, LiteralInfo, RequestKey as InferRequestKey, TypeInference,
    TypeTerm,
};
use crate::types::prelude::IntrinsicKind;
use crate::types::{
    FloatType, IntType, InternalType, ParameterContract, ReadMode, RefMode, TypeInterner, TypeKind,
};

/// Default maximum expression/block nesting accepted by lowering.
pub const DEFAULT_MAX_LOWER_DEPTH: usize = 256;

fn declare_runtime_signature(
    definitions: &Definitions,
    id: SignatureId,
    signature: &Signature,
    def_id: DefId,
    span: Option<Span>,
    closure: bool,
) {
    // Analysis indexes closure parameters without the hidden environment port,
    // so publish the source parameters only for closure bodies.
    let parameters = if closure {
        signature.parameters.iter().skip(1).copied().collect()
    } else {
        signature.parameters.clone()
    };
    definitions.register_runtime_signature(DeclaredSignature {
        id,
        def_id,
        parameters,
        result: signature.result,
        kind: match signature.kind {
            BodyKind::Generator => ValueKind::Generator,
            _ => ValueKind::Function,
        },
        generics: signature.generic_params.clone(),
        yielded: signature.yielded,
        span,
    });
}

/// The result of lowering one source file.
#[derive(Debug, Clone)]
pub struct LowerOutput {
    /// The draft program, including allocation-order signatures and constants.
    pub program: DraftProgram,
    /// All lowering and per-body inference diagnostics.
    pub diagnostics: Vec<Diagnostic>,
}

impl LowerOutput {
    /// True when lowering produced no diagnostics and all inference is complete.
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty() && self.program.inference_is_ok()
    }
}

/// Lower every source `fn` and `gen` body into draft MIR.
///
/// Lowering records closure metadata in the definitions. It fills the
/// caller's signature table and constant pool, then moves both tables
/// into the returned program.
pub fn lower_program(
    file: &ast::File,
    definitions: &mut Definitions,
    types: &mut TypeInterner,
    signatures: &mut SignatureTable,
    constants: &mut ConstantPool,
) -> LowerOutput {
    lower_selected(file, definitions, types, signatures, constants, |_| true)
}

/// Use the same signature table and inference rules for intact siblings.
/// Never expose a draft with missing bodies to finalization or verification.
pub(crate) fn diagnose_bodies(
    file: &ast::File,
    definitions: &Definitions,
    types: &mut TypeInterner,
    failed: &BTreeSet<usize>,
) -> Vec<Diagnostic> {
    lower_selected(
        file,
        definitions,
        types,
        &mut SignatureTable::new(),
        &mut ConstantPool::new(),
        |index| !failed.contains(&index),
    )
    .diagnostics
}

fn lower_selected(
    file: &ast::File,
    definitions: &Definitions,
    types: &mut TypeInterner,
    signatures: &mut SignatureTable,
    constants: &mut ConstantPool,
    include: impl Fn(usize) -> bool,
) -> LowerOutput {
    let mut diagnostics = Vec::new();
    let mut bodies = Vec::new();
    let mut requests = Vec::new();
    let mut signature_of = BTreeMap::new();
    let mut body_of = BTreeMap::new();
    let mut body_signatures = BTreeMap::new();
    let mut next_cleanup_set = 0_u32;
    let mut saved_assignments = Vec::new();
    let mut plan = Vec::new();

    // Resolve every declaration header first so a body can call a function that
    // is declared later in the file. Body and signature IDs are still assigned
    // in the same declaration order as before.
    for (index, item) in file.items.iter().enumerate() {
        let Some((name, params, _body, span)) = callable_item(item) else {
            continue;
        };
        let Some(value) = definitions.value(name) else {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("declaration `{name}` is not present in collected definitions"),
                span,
            ));
            continue;
        };
        if value.span != item.span || value.intrinsic.is_some() {
            continue;
        }
        if signature_of.contains_key(&value.def_id) {
            continue;
        }

        validate_vacancy_parameters(types, definitions, value, params, &mut diagnostics);

        let kind = match value.kind {
            ValueKind::Function => BodyKind::Function,
            ValueKind::Generator => BodyKind::Generator,
        };
        let parameters = value
            .params
            .iter()
            .map(|parameter| ParameterContract {
                passing_type: parameter.ty,
                permits_vacancy_on_error: parameter.vacant,
            })
            .collect();
        let generics = value.generics.iter().map(|generic| generic.id).collect();
        let signature = Signature::new(parameters, value.result, kind, generics, value.yielded);
        let signature_id = match signatures.alloc(signature.clone()) {
            Ok(id) => id,
            Err(error) => {
                diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    span,
                ));
                continue;
            }
        };
        declare_runtime_signature(
            definitions,
            signature_id,
            &signature,
            value.def_id,
            Some(span),
            false,
        );

        let body_id = definitions.body_id(value.def_id);
        signature_of.insert(value.def_id, signature_id);
        body_of.insert(value.def_id, body_id);
        body_signatures.insert(body_id, signature_id);
        if include(index) {
            plan.push((index, signature_id, body_id));
        }
    }

    let mut closure_ids = ClosureIds {
        next: body_of.len() as u32,
        adapters: BTreeMap::new(),
    };
    let mut scope = ScopeStack::new(definitions);
    for (index, signature_id, body_id) in plan {
        let item = &file.items[index];
        let Some((name, params, body, _span)) = callable_item(item) else {
            continue;
        };
        let Some(value) = definitions.value(name) else {
            continue;
        };
        let model = value.foreign.as_ref().filter(|f| f.default_model).map(|_| {
            crate::frontend::foreign::default_model(
                params,
                !matches!(types.resolve(value.result), TypeKind::Void),
                body.span,
            )
        });
        let (params, body) = match &model {
            Some((params, body)) => (params.as_slice(), body),
            None => (params, body),
        };
        let kind = match value.kind {
            ValueKind::Function => BodyKind::Function,
            ValueKind::Generator => BodyKind::Generator,
        };
        let lowered = lower_body(
            body_id,
            signature_id,
            kind,
            value,
            params,
            body,
            definitions,
            &body_of,
            &body_signatures,
            types,
            constants,
            signatures,
            &mut closure_ids,
            &mut next_cleanup_set,
            &mut saved_assignments,
            &mut scope,
        );
        absorb_lowered(lowered, &mut bodies, &mut requests, &mut diagnostics);
    }

    bodies.sort_by_key(|body| body.id);
    requests.sort_by_key(|requests| requests.body);

    let program = DraftProgram {
        saved_assignments,
        bodies,
        signatures: std::mem::take(signatures),
        constants: std::mem::take(constants),
        requests,
        signature_of,
        body_of,
    };
    LowerOutput {
        program,
        diagnostics,
    }
}

/// Validate the source-level `vacant` parameter marker.
///
/// Vacancy is contract metadata, not a reference constructor. It is only
/// meaningful on a reference parameter of a callable whose result is `Result`.
fn validate_vacancy_parameters(
    types: &TypeInterner,
    definitions: &Definitions,
    value: &ValueDef,
    params: &[ast::Parameter],
    diagnostics: &mut Vec<Diagnostic>,
) {
    for (index, parameter) in value.params.iter().enumerate() {
        if !parameter.vacant {
            continue;
        }
        let span = params
            .get(index)
            .map(|parameter| parameter.name_span)
            .unwrap_or(value.span);
        validate_vacancy_contract(
            types,
            definitions,
            parameter.ty,
            value.result,
            span,
            diagnostics,
        );
    }
}

fn validate_vacancy_contract(
    types: &TypeInterner,
    definitions: &Definitions,
    parameter: TypeId,
    result: TypeId,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if !is_exclusive_reference_type(types, parameter) {
        diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "vacant parameter must be a mutable reference",
                span,
            )
            .with_note("`vacant` is contract metadata on `&mut T`, not a value qualifier"),
        );
    }
    if !is_result_type(types, definitions, result) {
        diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "vacant parameter requires a Result-returning callable",
                span,
            )
            .with_note("only a Result error edge can expose the permitted vacancy"),
        );
    }
}

fn is_result_type(types: &TypeInterner, definitions: &Definitions, ty: TypeId) -> bool {
    matches!(
        types.get(ty),
        Some(TypeKind::Nominal { definition, .. })
            if definitions
                .prelude_type_ids()
                .is_some_and(|ids| ids.result == *definition)
    )
}

fn is_exclusive_reference_type(types: &TypeInterner, ty: TypeId) -> bool {
    matches!(
        types.get(ty),
        Some(TypeKind::Reference {
            mode: RefMode::Exclusive,
            ..
        })
    )
}

fn callable_item(item: &ast::Item) -> Option<(&str, &[ast::Parameter], &ast::Block, Span)> {
    match &item.kind {
        ast::ItemKind::Fn(definition) | ast::ItemKind::Destructor(definition) => Some((
            definition.name.as_str(),
            definition.params.as_slice(),
            &definition.body,
            definition.span,
        )),
        ast::ItemKind::Gen(definition) => Some((
            definition.name.as_str(),
            definition.params.as_slice(),
            &definition.body,
            definition.span,
        )),
        ast::ItemKind::Marker(_)
        | ast::ItemKind::MarkerImpl(_)
        | ast::ItemKind::Struct(_)
        | ast::ItemKind::Enum(_)
        | ast::ItemKind::Interface(_)
        | ast::ItemKind::InterfaceAlias(_)
        | ast::ItemKind::Impl(_)
        | ast::ItemKind::Invalid => None,
    }
}

// ---------------------------------------------------------------------------
// Draft body builder
// ---------------------------------------------------------------------------

pub(crate) struct DraftBuilder {
    id: BodyId,
    signature: SignatureId,
    kind: BodyKind,
    locals: Arena<LocalId, LocalDecl<TypeTerm>>,
    places: Arena<PlaceId, Place>,
    blocks: Arena<BlockId, BasicBlock<DraftOperation>>,
    scopes: Arena<ScopeId, ScopeData>,
    proof_sites: IdCounter<ProofSiteId>,
    entry: Option<BlockId>,
    return_local: Option<LocalId>,
    current: Option<BlockId>,
    terminated: bool,
    overflowed: bool,
}

impl DraftBuilder {
    fn new(id: BodyId, signature: SignatureId, kind: BodyKind) -> Self {
        Self {
            id,
            signature,
            kind,
            locals: Arena::new(),
            places: Arena::new(),
            blocks: Arena::new(),
            scopes: Arena::new(),
            proof_sites: IdCounter::new(),
            entry: None,
            return_local: None,
            current: None,
            terminated: false,
            overflowed: false,
        }
    }

    fn alloc_local(&mut self, declaration: LocalDecl<TypeTerm>) -> LocalId {
        match self.locals.alloc(declaration) {
            Ok(id) => id,
            Err(_) => {
                self.overflowed = true;
                LocalId::from_u32(0)
            }
        }
    }

    fn alloc_place(&mut self, place: Place) -> PlaceId {
        match self.places.alloc(place) {
            Ok(id) => id,
            Err(_) => {
                self.overflowed = true;
                PlaceId::from_u32(0)
            }
        }
    }

    fn alloc_scope(&mut self, data: ScopeData) -> ScopeId {
        match self.scopes.alloc(data) {
            Ok(id) => id,
            Err(_) => {
                self.overflowed = true;
                ScopeId::from_u32(0)
            }
        }
    }

    fn alloc_block(&mut self, span: Span) -> BlockId {
        let block = BasicBlock::new(Terminator::new(
            SourceRef::new(span),
            TerminatorKind::Unreachable,
        ));
        match self.blocks.alloc(block) {
            Ok(id) => id,
            Err(_) => {
                self.overflowed = true;
                BlockId::from_u32(0)
            }
        }
    }

    fn new_block(&mut self, span: Span) -> BlockId {
        let id = self.alloc_block(span);
        if self.entry.is_none() {
            self.entry = Some(id);
        }
        self.start_block(id);
        id
    }

    fn start_block(&mut self, id: BlockId) {
        self.current = Some(id);
        self.terminated = false;
    }

    fn ensure_open(&mut self, span: Span) -> BlockId {
        match self.current {
            Some(id) if !self.terminated => id,
            _ => self.new_block(span),
        }
    }

    fn emit(&mut self, operation: DraftOperation) -> ProgramPoint {
        let block = self
            .current
            .unwrap_or_else(|| self.new_block(operation.source.primary));
        let Some(data) = self.blocks.get_mut(block) else {
            return ProgramPoint::new(block, 0);
        };
        let index = u32::try_from(data.operations.len()).unwrap_or(u32::MAX);
        data.operations.push(operation);
        ProgramPoint::new(block, index)
    }

    fn emit_concrete(&mut self, span: Span, kind: OperationKind) -> ProgramPoint {
        self.emit(DraftOperation::concrete(SourceRef::new(span), kind))
    }

    fn emit_unresolved(&mut self, span: Span, request: UnresolvedOp) -> ProgramPoint {
        self.emit(DraftOperation::unresolved(SourceRef::new(span), request))
    }

    fn terminate(&mut self, span: Span, kind: TerminatorKind) {
        self.finish_block(Terminator::new(SourceRef::new(span), kind));
    }

    fn close_unreachable(&mut self, span: Span) {
        if !self.terminated {
            self.terminate(span, TerminatorKind::Unreachable);
        }
    }

    // A diverging guard has already closed its block. The successors still
    // need lowering for type checking and source-level proof obligations.
    fn branch(
        &mut self,
        span: Span,
        condition: Option<Operand>,
        then_block: BlockId,
        else_block: BlockId,
    ) {
        if let Some(condition) = condition {
            self.terminate(
                span,
                TerminatorKind::Branch {
                    condition,
                    then_block,
                    else_block,
                },
            );
        }
    }

    fn finish_block(&mut self, terminator: Terminator) {
        let block = match self.current {
            Some(block) => block,
            None => self.new_block(terminator.source.primary),
        };
        if let Some(block) = self.blocks.get_mut(block) {
            block.terminator = terminator;
        }
        self.terminated = true;
    }

    fn current_terminator_point(&self) -> ProgramPoint {
        let block = self.current.unwrap_or_else(|| BlockId::from_u32(0));
        let count = self
            .blocks
            .get(block)
            .map_or(0, |block| block.operations.len());
        ProgramPoint::terminator(block, u32::try_from(count).unwrap_or(u32::MAX))
    }

    fn local_type(&self, local: LocalId) -> Option<&TypeTerm> {
        self.locals.get(local).map(|declaration| &declaration.ty)
    }

    fn local_role(&self, local: LocalId) -> Option<LocalRole> {
        self.locals.get(local).map(|declaration| declaration.role)
    }

    fn local_mutability(&self, local: LocalId) -> Option<BindingMutability> {
        self.locals
            .get(local)
            .map(|declaration| declaration.binding_mutability)
    }

    fn place(&self, place: PlaceId) -> Option<&Place> {
        self.places.get(place)
    }

    fn place_mut(&mut self, place: PlaceId) -> Option<&mut Place> {
        self.places.get_mut(place)
    }

    fn finish(self) -> DraftBody {
        DraftBody {
            id: self.id,
            signature: self.signature,
            kind: self.kind,
            locals: self.locals,
            places: self.places,
            blocks: self.blocks,
            scopes: self.scopes,
            entry: self.entry.unwrap_or_else(|| BlockId::from_u32(0)),
            return_local: self.return_local.unwrap_or_else(|| LocalId::from_u32(0)),
        }
    }
}

// ---------------------------------------------------------------------------
// Lowering context
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(crate) struct ScopeFrame {
    pub(crate) scope: ScopeId,
    pub(crate) locals: Vec<LocalId>,
    /// Evaluated operands awaiting their call or aggregate construction.
    /// Exiting this scope before the consumer runs must drop these first.
    pending_operands: Vec<LocalId>,
    /// Nonempty only for the cleanup frame of direct borrowed array arguments.
    array_argument_spans: Vec<Span>,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct LoopTarget {
    break_block: BlockId,
    continue_block: BlockId,
    base_depth: usize,
}

#[derive(Debug, Clone)]
pub(crate) struct Value {
    pub(crate) operand: Operand,
    pub(crate) ty: TypeTerm,
}

#[derive(Debug, Clone)]
pub(crate) struct PlaceRef {
    pub(crate) place: PlaceId,
    pub(crate) ty: TypeTerm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ForSequenceKind {
    Borrowed(RefMode),
    Owned,
}

#[derive(Debug, Clone)]
struct ForSequenceInfo {
    kind: ForSequenceKind,
    element_ty: TypeTerm,
    item_ty: TypeTerm,
    borrowed_target: Option<TypeTerm>,
}

pub(crate) struct LoweringContext<'a, 'd> {
    pub(crate) builder: DraftBuilder,
    pub(crate) definitions: &'d Definitions,
    pub(crate) body_of: &'a BTreeMap<DefId, BodyId>,
    pub(crate) body_signatures: &'a BTreeMap<BodyId, SignatureId>,
    pub(crate) types: &'a mut TypeInterner,
    pub(crate) constants: &'a mut ConstantPool,
    pub(crate) signatures: &'a mut SignatureTable,
    pub(crate) scope: &'a mut ScopeStack,
    pub(crate) bindings: BTreeMap<BindingId, LocalId>,
    pub(crate) known_local_ty: BTreeMap<LocalId, TypeTerm>,
    /// Capture environment fields visible in this body. A binding that names a
    /// capture resolves to `env.Dereference.TupleField(index)`.
    pub(crate) capture_places: BTreeMap<BindingId, PlaceRef>,
    pub(crate) inference: &'a mut TypeInference<'d>,
    pub(crate) scopes: Vec<ScopeFrame>,
    pub(crate) loops: Vec<LoopTarget>,
    pub(crate) initialized: BTreeSet<LocalId>,
    /// Only an explicit unsafe block in this body can carry a claim.
    assumptions_allowed: bool,
    /// Locals whose aggregate storage was only partially destroyed by an
    /// explicit projected drop. Their return cleanup needs region-wide loan
    /// handling instead of independent per-local drops.
    pub(crate) partially_dropped: BTreeSet<LocalId>,
    pub(crate) return_local: LocalId,
    pub(crate) return_ty: TypeTerm,
    pub(crate) generic_scope: crate::types::definitions::GenericScope,
    pub(crate) diagnostics: Vec<Diagnostic>,
    /// Unsupported constructs already reported, keyed by source span and
    /// feature name. Error recovery never reports the same construct twice.
    pub(crate) unsupported: BTreeSet<(Span, String)>,
    pub(crate) sites: BTreeMap<ProgramPoint, InferRequestKey>,
    pub(crate) call_type_args: BTreeMap<ProgramPoint, Vec<TypeTerm>>,
    /// Number of deferred named field projections already emitted for a
    /// chain place. Used to keep later projections on the same place and to
    /// assign finalization insert positions in source order.
    pub(crate) pending_field_projections: BTreeMap<PlaceId, u32>,
    /// Places whose storage is reached through an exclusive or shared reference
    /// dereference. Writes into any extension of these places mutate the
    /// referent, not the descriptor, so binding mutability does not govern them.
    pub(crate) reference_write_prefixes: BTreeSet<Place>,
    pub(crate) next_request_key: u32,
    pub(crate) next_call_site: u32,
    closure_ids: &'a mut ClosureIds,
    pub(crate) next_cleanup_set: &'a mut u32,
    saved_assignments: &'a mut Vec<crate::mir::draft::SavedAssignment>,
    /// The declared yielded type of the generator body being lowered.
    pub(crate) generator_yielded: Option<TypeTerm>,
    /// Draft frame states for a generator body, indexed by `FrameStateId`.
    pub(crate) generator_states: Vec<DraftFrameState>,
    /// The completed state, allocated on the first completion path.
    pub(crate) generator_completed: Option<FrameStateId>,
    /// Whether this closure body writes or exclusively borrows a captured
    /// environment field.
    pub(crate) mutates_environment: bool,
    /// Closure bodies created while lowering this body, in creation order.
    closures: Vec<ClosureChild>,
    /// Matches whose scrutinee type was not concrete during lowering. They are
    /// re-checked after inference solves so payload patterns are not ignored.
    pub(crate) deferred_matches: Vec<DeferredMatch>,
    /// Defer integer-literal constant materialization until inference solves.
    ///
    /// Range bounds share a bound type that may only become concrete through
    /// the other bound or through the body, so their literals cannot guess a
    /// width during lowering.
    pub(crate) defer_integer_constants: bool,
    pub(crate) depth: usize,
    pub(crate) max_depth: usize,
}

pub(crate) struct LoweredBody {
    body: DraftBody,
    requests: BodyRequests,
    diagnostics: Vec<Diagnostic>,
    closures: Vec<LoweredBody>,
}

fn absorb_inference_diagnostics(diagnostics: &mut Vec<Diagnostic>, inference: &[Diagnostic]) {
    // An unsupported construct poisons the rest of the body. The inference
    // diagnostics that follow are consequences of error-recovery dummy values,
    // not independent source errors.
    if diagnostics.iter().any(is_unsupported_diagnostic) {
        return;
    }
    diagnostics.extend_from_slice(inference);
}

fn is_unsupported_diagnostic(diagnostic: &Diagnostic) -> bool {
    matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::NotImplemented)
    )
}

fn absorb_lowered(
    lowered: LoweredBody,
    bodies: &mut Vec<DraftBody>,
    requests: &mut Vec<BodyRequests>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let LoweredBody {
        body,
        requests: body_requests,
        diagnostics: body_diagnostics,
        closures,
    } = lowered;
    bodies.push(body);
    requests.push(body_requests);
    diagnostics.extend(body_diagnostics);
    for closure in closures {
        absorb_lowered(closure, bodies, requests, diagnostics);
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_body(
    body_id: BodyId,
    signature_id: SignatureId,
    kind: BodyKind,
    value: &ValueDef,
    params: &[ast::Parameter],
    body: &ast::Block,
    definitions: &Definitions,
    body_of: &BTreeMap<DefId, BodyId>,
    body_signatures: &BTreeMap<BodyId, SignatureId>,
    types: &mut TypeInterner,
    constants: &mut ConstantPool,
    signatures: &mut SignatureTable,
    closure_ids: &mut ClosureIds,
    next_cleanup_set: &mut u32,
    saved_assignments: &mut Vec<crate::mir::draft::SavedAssignment>,
    scope: &mut ScopeStack,
) -> LoweredBody {
    let mut builder = DraftBuilder::new(body_id, signature_id, kind);
    let root_scope = builder.alloc_scope(ScopeData::new(None, None));
    let mut scopes = vec![ScopeFrame {
        scope: root_scope,
        locals: Vec::new(),
        pending_operands: Vec::new(),
        array_argument_spans: Vec::new(),
    }];
    let mut diagnostics = Vec::new();

    scope.enter_function();
    let parameter_bindings = match scope.declare_params(params) {
        Ok(bindings) => bindings,
        Err(diagnostic) => {
            diagnostics.push(diagnostic);
            Vec::new()
        }
    };

    let mut bindings = BTreeMap::new();
    let mut parameter_locals = Vec::with_capacity(params.len());
    let mut parameter_types = Vec::with_capacity(params.len());
    for (index, parameter) in params.iter().enumerate() {
        let Some(declared) = value.params.get(index) else {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!(
                    "parameter `{}` is not present in the collected declaration",
                    parameter.name
                ),
                parameter.span,
            ));
            continue;
        };
        let local_ty = TypeTerm::from_type(declared.ty, types);
        let mutability = if parameter.mutable {
            BindingMutability::Mutable
        } else {
            BindingMutability::Immutable
        };
        let local = builder.alloc_local(LocalDecl::new(
            local_ty.clone(),
            SourceRef::new(parameter.name_span),
            root_scope,
            LocalRole::Parameter,
            mutability,
        ));
        if let Some(binding) = parameter_bindings.get(index) {
            bindings.insert(binding.id, local);
        }
        scopes[0].locals.push(local);
        parameter_locals.push(local);
        parameter_types.push((local, local_ty));
    }

    // A generator's written result type is its yielded type. The body itself
    // completes with no payload, so its return carrier is always `void`.
    let return_ty = if kind == BodyKind::Generator {
        TypeTerm::Resolved(types.void())
    } else {
        TypeTerm::from_type(value.result, types)
    };
    let generator_yielded = (kind == BodyKind::Generator)
        .then(|| TypeTerm::from_type(value.yielded.unwrap_or(value.result), types));
    let return_local = builder.alloc_local(LocalDecl::new(
        return_ty.clone(),
        SourceRef::new(value.span),
        root_scope,
        LocalRole::Return,
        BindingMutability::Immutable,
    ));
    builder.return_local = Some(return_local);
    let _entry = builder.new_block(body.span);

    let generics: Vec<GenericParamId> = value.generics.iter().map(|generic| generic.id).collect();
    let mut inference = TypeInference::new(definitions, types);
    let generic_scope = definitions.generic_scope(&value.generics);

    let mut context = LoweringContext {
        builder,
        definitions,
        body_of,
        body_signatures,
        types,
        constants,
        signatures,
        scope,
        bindings,
        known_local_ty: parameter_types.into_iter().collect(),
        capture_places: BTreeMap::new(),
        inference: &mut inference,
        scopes,
        loops: Vec::new(),
        initialized: parameter_locals.into_iter().collect(),
        assumptions_allowed: false,
        partially_dropped: BTreeSet::new(),
        return_local,
        return_ty: return_ty.clone(),
        generic_scope,
        diagnostics,
        unsupported: BTreeSet::new(),
        sites: BTreeMap::new(),
        call_type_args: BTreeMap::new(),
        pending_field_projections: BTreeMap::new(),
        reference_write_prefixes: BTreeSet::new(),
        next_request_key: 0,
        next_call_site: 0,
        closure_ids,
        next_cleanup_set,
        saved_assignments,
        generator_yielded,
        generator_states: Vec::new(),
        generator_completed: None,
        mutates_environment: false,
        closures: Vec::new(),
        deferred_matches: Vec::new(),
        defer_integer_constants: false,
        depth: 0,
        max_depth: DEFAULT_MAX_LOWER_DEPTH,
    };

    if kind == BodyKind::Generator {
        context.begin_generator();
    }

    let return_place = context.direct_place(return_local);
    context.lower_block_body(
        body,
        Some(return_place),
        return_ty,
        CleanupReason::Return,
        false,
    );

    if !context.builder.terminated {
        if kind == BodyKind::Generator {
            context.finish_generator(body.span);
        } else {
            let returned = Value {
                operand: Operand::Local(return_local),
                ty: context.return_ty.clone(),
            };
            let skips = context.return_cleanup_skips(&returned, body.span);
            context.emit_cleanup_all_except(CleanupReason::Return, body.span, &skips);
            context.builder.terminate(body.span, TerminatorKind::Return);
        }
    }
    if kind == BodyKind::Generator {
        let _ = context.complete_generator_state();
    }
    let _ = context.scope.exit_function();
    context.scopes.clear();
    context.finish_deferred_matches();

    let LoweringContext {
        builder,
        inference,
        types,
        mut diagnostics,
        sites,
        call_type_args,
        closures,
        signatures,
        generator_states,
        generator_completed,
        ..
    } = context;
    if builder.overflowed {
        diagnostics.push(Diagnostic::new(
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
            "MIR lowering exhausted a body identifier space",
            body.span,
        ));
    }
    let solved = Arc::new(inference.solve(types));
    absorb_inference_diagnostics(&mut diagnostics, &solved.diagnostics);
    sanitize_diagnostics(&mut diagnostics, types, definitions);
    let closures = closures
        .into_iter()
        .map(|child| {
            child.finish(
                inference,
                &solved,
                types,
                definitions,
                signatures,
                &generics,
            )
        })
        .collect();
    let body = builder.finish();
    let generator = if kind == BodyKind::Generator {
        let completed_state = generator_completed.unwrap_or_else(|| FrameStateId::from_u32(0));
        Some(DraftGenerator {
            constructor_entry: FrameStateId::from_u32(0),
            completed_state,
            states: generator_states,
        })
    } else {
        None
    };
    let requests = BodyRequests {
        body: body.id,
        inference: solved,
        sites,
        call_type_args,
        generator,
    };
    LoweredBody {
        body,
        requests,
        diagnostics,
        closures,
    }
}

/// Closure bodies follow the declared functions in the program's ID space.
struct ClosureIds {
    next: u32,
    adapters: BTreeMap<DefId, BodyId>,
}

impl ClosureIds {
    fn fresh(&mut self) -> BodyId {
        let id = BodyId::from_u32(self.next);
        self.next = self.next.saturating_add(1);
        id
    }
}

struct ClosureChild {
    body: DraftBody,
    children: Vec<ClosureChild>,
    sites: BTreeMap<ProgramPoint, InferRequestKey>,
    call_type_args: BTreeMap<ProgramPoint, Vec<TypeTerm>>,
    diagnostics: Vec<Diagnostic>,
    parameters: Vec<TypeTerm>,
    result: TypeTerm,
    captures: Vec<TypeTerm>,
    vacant_params: Vec<Option<Span>>,
    definition: DefId,
    span: Span,
}

#[allow(clippy::too_many_arguments)]
fn lower_closure_body<'d>(
    body_id: BodyId,
    inference: &mut TypeInference<'d>,
    request_cursor: &mut u32,
    closure: &ast::ClosureExpr,
    annotations: Vec<Option<TypeTerm>>,
    expected_params: Option<Vec<TypeTerm>>,
    expected_result: Option<TypeTerm>,
    capture_infos: Vec<(BindingId, usize, TypeTerm)>,
    param_bindings: Vec<crate::frontend::resolve::Binding>,
    definitions: &'d Definitions,
    body_of: &BTreeMap<DefId, BodyId>,
    body_signatures: &BTreeMap<BodyId, SignatureId>,
    types: &mut TypeInterner,
    constants: &mut ConstantPool,
    signatures: &mut SignatureTable,
    closure_ids: &mut ClosureIds,
    next_cleanup_set: &mut u32,
    saved_assignments: &mut Vec<crate::mir::draft::SavedAssignment>,
    scope: &mut ScopeStack,
    generic_scope: crate::types::definitions::GenericScope,
    span: Span,
) -> ClosureChild {
    let mut builder = DraftBuilder::new(body_id, SignatureId::from_u32(0), BodyKind::Closure);
    let root_scope = builder.alloc_scope(ScopeData::new(None, None));
    let mut scopes = vec![ScopeFrame {
        scope: root_scope,
        locals: Vec::new(),
        pending_operands: Vec::new(),
        array_argument_spans: Vec::new(),
    }];
    let diagnostics = Vec::new();

    let environment_ty = TypeTerm::Internal(InternalType::CallableEnvironment);
    let environment_local = builder.alloc_local(LocalDecl::new(
        environment_ty,
        SourceRef::new(span),
        root_scope,
        LocalRole::Environment,
        BindingMutability::Immutable,
    ));
    scopes[0].locals.push(environment_local);

    let mut param_terms = Vec::with_capacity(closure.params.len());
    for (index, annotation) in annotations.iter().enumerate() {
        let term = match annotation {
            Some(term) => term.clone(),
            None => match expected_params
                .as_ref()
                .and_then(|params| params.get(index))
            {
                Some(term) => term.clone(),
                None => {
                    let parameter_span = closure
                        .params
                        .get(index)
                        .map_or(closure.span, |parameter| parameter.span);
                    TypeTerm::Var(
                        inference.fresh_var(parameter_span, "closure parameter".to_owned()),
                    )
                }
            },
        };
        param_terms.push(term);
    }
    let result_term = match expected_result {
        Some(term) => term,
        None => TypeTerm::Var(inference.fresh_var(closure.body.span, "closure result".to_owned())),
    };

    let mut capture_places = BTreeMap::new();
    let mut capture_order = Vec::new();
    for (binding, index, ty) in capture_infos {
        let place = builder.alloc_place(Place::new(
            environment_local,
            vec![
                Projection::Dereference,
                Projection::TupleField(u32::try_from(index).unwrap_or(u32::MAX)),
            ],
        ));
        capture_places.insert(binding, PlaceRef { place, ty });
        capture_order.push(binding);
    }

    let mut result_default_exclusions = param_terms
        .iter()
        .flat_map(TypeTerm::variables)
        .collect::<Vec<_>>();
    result_default_exclusions.extend(
        capture_places
            .values()
            .flat_map(|place| place.ty.variables()),
    );
    inference.closure_result_default(
        result_term.clone(),
        closure.body.span,
        result_default_exclusions,
    );

    let mut bindings = BTreeMap::new();
    let mut known_local_ty = BTreeMap::new();
    let mut initialized = BTreeSet::new();
    initialized.insert(environment_local);
    for (index, parameter) in closure.params.iter().enumerate() {
        let ty = param_terms
            .get(index)
            .cloned()
            .unwrap_or_else(|| TypeTerm::Resolved(types.void()));
        let mutability = if parameter.mutable {
            BindingMutability::Mutable
        } else {
            BindingMutability::Immutable
        };
        let local = builder.alloc_local(LocalDecl::new(
            ty.clone(),
            SourceRef::new(parameter.name_span),
            root_scope,
            LocalRole::Parameter,
            mutability,
        ));
        if let Some(binding) = param_bindings.get(index) {
            bindings.insert(binding.id, local);
        }
        known_local_ty.insert(local, ty);
        scopes[0].locals.push(local);
        initialized.insert(local);
    }

    let return_ty = result_term.clone();
    let return_local = builder.alloc_local(LocalDecl::new(
        return_ty.clone(),
        SourceRef::new(span),
        root_scope,
        LocalRole::Return,
        BindingMutability::Immutable,
    ));
    builder.return_local = Some(return_local);
    let _entry = builder.new_block(closure.body.span);

    let mut context = LoweringContext {
        builder,
        definitions,
        body_of,
        body_signatures,
        types,
        constants,
        signatures,
        scope,
        bindings,
        known_local_ty,
        capture_places,
        inference,
        scopes,
        loops: Vec::new(),
        initialized,
        assumptions_allowed: false,
        partially_dropped: BTreeSet::new(),
        return_local,
        return_ty: return_ty.clone(),
        generic_scope,
        diagnostics,
        unsupported: BTreeSet::new(),
        sites: BTreeMap::new(),
        call_type_args: BTreeMap::new(),
        pending_field_projections: BTreeMap::new(),
        reference_write_prefixes: BTreeSet::new(),
        next_request_key: *request_cursor,
        next_call_site: 0,
        closure_ids,
        next_cleanup_set,
        saved_assignments,
        generator_yielded: None,
        generator_states: Vec::new(),
        generator_completed: None,
        mutates_environment: false,
        closures: Vec::new(),
        deferred_matches: Vec::new(),
        defer_integer_constants: false,
        depth: 0,
        max_depth: DEFAULT_MAX_LOWER_DEPTH,
    };

    let return_place = context.direct_place(return_local);
    let value = context.lower_expr(&closure.body, return_ty.clone());
    if !context.builder.terminated {
        context
            .inference
            .return_value(value.ty.clone(), return_ty, closure.body.span);
    }
    if !context.builder.terminated && !context.is_unit_term(&value.ty) {
        let source = context.value_place(&value, closure.body.span);
        context.builder.emit_concrete(
            closure.body.span,
            OperationKind::Move {
                source,
                destination: return_place,
            },
        );
    }
    if !context.builder.terminated {
        let returned = Value {
            operand: Operand::Local(return_local),
            ty: context.return_ty.clone(),
        };
        let skips = context.return_cleanup_skips(&returned, span);
        context.emit_cleanup_all_except(CleanupReason::Return, span, &skips);
        context.builder.terminate(span, TerminatorKind::Return);
    }
    context.finish_deferred_matches();

    if context.builder.overflowed {
        context.diagnostics.push(Diagnostic::new(
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
            "MIR lowering exhausted a body identifier space",
            span,
        ));
    }
    let captures = capture_order
        .iter()
        .map(|id| context.capture_places[id].ty.clone())
        .collect();
    *request_cursor = context.next_request_key;
    definitions.set_closure_mutates_environment(body_id, context.mutates_environment);
    ClosureChild {
        body: context.builder.finish(),
        children: context.closures,
        sites: context.sites,
        call_type_args: context.call_type_args,
        diagnostics: context.diagnostics,
        captures,
        parameters: param_terms,
        result: result_term,
        vacant_params: closure
            .params
            .iter()
            .map(|p| p.vacant.then_some(p.name_span))
            .collect(),
        definition: DefId::from_u32(0),
        span,
    }
}

impl ClosureChild {
    fn finish(
        self,
        inference: &TypeInference<'_>,
        solved: &Arc<InferenceResult>,
        types: &mut TypeInterner,
        definitions: &Definitions,
        signatures: &mut SignatureTable,
        generic_ids: &[GenericParamId],
    ) -> LoweredBody {
        let span = self.span;
        let mut diagnostics = self.diagnostics;
        let mut parameters = Vec::with_capacity(self.parameters.len());
        for term in &self.parameters {
            match inference.materialize(term, types) {
                Ok(ty) => parameters.push(ty),
                Err(error) => {
                    diagnostics.push(error.to_diagnostic());
                    parameters.push(types.void());
                }
            }
        }
        let result = match inference.materialize(&self.result, types) {
            Ok(ty) => ty,
            Err(error) => {
                diagnostics.push(error.to_diagnostic());
                types.void()
            }
        };
        let capture_types: Vec<Option<TypeId>> = self
            .captures
            .iter()
            .map(|ty| inference.materialize(ty, types).ok())
            .collect();

        for (parameter_ty, marker) in parameters.iter().zip(&self.vacant_params) {
            let Some(marker) = marker else {
                continue;
            };
            validate_vacancy_contract(
                types,
                definitions,
                *parameter_ty,
                result,
                *marker,
                &mut diagnostics,
            );
        }

        let environment_ty = types.internal(InternalType::CallableEnvironment);
        let mut contracts = Vec::with_capacity(parameters.len() + 1);
        contracts.push(ParameterContract {
            passing_type: environment_ty,
            permits_vacancy_on_error: false,
        });
        for (index, parameter) in parameters.iter().enumerate() {
            contracts.push(ParameterContract {
                passing_type: *parameter,
                permits_vacancy_on_error: self.vacant_params[index].is_some(),
            });
        }
        let signature = Signature::new(
            contracts,
            result,
            BodyKind::Closure,
            generic_ids.to_vec(),
            None,
        );
        let signature_id = match signatures.alloc(signature.clone()) {
            Ok(id) => id,
            Err(error) => {
                diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    span,
                ));
                SignatureId::from_u32(0)
            }
        };
        declare_runtime_signature(
            definitions,
            signature_id,
            &signature,
            self.definition,
            Some(span),
            true,
        );

        let mut body = self.body;
        body.signature = signature_id;
        definitions.set_closure_shape(body.id, signature_id, capture_types);
        let requests = BodyRequests {
            body: body.id,
            inference: solved.clone(),
            sites: self.sites,
            call_type_args: self.call_type_args,
            generator: None,
        };
        let closures = self
            .children
            .into_iter()
            .map(|child| {
                child.finish(
                    inference,
                    solved,
                    types,
                    definitions,
                    signatures,
                    generic_ids,
                )
            })
            .collect();
        LoweredBody {
            body,
            requests,
            diagnostics,
            closures,
        }
    }
}

impl<'a, 'd> LoweringContext<'a, 'd> {
    // ------------------------------------------------------------------
    // Allocation and diagnostics
    // ------------------------------------------------------------------

    pub(crate) fn current_scope(&mut self) -> ScopeId {
        match self.scopes.last() {
            Some(frame) => frame.scope,
            None => self.builder.alloc_scope(ScopeData::new(None, None)),
        }
    }

    fn push_scope(&mut self) {
        let parent = self.current_scope();
        self.scope.push_scope();
        let scope = self.builder.alloc_scope(ScopeData::new(Some(parent), None));
        self.scopes.push(ScopeFrame {
            scope,
            locals: Vec::new(),
            pending_operands: Vec::new(),
            array_argument_spans: Vec::new(),
        });
    }

    fn pop_scope_metadata(&mut self) {
        if self.scopes.pop().is_some() {
            let _ = self.scope.pop_scope();
        }
    }

    pub(crate) fn new_temp(&mut self, ty: TypeTerm, span: Span) -> (LocalId, PlaceId) {
        let scope = self.current_scope();
        let local = self.builder.alloc_local(LocalDecl::new(
            ty,
            SourceRef::new(span),
            scope,
            LocalRole::Temporary,
            BindingMutability::Mutable,
        ));
        let place = self.direct_place(local);
        (local, place)
    }

    pub(crate) fn direct_place(&mut self, local: LocalId) -> PlaceId {
        self.builder.alloc_place(Place::direct(local))
    }

    pub(crate) fn fresh_var(&mut self, span: Span, origin: &str) -> TypeTerm {
        TypeTerm::Var(self.inference.fresh_var(span, origin.to_owned()))
    }

    fn fresh_request_key(&mut self) -> InferRequestKey {
        let key = InferRequestKey::new(self.next_request_key);
        self.next_request_key = self.next_request_key.wrapping_add(1);
        key
    }

    pub(crate) fn unsupported(&mut self, construct: &str, span: Span) {
        if !self.unsupported.insert((span, construct.to_owned())) {
            return;
        }
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::NotImplemented),
            format!("{construct} is not implemented"),
            span,
        ));
    }

    pub(crate) fn internal(&mut self, message: impl Into<String>, span: Span) {
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            message,
            span,
        ));
    }

    fn dummy(&mut self, span: Span) -> Value {
        let ty = TypeTerm::Resolved(self.types.void());
        let (local, _place) = self.new_temp(ty.clone(), span);
        Value {
            operand: Operand::Local(local),
            ty,
        }
    }

    fn poisoned(&mut self, span: Span) -> Value {
        // A value produced for an unsupported construct must unify with the
        // context that consumes it. A fresh variable prevents the recovery
        // value itself from generating a cascading type mismatch.
        let ty = self.fresh_var(span, "unsupported construct");
        let (local, _place) = self.new_temp(ty.clone(), span);
        Value {
            operand: Operand::Local(local),
            ty,
        }
    }

    fn failed(&mut self, ty: TypeTerm, span: Span) -> Value {
        let (local, _place) = self.new_temp(ty.clone(), span);
        Value {
            operand: Operand::Local(local),
            ty,
        }
    }

    /// Produce the bottom value after an operand has already diverged. Any
    /// still-open unreachable block is closed so later recovery MIR cannot
    /// fabricate a reachable continuation.
    fn stop_with_never(&mut self, span: Span) -> Value {
        self.builder.close_unreachable(span);
        let ty = TypeTerm::Resolved(self.types.never());
        let (local, _place) = self.new_temp(ty.clone(), span);
        Value {
            operand: Operand::Local(local),
            ty,
        }
    }

    // ------------------------------------------------------------------
    // Cleanup
    // ------------------------------------------------------------------

    fn emit_drop(&mut self, local: LocalId, reason: CleanupReason, span: Span) {
        let place = self.direct_place(local);
        self.builder.emit_concrete(
            span,
            OperationKind::Drop {
                target: place,
                reason,
            },
        );
    }

    pub(crate) fn emit_cleanup_frame(&mut self, index: usize, reason: CleanupReason, span: Span) {
        self.emit_cleanup_frame_mixed(index, reason, span, None);
    }

    fn hold_operand(&mut self, operand: Operand) {
        if let Operand::Local(local) = operand {
            if self.builder.local_role(local) == Some(LocalRole::Temporary) {
                self.scopes
                    .last_mut()
                    .expect("operand scope")
                    .pending_operands
                    .push(local);
            }
        }
    }

    fn emit_cleanup_frame_mixed(
        &mut self,
        index: usize,
        reason: CleanupReason,
        span: Span,
        skip: Option<&BTreeSet<LocalId>>,
    ) {
        // A later operand can return (including through `?`), break or
        // continue before earlier values have been consumed. Drop them in
        // reverse evaluation order, before destroying anything they borrow.
        if matches!(
            reason,
            CleanupReason::Return | CleanupReason::Break | CleanupReason::Continue
        ) {
            let pending = self.scopes[index].pending_operands.clone();
            for local in pending.into_iter().rev() {
                self.emit_drop(local, reason, span);
            }
        }
        let needs_region = self
            .scopes
            .get(index)
            .map(|frame| {
                frame
                    .locals
                    .iter()
                    .any(|local| self.partially_dropped.contains(local))
            })
            .unwrap_or(false);
        if needs_region && skip.is_none() {
            self.emit_cleanup_frame_set(index, reason, span);
            return;
        }
        let locals = self
            .scopes
            .get(index)
            .map(|frame| frame.locals.clone())
            .unwrap_or_default();
        let drops: Vec<LocalId> = locals
            .into_iter()
            .filter(|local| *local != self.return_local)
            .filter(|local| skip.is_none_or(|skip| !skip.contains(local)))
            .filter(|local| self.initialized.contains(local))
            .collect();
        for local in self.dependency_ordered_drops(&drops) {
            self.emit_drop(local, reason, span);
        }
    }

    /// Follow all value inputs of a holder, including aggregate fields.
    fn cleanup_sources(&self) -> BTreeMap<LocalId, BTreeSet<(LocalId, bool)>> {
        use crate::mir::draft::DraftOpKind;
        let mut sources = BTreeMap::<LocalId, BTreeSet<_>>::new();
        let base = |place| self.builder.place(place).map(|p| p.base);
        for (_, block) in self.builder.blocks.iter() {
            for op in &block.operations {
                let (destination, inputs, borrow) = match &op.kind {
                    DraftOpKind::Concrete(OperationKind::Borrow {
                        source,
                        destination,
                        ..
                    }) => (
                        base(*destination),
                        base(*source).into_iter().collect(),
                        true,
                    ),
                    DraftOpKind::Concrete(
                        OperationKind::Copy {
                            source,
                            destination,
                        }
                        | OperationKind::Move {
                            source,
                            destination,
                        },
                    )
                    | DraftOpKind::Unresolved(UnresolvedOp::ReadPlace {
                        place: source,
                        destination,
                        ..
                    }) => (
                        base(*destination),
                        base(*source).into_iter().collect(),
                        false,
                    ),
                    DraftOpKind::Concrete(OperationKind::Store {
                        destination,
                        incoming: Operand::Local(source),
                    }) => (Some(*destination), vec![*source], false),
                    DraftOpKind::Concrete(OperationKind::Construct {
                        fields,
                        destination,
                        ..
                    })
                    | DraftOpKind::Unresolved(
                        UnresolvedOp::TupleConstruct {
                            fields,
                            destination,
                            ..
                        }
                        | UnresolvedOp::ArrayLiteral {
                            fields,
                            destination,
                            ..
                        },
                    ) => (
                        base(*destination),
                        fields
                            .iter()
                            .filter_map(|field| match field {
                                Operand::Local(local) => Some(*local),
                                Operand::Constant(_) => None,
                            })
                            .collect(),
                        false,
                    ),
                    _ => continue,
                };
                if let Some(destination) = destination {
                    sources
                        .entry(destination)
                        .or_default()
                        .extend(inputs.into_iter().map(|input| (input, borrow)));
                }
            }
        }
        sources
    }

    /// Order one frame's drops so a reference holder is destroyed before the
    /// lender it points at. Independent locals keep reverse declaration order
    /// as the deterministic tie-break.
    fn dependency_ordered_drops(&self, locals: &[LocalId]) -> Vec<LocalId> {
        if locals.len() <= 1 {
            return locals.to_vec();
        }
        let index: BTreeMap<LocalId, usize> = locals
            .iter()
            .enumerate()
            .map(|(position, local)| (*local, position))
            .collect();
        let sources = self.cleanup_sources();
        let mut edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (&holder, &holder_index) in &index {
            let mut stack = vec![holder];
            let mut seen = BTreeSet::new();
            while let Some(local) = stack.pop() {
                if !seen.insert(local) {
                    continue;
                }
                for &(source, borrowed) in sources.get(&local).into_iter().flatten() {
                    if borrowed && holder != source {
                        if let Some(&lender_index) = index.get(&source) {
                            edges.entry(holder_index).or_default().insert(lender_index);
                        }
                    }
                    stack.push(source);
                }
            }
        }
        let mut indegree = vec![0_usize; locals.len()];
        for targets in edges.values() {
            for target in targets {
                indegree[*target] = indegree[*target].saturating_add(1);
            }
        }
        let mut ready: BTreeSet<usize> = indegree
            .iter()
            .enumerate()
            .filter_map(|(position, degree)| (*degree == 0).then_some(position))
            .collect();
        let mut order = Vec::with_capacity(locals.len());
        let mut emitted = vec![false; locals.len()];
        while let Some(position) = ready.iter().next_back().copied() {
            ready.remove(&position);
            emitted[position] = true;
            order.push(locals[position]);
            if let Some(targets) = edges.get(&position) {
                for target in targets {
                    indegree[*target] = indegree[*target].saturating_sub(1);
                    if indegree[*target] == 0 {
                        ready.insert(*target);
                    }
                }
            }
        }
        if order.len() != locals.len() {
            // A borrow cycle has no dependency-valid order; keep the remaining
            // locals in reverse declaration order for deterministic recovery.
            for position in (0..locals.len()).rev() {
                if !emitted[position] {
                    order.push(locals[position]);
                }
            }
        }
        order
    }

    /// Emit one scope's cleanup as an explicit set, letting the executor end
    /// internal loans across the whole region before ordering roots.
    fn emit_cleanup_frame_set(&mut self, index: usize, reason: CleanupReason, span: Span) {
        let Some(scope) = self.scopes.get(index).map(|frame| frame.scope) else {
            return;
        };
        let set = self.cleanup_set_for_scope(scope);
        self.builder
            .emit_concrete(span, OperationKind::Cleanup { set, reason });
    }

    /// Return the explicit cleanup set associated with one lexical scope,
    /// allocating it on first use. The set's roots are derived from the scope's
    /// locals when the body is finished, and the executor destroys them in a
    /// dependency-valid order (holders before the lenders they reference).
    fn cleanup_set_for_scope(&mut self, scope: ScopeId) -> CleanupSetId {
        if let Some(set) = self
            .builder
            .scopes
            .get(scope)
            .and_then(|data| data.cleanup_set)
        {
            return set;
        }
        let set = self.alloc_cleanup_set();
        if let Some(data) = self.builder.scopes.get_mut(scope) {
            data.cleanup_set = Some(set);
        }
        set
    }

    /// Emit one explicit cleanup-set operation for the current lexical scope.
    ///
    /// The deterministic table builder derives the roots from this scope's
    /// direct locals. The return carrier is excluded, so a return value always
    /// survives local cleanup. This path is used only for standalone nested
    /// block exits where the same initialized-local order produces the same
    /// observable cleanup as the individual `Drop` operations.
    fn emit_cleanup_scope(&mut self, reason: CleanupReason, span: Span) {
        let Some(frame) = self.scopes.last() else {
            return;
        };
        let scope = frame.scope;
        let set = self.cleanup_set_for_scope(scope);
        self.builder
            .emit_concrete(span, OperationKind::Cleanup { set, reason });
    }

    fn emit_cleanup_all(&mut self, reason: CleanupReason, span: Span) {
        for index in (0..self.scopes.len()).rev() {
            self.emit_cleanup_frame(index, reason, span);
        }
    }

    fn emit_cleanup_all_except(
        &mut self,
        reason: CleanupReason,
        span: Span,
        skip: &BTreeSet<LocalId>,
    ) {
        for index in (0..self.scopes.len()).rev() {
            if skip.is_empty() {
                self.emit_cleanup_frame_mixed(index, reason, span, None);
            } else {
                self.emit_cleanup_frame_mixed(index, reason, span, Some(skip));
            }
        }
    }

    fn discard_value(&mut self, value: Value, span: Span) {
        if let Operand::Local(local) = value.operand {
            let place = self.direct_place(local);
            self.builder.emit_concrete(
                span,
                OperationKind::Drop {
                    target: place,
                    reason: CleanupReason::ExplicitDrop,
                },
            );
        }
    }

    // ------------------------------------------------------------------
    // Generator frames
    // ------------------------------------------------------------------

    fn alloc_cleanup_set(&mut self) -> CleanupSetId {
        let id = CleanupSetId::from_u32(*self.next_cleanup_set);
        *self.next_cleanup_set = self.next_cleanup_set.saturating_add(1);
        id
    }

    fn active_scopes(&self) -> Vec<ScopeId> {
        self.scopes.iter().map(|frame| frame.scope).collect()
    }

    /// Allocate the constructor entry state before lowering the generator body.
    fn begin_generator(&mut self) {
        let cleanup_set = self.alloc_cleanup_set();
        self.generator_states.push(DraftFrameState::new(
            None,
            self.active_scopes(),
            cleanup_set,
        ));
    }

    /// Allocate the single completed state, shared by every completion path.
    fn complete_generator_state(&mut self) -> FrameStateId {
        if let Some(id) = self.generator_completed {
            return id;
        }
        let id = FrameStateId::from_u32(self.generator_states.len() as u32);
        let cleanup_set = self.alloc_cleanup_set();
        self.generator_states
            .push(DraftFrameState::new(None, Vec::new(), cleanup_set));
        self.generator_completed = Some(id);
        id
    }

    /// Emit a normal generator completion: clean active locals, install the
    /// completed state, and terminate with `CompleteGenerator`.
    fn finish_generator(&mut self, span: Span) {
        self.emit_cleanup_all(CleanupReason::Return, span);
        let _ = self.complete_generator_state();
        self.builder
            .terminate(span, TerminatorKind::CompleteGenerator);
    }

    /// Lower `yield expression;` into a `Suspend` terminator whose continuation
    /// is a fresh block and whose state records that continuation.
    fn lower_yield(&mut self, expression: Option<&ast::Expr>, span: Span) {
        if self.builder.kind != BodyKind::Generator {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "`yield` can only be used in a generator body",
                    span,
                )
                .with_note("declare the enclosing callable with `gen`"),
            );
            if let Some(expression) = expression {
                let expected = self.fresh_var(expression.span, "yield operand");
                let _ = self.lower_expr(expression, expected);
            }
            return;
        }

        let yielded_ty = self
            .generator_yielded
            .clone()
            .unwrap_or_else(|| TypeTerm::Resolved(self.types.void()));
        let value = match expression {
            Some(expression) => self.lower_expr(expression, yielded_ty.clone()),
            None => self.lower_unit(span, yielded_ty.clone()),
        };
        if self.is_never_term(&value.ty) {
            return;
        }
        self.inference
            .generator_yield(value.ty.clone(), yielded_ty.clone(), span);
        // Suspend requires the exact declared type. A store also converts
        // concrete closures nested inside an aggregate to their signatures.
        let local = if self.inference.resolve_term(&value.ty) == yielded_ty {
            self.value_local(value, span)
        } else {
            let (local, _) = self.new_temp(yielded_ty, span);
            self.write_to_local(local, value, span);
            local
        };

        let continuation = self.builder.alloc_block(span);
        let state = FrameStateId::from_u32(self.generator_states.len() as u32);
        let cleanup_set = self.alloc_cleanup_set();
        self.generator_states.push(DraftFrameState::new(
            Some(continuation),
            self.active_scopes(),
            cleanup_set,
        ));
        self.builder.terminate(
            span,
            TerminatorKind::Suspend {
                yielded: Operand::Local(local),
                state,
                continuation,
            },
        );
        self.builder.start_block(continuation);
    }

    // ------------------------------------------------------------------
    // Places and reads
    // ------------------------------------------------------------------

    fn lower_place(&mut self, expression: &ast::Expr) -> Option<PlaceRef> {
        if self.depth > self.max_depth {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                "lowering recursion depth exceeded",
                expression.span,
            ));
            return None;
        }
        self.depth += 1;
        let result = self.lower_place_inner(expression);
        self.depth -= 1;
        result
    }

    fn lower_place_inner(&mut self, expression: &ast::Expr) -> Option<PlaceRef> {
        match &expression.kind {
            ast::ExprKind::Paren(inner) => self.lower_place(inner),
            ast::ExprKind::Path(path) => {
                let [segment] = path.segments.as_slice() else {
                    self.unknown_value_path(path);
                    return None;
                };
                match self.scope.resolve(&segment.name, segment.name_span) {
                    Ok(Resolution::Local(local)) => {
                        if let Some(capture) = self.capture_places.get(&local.binding) {
                            return Some(capture.clone());
                        }
                        let local_id = match self.bindings.get(&local.binding) {
                            Some(local) => *local,
                            None => {
                                self.internal(
                                    format!("binding {} has no MIR local", local.binding),
                                    segment.name_span,
                                );
                                return None;
                            }
                        };
                        let ty = self
                            .known_local_ty
                            .get(&local_id)
                            .cloned()
                            .or_else(|| self.builder.local_type(local_id).cloned())
                            .unwrap_or_else(|| TypeTerm::Resolved(self.types.void()));
                        let place = self.direct_place(local_id);
                        Some(PlaceRef { place, ty })
                    }
                    Ok(Resolution::Global(_)) => {
                        self.unsupported("global value places", segment.name_span);
                        None
                    }
                    Ok(Resolution::Capture { binding, .. }) => {
                        if let Some(capture) = self.capture_places.get(&binding.id) {
                            Some(capture.clone())
                        } else {
                            self.unsupported("captured value places", segment.name_span);
                            None
                        }
                    }
                    Err(diagnostic) => {
                        self.diagnostics.push(diagnostic);
                        None
                    }
                }
            }
            ast::ExprKind::Unary(unary) if unary.op == ast::UnaryOp::Deref => {
                let base = self.projection_base(&unary.expr, "dereference operand")?;
                if !self.is_dereferenceable(&base.ty) {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "cannot dereference a value that is not a reference or Box",
                        unary.op_span,
                    ));
                    return None;
                }
                let result_ty = self.dereference_term(&base.ty, unary.op_span);
                let through_reference =
                    self.type_is_reference(&base.ty) || self.snapshot_is_reference(&base.ty);
                let place = self.project_place_ref(&base, Projection::Dereference);
                if through_reference {
                    self.mark_reference_write_prefix(place);
                }
                Some(PlaceRef {
                    place,
                    ty: result_ty,
                })
            }
            ast::ExprKind::Field(field) => {
                let base = self.projection_base(&field.base, "field base")?;
                match &field.field {
                    ast::FieldName::Index { index, .. } => {
                        let result_ty = match &base.ty {
                            TypeTerm::Tuple(elements) => elements.get(*index as usize).cloned(),
                            _ => None,
                        }
                        .unwrap_or_else(|| self.fresh_var(field.span, "field result"));
                        self.inference.tuple_field(
                            base.ty.clone(),
                            *index as usize,
                            result_ty.clone(),
                            field.span,
                        );
                        let place = self.project_place_ref(&base, Projection::TupleField(*index));
                        Some(PlaceRef {
                            place,
                            ty: result_ty,
                        })
                    }
                    ast::FieldName::Named { name, span } => {
                        let symbol = self.definitions.symbol_id(name);
                        let field_id =
                            symbol.and_then(|symbol| self.concrete_field(&base.ty, symbol));
                        match field_id {
                            Some(field_id) => {
                                let result_ty = self
                                    .inference
                                    .projected_field_term(
                                        &base.ty, field_id, field.span, self.types,
                                    )
                                    .map(|(_, term)| term)
                                    .unwrap_or_else(|_| self.fresh_var(field.span, "field result"));
                                self.inference.field_projection(
                                    base.ty.clone(),
                                    field_id,
                                    result_ty.clone(),
                                    field.span,
                                );
                                let place =
                                    self.project_place_ref(&base, Projection::Field(field_id));
                                Some(PlaceRef {
                                    place,
                                    ty: result_ty,
                                })
                            }
                            None => {
                                let result_ty = self.fresh_var(field.span, "field result");
                                let Some(symbol) = symbol else {
                                    self.diagnostics.push(Diagnostic::new(
                                        DiagnosticCode::Type(TypeCode::UnknownName),
                                        format!("unknown field `{name}` in field projection"),
                                        *span,
                                    ));
                                    return None;
                                };
                                let pending = self
                                    .pending_field_projections
                                    .get(&base.place)
                                    .copied()
                                    .unwrap_or(0);
                                let place = if pending == 0 {
                                    let place = self
                                        .builder
                                        .place(base.place)
                                        .cloned()
                                        .unwrap_or_else(|| Place::direct(LocalId::from_u32(0)));
                                    self.builder.alloc_place(place)
                                } else {
                                    base.place
                                };
                                let concrete = self
                                    .builder
                                    .place(place)
                                    .map_or(0, |place| place.projections.len());
                                let index = concrete
                                    .saturating_add(pending as usize)
                                    .try_into()
                                    .unwrap_or(u32::MAX);
                                let point = self.builder.emit_unresolved(
                                    field.span,
                                    UnresolvedOp::PlaceProjection {
                                        base: place,
                                        index,
                                        field: symbol,
                                        base_ty: base.ty.clone(),
                                        result_ty: result_ty.clone(),
                                    },
                                );
                                let key = self.fresh_request_key();
                                self.inference.field_by_name(
                                    base.ty.clone(),
                                    None,
                                    symbol,
                                    result_ty.clone(),
                                    *span,
                                );
                                self.inference.request_select_field(
                                    key,
                                    base.ty,
                                    symbol,
                                    result_ty.clone(),
                                    field.span,
                                );
                                self.sites.insert(point, key);
                                self.pending_field_projections
                                    .insert(place, pending.saturating_add(1));
                                // Finalization inserts the resolved field at
                                // `index` in this same chain place. Keeping the
                                // place shared across the rest of the chain
                                // preserves source order for later projections.
                                Some(PlaceRef {
                                    place,
                                    ty: result_ty,
                                })
                            }
                        }
                    }
                }
            }
            ast::ExprKind::Index(index_expr) => {
                let base = self.lower_container_place(&index_expr.base, "index base");
                let index_expected = self.index_expectation(&index_expr.index, "index operand");
                let index_value = self.lower_expr(&index_expr.index, index_expected);
                if self.is_never_term(&index_value.ty) {
                    self.builder.close_unreachable(index_expr.index.span);
                    return None;
                }
                let Some(base) = base else {
                    self.inference
                        .integer_only(index_value.ty, index_expr.index.span);
                    self.builder.close_unreachable(index_expr.span);
                    return None;
                };
                let index_ty = index_value.ty.clone();
                let index_local = self.value_local(index_value, index_expr.index.span);
                let result_ty = self.inference.index_projection(
                    base.ty.clone(),
                    index_ty,
                    index_expr.span,
                    false,
                );
                let result_ty = self
                    .inference
                    .sequence_element(&base.ty, false, self.types)
                    .map(|(element, _)| element)
                    .unwrap_or(result_ty);
                let place = self.project_place_ref(&base, Projection::Index(index_local));
                Some(PlaceRef {
                    place,
                    ty: result_ty,
                })
            }
            ast::ExprKind::Slice(slice_expr) => {
                let base = self.lower_container_place(&slice_expr.base, "slice base");
                let start = slice_expr
                    .start
                    .as_deref()
                    .map(|e| self.lower_slice_bound(e, "slice start"))
                    .transpose();
                let end = slice_expr
                    .end
                    .as_deref()
                    .map(|e| self.lower_slice_bound(e, "slice end"))
                    .transpose();
                let (Some(base), Ok(start), Ok(end)) = (base, start, end) else {
                    self.builder.close_unreachable(slice_expr.span);
                    return None;
                };
                let result_ty =
                    self.inference
                        .slice_projection(base.ty.clone(), slice_expr.span, false);
                let place = self.project_place_ref(&base, Projection::Subslice { start, end });
                Some(PlaceRef {
                    place,
                    ty: result_ty,
                })
            }
            _ => None,
        }
    }

    /// Check the selected address before a later expression runs or a pattern ignores it.
    fn check_indexed_place(&mut self, place: PlaceId, span: Span) {
        if self.builder.place(place).is_some_and(|place| {
            place.projections.iter().any(|projection| {
                matches!(
                    projection,
                    Projection::Index(_) | Projection::Subslice { .. }
                )
            })
        }) {
            self.builder
                .emit_concrete(span, OperationKind::CheckPlace(place));
        }
    }

    // A failed projection can mean that evaluating its base diverged.
    // Do not evaluate the same syntax again as a temporary in that case.
    fn projection_base(&mut self, expression: &ast::Expr, origin: &str) -> Option<PlaceRef> {
        let base = match self.lower_place(expression) {
            Some(place) => place,
            None if self.builder.terminated => return None,
            None => {
                let expected = self.fresh_var(expression.span, origin);
                let value = self.lower_expr(expression, expected.clone());
                self.inference.equalize(
                    expected,
                    value.ty.clone(),
                    expression.span,
                    ExpectedSource::Contextual,
                );
                PlaceRef {
                    place: self.value_place(&value, expression.span),
                    ty: value.ty,
                }
            }
        };
        if self.is_never_term(&base.ty) {
            self.builder.close_unreachable(expression.span);
            return None;
        }
        Some(base)
    }

    fn lower_container_place(&mut self, expression: &ast::Expr, origin: &str) -> Option<PlaceRef> {
        let container = self.projection_base(expression, origin)?;
        let base = self.deref_reference_place(container);
        self.check_indexed_place(base.place, expression.span);
        Some(base)
    }

    fn deref_reference_place(&mut self, base: PlaceRef) -> PlaceRef {
        if let Some(ty) = self.direct_reference_target(&base.ty) {
            let place = self.project_place_ref(&base, Projection::Dereference);
            self.mark_reference_write_prefix(place);
            return PlaceRef { place, ty };
        }
        if !matches!(base.ty, TypeTerm::Var(_)) {
            return base;
        }
        // The projected type may still be a variable equalized to a reference
        // through field/generic inference. Indexing and slicing a reference
        // already apply the referent operation; only the mutation check needs
        // to know that the write passes through a reference. Mark the base
        // prefix without changing the existing projection chain.
        let snapshot = self.inference.solved_snapshot(self.types);
        let resolved = snapshot.resolve_term(&base.ty);
        if let Some(target) = self.direct_reference_target(&resolved) {
            // The referent operation (index/slice) must run on the target, not
            // on the reference descriptor cell. Insert the same implicit
            // dereference that the direct case uses, and still record that the
            // write passes through a reference for mutation checking.
            let place = self.project_place_ref(&base, Projection::Dereference);
            self.mark_reference_write_prefix(place);
            return PlaceRef { place, ty: target };
        }
        base
    }

    fn direct_reference_target(&self, ty: &TypeTerm) -> Option<TypeTerm> {
        match ty {
            TypeTerm::Reference { target, .. } => Some((**target).clone()),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Reference { target, .. }) => {
                    Some(TypeTerm::from_type(*target, self.types))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn index_expectation(&mut self, expression: &ast::Expr, origin: &str) -> TypeTerm {
        match &strip_parens(expression).kind {
            ast::ExprKind::Int(literal) if literal.value.is_some_and(|v| v > i64::MAX as u128) => {
                TypeTerm::Resolved(self.types.usize())
            }
            _ => self.fresh_var(expression.span, origin),
        }
    }

    fn lower_slice_bound(&mut self, expression: &ast::Expr, origin: &str) -> Result<LocalId, ()> {
        let expected = self.index_expectation(expression, origin);
        let value = self.lower_expr(expression, expected);
        if self.is_never_term(&value.ty) {
            self.builder.close_unreachable(expression.span);
            return Err(());
        }
        self.inference
            .integer_only(value.ty.clone(), expression.span);
        Ok(self.value_local(value, expression.span))
    }

    fn value_local(&mut self, value: Value, span: Span) -> LocalId {
        match value.operand {
            Operand::Local(local) => local,
            Operand::Constant(constant) => {
                let (local, destination) = self.new_temp(value.ty.clone(), span);
                self.builder.emit_concrete(
                    span,
                    OperationKind::Constant {
                        value: constant,
                        destination,
                    },
                );
                local
            }
        }
    }

    fn concrete_nominal(&mut self, ty: &TypeTerm) -> Option<crate::ids::TypeDefId> {
        if let Some(definition) = self.direct_concrete_nominal(ty) {
            return Some(definition);
        }
        // A local's recorded type may still be a variable equalized to a known
        // nominal through its initializer. Resolve a snapshot so field
        // projections are eager enough for implicit reference dereferences.
        let snapshot = self.inference.solved_snapshot(self.types);
        let resolved = snapshot.resolve_term(ty);
        self.direct_concrete_nominal(&resolved)
    }

    fn direct_concrete_nominal(&self, ty: &TypeTerm) -> Option<crate::ids::TypeDefId> {
        match ty {
            TypeTerm::Nominal { definition, .. } => Some(*definition),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Nominal { definition, .. }) => Some(*definition),
                _ => None,
            },
            _ => None,
        }
    }

    fn concrete_field(
        &mut self,
        ty: &TypeTerm,
        symbol: crate::ids::SymbolId,
    ) -> Option<crate::ids::FieldId> {
        let definition = self.concrete_nominal(ty)?;
        self.definitions
            .type_def(definition)?
            .field_by_symbol(symbol)
            .map(|field| field.id)
    }

    fn read_place(&mut self, place: PlaceRef, span: Span, mode: ReadMode) -> Value {
        self.read_with_claims(place, span, mode, Box::default())
    }

    fn read_with_claims(
        &mut self,
        place: PlaceRef,
        span: Span,
        mode: ReadMode,
        claims: Box<[Assumption]>,
    ) -> Value {
        if self.reject_slice_value(&place, span) {
            return self.poisoned(span);
        }
        let (local, destination) = self.new_temp(place.ty.clone(), span);
        let operation = DraftOperation::unresolved(
            SourceRef::new(span),
            UnresolvedOp::ReadPlace {
                place: place.place,
                destination,
                result_ty: place.ty.clone(),
            },
        );
        let point = self.builder.emit(operation.with_assumptions(claims));
        let key = self.fresh_request_key();
        self.inference
            .request_read_place(key, place.ty.clone(), place.ty.clone(), mode, span);
        self.sites.insert(point, key);
        // A read of the uninhabited type has no normal successor, even
        // when the source is a parameter or a projected field.
        if self.is_never_term(&place.ty) {
            self.builder.terminate(span, TerminatorKind::Abort);
        }
        Value {
            operand: Operand::Local(local),
            ty: place.ty,
        }
    }

    fn temporary_place_base(&self, place: &PlaceRef) -> Option<LocalId> {
        let (base, _, projected) = self.place_root_info(place.place)?;
        ((projected || self.pending_field_projections.contains_key(&place.place))
            && self.builder.local_role(base) == Some(LocalRole::Temporary))
        .then_some(base)
    }

    fn drop_temporary_place_base(&mut self, place: &PlaceRef, span: Span) {
        if let Some(base) = self.temporary_place_base(place) {
            self.emit_drop(base, CleanupReason::Temporary, span);
        }
    }

    fn finish_borrowed_place(&mut self, place: &PlaceRef, span: Span) {
        let Some(base) = self.temporary_place_base(place) else {
            return;
        };
        let ty = self.builder.local_type(base).cloned();
        if ty.is_some_and(|ty| self.type_is_reference(&ty) || self.snapshot_is_reference(&ty)) {
            self.emit_drop(base, CleanupReason::Temporary, span);
        } else {
            // A projected borrow can outlive the expression that created its owner.
            let frame = self
                .scopes
                .iter_mut()
                .rev()
                .find(|frame| {
                    frame.array_argument_spans.is_empty()
                        || frame.array_argument_spans.contains(&span)
                })
                .expect("a lexical scope owns every borrowed temporary");
            frame.locals.push(base);
            self.initialized.insert(base);
        }
    }

    fn borrow_place(&mut self, place: PlaceRef, mode: RefMode, span: Span) -> Value {
        self.borrow_with_claims(place, mode, span, Box::default())
    }

    fn borrow_with_claims(
        &mut self,
        place: PlaceRef,
        mode: RefMode,
        span: Span,
        claims: Box<[Assumption]>,
    ) -> Value {
        let ty = TypeTerm::Reference {
            mode,
            target: Box::new(place.ty.clone()),
        };
        let (local, destination) = self.new_temp(ty.clone(), span);
        let operation = DraftOperation::concrete(
            SourceRef::new(span),
            OperationKind::Borrow {
                source: place.place,
                mode,
                destination,
            },
        );
        self.builder.emit(operation.with_assumptions(claims));
        self.finish_borrowed_place(&place, span);
        Value {
            operand: Operand::Local(local),
            ty,
        }
    }

    fn reject_slice_value(&mut self, place: &PlaceRef, span: Span) -> bool {
        if self
            .direct_concrete_nominal(&place.ty)
            .and_then(|id| self.definitions.type_def(id)?.builtin())
            .is_some_and(BuiltinType::is_view_target)
        {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "a sequence view target can only be reborrowed",
                span,
            ));
            return true;
        }
        let is_slice = match &place.ty {
            TypeTerm::Slice { .. } => true,
            TypeTerm::Resolved(id) => matches!(self.types.get(*id), Some(TypeKind::Slice { .. })),
            _ => false,
        };
        if is_slice {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "a slice place must be borrowed or indexed",
                span,
            ));
        }
        is_slice
    }

    fn value_place(&mut self, value: &Value, span: Span) -> PlaceId {
        match value.operand {
            Operand::Local(local) => self.direct_place(local),
            Operand::Constant(constant) => {
                let (_local, place) = self.new_temp(value.ty.clone(), span);
                self.builder.emit_concrete(
                    span,
                    OperationKind::Constant {
                        value: constant,
                        destination: place,
                    },
                );
                place
            }
        }
    }

    fn place_root_info(&self, place: PlaceId) -> Option<(LocalId, bool, bool)> {
        let data = self.builder.place(place)?;
        let first_is_deref = matches!(data.projections.first(), Some(Projection::Dereference));
        Some((data.base, first_is_deref, !data.projections.is_empty()))
    }

    fn mark_reference_write_prefix(&mut self, place: PlaceId) {
        if let Some(place) = self.builder.place(place).cloned() {
            self.reference_write_prefixes.insert(place);
        }
    }

    /// Whether a write to this place passes through a reference dereference.
    ///
    /// Indexing and slicing a reference insert an implicit dereference, and an
    /// explicit `*` over a reference marks the resulting storage. Any later
    /// projection is still part of the referent, so binding mutability of the
    /// descriptor no longer applies.
    fn writes_through_reference(&self, place: PlaceId) -> bool {
        let Some(data) = self.builder.place(place) else {
            return false;
        };
        for length in 1..=data.projections.len() {
            let prefix = Place::new(data.base, data.projections[..length].to_vec());
            if self.reference_write_prefixes.contains(&prefix) {
                return true;
            }
        }
        false
    }

    fn binding_type(&self, local: LocalId) -> Option<TypeTerm> {
        self.known_local_ty
            .get(&local)
            .cloned()
            .or_else(|| self.builder.local_type(local).cloned())
    }

    fn type_is_reference(&self, ty: &TypeTerm) -> bool {
        match self.inference.resolve_term(ty) {
            TypeTerm::Reference { .. } => true,
            TypeTerm::Resolved(id) => {
                matches!(self.types.get(id), Some(TypeKind::Reference { .. }))
            }
            _ => false,
        }
    }

    /// Whether a not-yet-resolved term is already constrained to a reference.
    ///
    /// Field projections allocate a fresh result variable; a following `*` may
    /// be lowered before that variable is materialized. Solving a snapshot lets
    /// the mutation check recognize a reference field without changing the live
    /// inference state.
    fn snapshot_is_reference(&mut self, ty: &TypeTerm) -> bool {
        if !matches!(ty, TypeTerm::Var(_)) {
            return self.type_is_reference(ty);
        }
        let snapshot = self.inference.solved_snapshot(self.types);
        match snapshot.resolve_term(ty) {
            TypeTerm::Reference { .. } => true,
            TypeTerm::Resolved(id) => {
                matches!(self.types.get(id), Some(TypeKind::Reference { .. }))
            }
            _ => false,
        }
    }

    fn type_is_box(&self, ty: &TypeTerm) -> bool {
        match self.inference.resolve_term(ty) {
            TypeTerm::Nominal { definition, .. } => self
                .definitions
                .type_def(definition)
                .and_then(|definition| definition.builtin())
                .is_some_and(|builtin| builtin == BuiltinType::Box),
            TypeTerm::Resolved(id) => match self.types.get(id) {
                Some(TypeKind::Nominal { definition, .. }) => self
                    .definitions
                    .type_def(*definition)
                    .and_then(|definition| definition.builtin())
                    .is_some_and(|builtin| builtin == BuiltinType::Box),
                _ => false,
            },
            _ => false,
        }
    }

    fn callable_requires_mutable_binding(&mut self, place: &PlaceRef, span: Span) -> bool {
        let Some(body) = term_closure_body(&place.ty, self.types) else {
            return false;
        };
        if self.definitions.closure_mutates_environment(body) != Some(true) {
            return false;
        }
        let Some((base, _, _)) = self.place_root_info(place.place) else {
            return false;
        };
        let role = self.builder.local_role(base);
        if matches!(
            role,
            Some(LocalRole::Temporary | LocalRole::Environment | LocalRole::Return)
        ) {
            return false;
        }
        let void = TypeTerm::Resolved(self.types.void());
        let base_ty = self.binding_type(base).unwrap_or(void);
        if self.type_is_reference(&base_ty) {
            return false;
        }
        let mutable = self
            .builder
            .local_mutability(base)
            .unwrap_or(BindingMutability::Immutable)
            .is_mutable();
        if mutable {
            return false;
        }
        let declaration = self
            .builder
            .locals
            .get(base)
            .map(|declaration| declaration.source.primary)
            .unwrap_or(span);
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "cannot call a mutating closure through an immutable binding",
                span,
            )
            .with_related(declaration, "binding declared here")
            .with_note("use `let @name` to give the closure mutable control of its environment"),
        );
        true
    }

    /// Whether the prepared environment field at `index` holds a shared
    /// reference. Such a capture is readable but never writable through its
    /// field, even when the callable binding itself is mutable.
    fn capture_field_is_shared(&mut self, index: u32) -> bool {
        let mut field_ty = None;
        for capture in self.capture_places.values() {
            let Some(place) = self.builder.place(capture.place) else {
                continue;
            };
            if matches!(
                place.projections.as_slice(),
                [Projection::Dereference, Projection::TupleField(candidate)] if *candidate == index
            ) {
                field_ty = Some(capture.ty.clone());
                break;
            }
        }
        let Some(field_ty) = field_ty else {
            return false;
        };
        match self.inference.resolve_term(&field_ty) {
            TypeTerm::Reference {
                mode: RefMode::Shared,
                ..
            } => true,
            TypeTerm::Resolved(id) => matches!(
                self.types.get(id),
                Some(TypeKind::Reference {
                    mode: RefMode::Shared,
                    ..
                })
            ),
            _ => false,
        }
    }

    /// Reject writes and exclusive borrows through an immutable owned binding.
    /// Access through an ordinary reference is governed by the reference mode,
    /// not by the binding that stores it. Mutations of a closure environment are
    /// recorded so a call through an immutable callable binding can be rejected.
    fn check_mutation_allowed(&mut self, target: &PlaceRef, span: Span, action: &str) -> bool {
        let Some((base, first_is_deref, _)) = self.place_root_info(target.place) else {
            return true;
        };
        let role = self.builder.local_role(base);
        if role == Some(LocalRole::Environment) {
            // The environment owns each capture and its owned projections.
            // A reference stored in a capture grants separate access to its target.
            if let Some(place) = self.builder.place(target.place).cloned() {
                let projections = place.projections.as_slice();
                if !self.writes_through_reference(target.place) {
                    self.mutates_environment = true;
                } else if let [Projection::Dereference, Projection::TupleField(index), rest @ ..] =
                    projections
                {
                    if matches!(rest.first(), Some(Projection::Dereference))
                        && self.capture_field_is_shared(*index)
                    {
                        self.diagnostics.push(
                            Diagnostic::new(
                                DiagnosticCode::Type(TypeCode::Mismatch),
                                format!("cannot {action} through a shared reference"),
                                span,
                            )
                            .with_note("shared references are read-only"),
                        );
                        return false;
                    }
                }
            }
            return true;
        }
        if role == Some(LocalRole::Temporary) {
            return true;
        }
        if self.writes_through_reference(target.place) {
            return true;
        }
        let void = TypeTerm::Resolved(self.types.void());
        let mut base_ty = self.binding_type(base).unwrap_or(void);
        if !base_ty.variables().is_empty() {
            if let Some(id) = self.solved_type_id(&base_ty) {
                base_ty = TypeTerm::from_type(id, self.types);
            }
        }
        if self.type_is_reference(&base_ty) {
            let projection = self
                .builder
                .place(target.place)
                .and_then(|place| place.projections.first());
            let dereferences_referent = matches!(
                projection,
                Some(
                    Projection::Dereference
                        | Projection::Index(_)
                        | Projection::IndexCursor(_)
                        | Projection::Subslice { .. }
                )
            );
            if dereferences_referent {
                // Writing through the reference follows the reference's mode.
                return true;
            }
        }
        if !base_ty.variables().is_empty() {
            // Pattern and loop bindings can still have contextual types during
            // lowering. Defer their owned-mutation decision to the capability
            // analysis, which sees the solved type.
            return true;
        }
        if first_is_deref && self.type_is_box(&base_ty) {
            // An owned Box payload follows the handle's binding permissions.
        }
        let mutability = self
            .builder
            .local_mutability(base)
            .unwrap_or(BindingMutability::Immutable);
        if mutability.is_mutable() {
            return true;
        }
        let declaration = self
            .builder
            .locals
            .get(base)
            .map(|declaration| declaration.source.primary)
            .unwrap_or(span);
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("cannot {action} through an immutable binding"),
                span,
            )
            .with_related(declaration, "binding declared here")
            .with_note("use `let @name` (or a mutable parameter) to permit owned mutation"),
        );
        false
    }

    fn write_to_local(&mut self, local: LocalId, value: Value, span: Span) {
        // Keep the declared local type when one is already known. An
        // annotated binding such as `let f: fn(i64) -> i64 = |v| v + 1` is
        // stored from a closure-typed temporary, but later reads and moves of
        // the binding must use the declared function shape.
        let declared = self
            .known_local_ty
            .get(&local)
            .cloned()
            .or_else(|| self.builder.local_type(local).cloned())
            .unwrap_or_else(|| value.ty.clone());
        self.known_local_ty.insert(local, declared);
        self.builder.emit_concrete(
            span,
            OperationKind::Store {
                destination: local,
                incoming: value.operand,
            },
        );
        self.initialized.insert(local);
    }

    /// Redirect a freshly constructed aggregate temporary directly into a let
    /// binding. This avoids an intermediate whole-aggregate `Store`, whose
    /// analysis whole-fullness check cannot represent a unit variant with an
    /// inactive payload component.
    fn retarget_construction(&mut self, source: LocalId, destination: LocalId) -> bool {
        let Some(block) = self.builder.current else {
            return false;
        };
        let Some(block_data) = self.builder.blocks.get(block) else {
            return false;
        };
        let Some(operation) = block_data.operations.last() else {
            return false;
        };
        let target = if let Some(kind) = operation.as_concrete() {
            match kind {
                OperationKind::Construct {
                    destination: target,
                    ..
                } => *target,
                _ => return false,
            }
        } else {
            match &operation.kind {
                crate::mir::draft::DraftOpKind::Unresolved(UnresolvedOp::ArrayLiteral {
                    destination,
                    ..
                }) => *destination,
                _ => return false,
            }
        };
        let matches_source = self
            .builder
            .place(target)
            .is_some_and(|place| place.is_direct() && place.base == source);
        if !matches_source {
            return false;
        }
        let Some(place) = self.builder.places.get_mut(target) else {
            return false;
        };
        *place = Place::direct(destination);
        true
    }

    fn write_to_place(&mut self, target: PlaceRef, value: Value, span: Span) {
        // A place with pending named-field projections is still direct in the
        // draft body, but finalization will insert the resolved field in its
        // projection path. Treat it as projected now so the assignment writes
        // through that field instead of overwriting the whole base local.
        let pending = self
            .pending_field_projections
            .get(&target.place)
            .copied()
            .unwrap_or(0);
        let direct = pending == 0
            && self
                .builder
                .place(target.place)
                .map(Place::is_direct)
                .unwrap_or(false);
        if direct {
            let local = self
                .builder
                .place(target.place)
                .map(|place| place.base)
                .unwrap_or(LocalId::from_u32(0));
            self.write_to_local(local, value, span);
        } else {
            let source = self.value_place(&value, span);
            if let Some(place) = self.builder.place(target.place) {
                self.initialized.insert(place.base);
            }
            self.builder.emit_concrete(
                span,
                OperationKind::Move {
                    source,
                    destination: target.place,
                },
            );
        }
    }

    // ------------------------------------------------------------------
    // Expressions
    // ------------------------------------------------------------------

    fn lower_expr(&mut self, expression: &ast::Expr, expected: TypeTerm) -> Value {
        self.with_expression(expression.span, |ctx| {
            ctx.lower_expr_inner(expression, expected)
        })
        .unwrap_or_else(|| self.dummy(expression.span))
    }

    fn with_expression<T>(&mut self, span: Span, lower: impl FnOnce(&mut Self) -> T) -> Option<T> {
        self.builder.ensure_open(span);
        if self.depth > self.max_depth {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                "lowering recursion depth exceeded",
                span,
            ));
            return None;
        }
        self.depth += 1;
        // Operand temporaries belong to this expression until its consumer
        // takes them. Nested expressions leave their enclosing operands live.
        let scope = self.scopes.len() - 1;
        let pending = self.scopes[scope].pending_operands.len();
        let result = lower(self);
        self.scopes[scope].pending_operands.truncate(pending);
        self.depth -= 1;
        Some(result)
    }

    fn lower_unreachable_expr(&mut self, expression: &ast::Expr) {
        self.builder.close_unreachable(expression.span);
        let expected = self.fresh_var(expression.span, "unreachable operand");
        self.lower_expr(expression, expected);
        self.builder.close_unreachable(expression.span);
    }

    /// Lower an expression in a value-construction position.
    ///
    /// Value construction uses ordinary reads: a copyable place is copied and
    /// a noncopyable place must be written with an explicit `move`. This keeps
    /// aggregate fields, array elements, variant payloads, and `?` operands
    /// consistent with the rest of the source language.
    fn lower_expr_value(&mut self, expression: &ast::Expr, expected: TypeTerm) -> Value {
        self.builder.ensure_open(expression.span);
        let inner = strip_parens(expression);
        match &inner.kind {
            ast::ExprKind::Path(path) => self.lower_path_mode(path, expected, ReadMode::Copy),
            ast::ExprKind::Field(_)
            | ast::ExprKind::Index(_)
            | ast::ExprKind::Unary(ast::UnaryExpr {
                op: ast::UnaryOp::Deref,
                ..
            }) => self.lower_copy(inner, Box::default()),
            _ => self.lower_expr(expression, expected),
        }
    }

    fn lower_expr_inner(&mut self, expression: &ast::Expr, expected: TypeTerm) -> Value {
        match &expression.kind {
            ast::ExprKind::Int(literal) => {
                self.lower_int_literal(literal, false, expression.span, expected)
            }
            ast::ExprKind::Float(literal) => {
                self.lower_float_literal(literal, false, expression.span, expected)
            }
            ast::ExprKind::Bool(value) => {
                self.lower_bool_literal(*value, expression.span, expected)
            }
            ast::ExprKind::String(literal) => {
                self.lower_string_literal(literal, expression.span, expected)
            }
            ast::ExprKind::Path(path) => self.lower_path(path, expected),
            ast::ExprKind::Tuple(elements) => self.lower_tuple(elements, expression.span, expected),
            ast::ExprKind::Array(elements) => self.lower_array(elements, expression.span, expected),
            ast::ExprKind::Record(record) => self.lower_record(record, expected),
            ast::ExprKind::Block(block) => self.lower_block_value(block, expected),
            ast::ExprKind::UnsafeBlock(block) => {
                let previous = std::mem::replace(&mut self.assumptions_allowed, true);
                let value = match self.single_assumption(block) {
                    Some((kind, call)) => self.lower_assumption(kind, call, expected),
                    None => self.lower_block_value(block, expected),
                };
                self.assumptions_allowed = previous;
                value
            }
            ast::ExprKind::If(if_expr) => self.lower_if(if_expr, expected),
            ast::ExprKind::Proof(kind, condition) => {
                self.lower_proof(*kind, condition.as_deref(), expression.span, expected)
            }
            ast::ExprKind::Match(match_expr) => self.lower_match(match_expr, expected),
            ast::ExprKind::While(while_expr) => {
                self.lower_while(while_expr);
                self.loop_result(expression.span, expected)
            }
            ast::ExprKind::For(for_expr) => {
                self.lower_for(for_expr);
                self.loop_result(expression.span, expected)
            }
            ast::ExprKind::Closure(closure) => {
                self.lower_closure(closure, expected, expression.span)
            }
            ast::ExprKind::Unary(unary) => self.lower_unary(unary, expected),
            ast::ExprKind::Binary(binary) => self.lower_binary(binary, expected),
            ast::ExprKind::Call(call) => self.lower_call(call, expected),
            ast::ExprKind::Field(_) | ast::ExprKind::Index(_) => {
                self.lower_copy(expression, Box::default())
            }
            ast::ExprKind::Slice(_) => {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "a standalone slice value is not allowed",
                        expression.span,
                    )
                    .with_note("borrow a slice place explicitly, as in `&place[start..end]`"),
                );
                self.poisoned(expression.span)
            }
            ast::ExprKind::Generic(generic) => {
                let base = strip_parens(&generic.base);
                if let Some((definition, variant, arguments)) =
                    self.enum_variant_from_expression(expression)
                {
                    return self.lower_unit_variant(
                        definition,
                        variant,
                        arguments,
                        expected,
                        expression.span,
                    );
                }
                if let ast::ExprKind::Path(path) = &base.kind {
                    if let [segment] = path.segments.as_slice() {
                        if let Ok(Resolution::Global(def_id)) =
                            self.scope.resolve(&segment.name, segment.name_span)
                        {
                            return self.lower_function_item(
                                def_id,
                                generic.args.as_slice(),
                                expected,
                                expression.span,
                            );
                        }
                    }
                }
                self.reject_callable_type_arguments(generic.args_span);
                self.poisoned(expression.span)
            }
            ast::ExprKind::Cast(cast) => self.lower_cast(cast, expected),
            ast::ExprKind::Try(inner) => self.lower_try(inner, expected, expression.span),
            ast::ExprKind::Paren(inner) => self.lower_expr(inner, expected),
            ast::ExprKind::Invalid => self.dummy(expression.span),
        }
    }

    /// Lower `expression?` to an explicit `Result` tag test.
    ///
    /// The operand is evaluated exactly once. The `Ok` edge projects the
    /// payload and continues; the `Err` edge constructs the enclosing
    /// `Result::Err`, performs ordinary scope cleanup, and returns. The error
    /// type is shared with the enclosing result, so there is no conversion.
    fn lower_try(&mut self, inner: &ast::Expr, expected: TypeTerm, span: Span) -> Value {
        let Some(result_definition) = self.definitions.type_def_id("Result") else {
            self.internal("the prelude has no Result definition", span);
            let _ = self.lower_expr(inner, expected);
            return self.dummy(span);
        };
        let Some(result_type) = self.definitions.type_def(result_definition).cloned() else {
            self.internal("the prelude Result definition is missing", span);
            let _ = self.lower_expr(inner, expected);
            return self.dummy(span);
        };
        let Some(variants) = result_type.variants() else {
            self.internal("the prelude Result definition is not an enum", span);
            let _ = self.lower_expr(inner, expected);
            return self.dummy(span);
        };
        let variants = variants.to_vec();
        let Some(ok_variant) = variants
            .iter()
            .find(|variant| {
                self.definitions
                    .symbol_name(variant.name)
                    .is_some_and(|name| name == "Ok")
            })
            .cloned()
        else {
            self.internal("the prelude Result definition has no Ok variant", span);
            let _ = self.lower_expr(inner, expected);
            return self.dummy(span);
        };
        let Some(err_variant) = variants
            .iter()
            .find(|variant| {
                self.definitions
                    .symbol_name(variant.name)
                    .is_some_and(|name| name == "Err")
            })
            .cloned()
        else {
            self.internal("the prelude Result definition has no Err variant", span);
            let _ = self.lower_expr(inner, expected);
            return self.dummy(span);
        };

        if matches!(self.builder.kind, BodyKind::Generator) {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "`?` cannot be used in a generator body",
                    span,
                )
                .with_note("a generator has no enclosing Result error-return variant"),
            );
            let fallback = self.fresh_var(inner.span, "try operand");
            let _ = self.lower_expr(inner, fallback);
            return self.failed(expected.clone(), span);
        }

        if !self.may_be_result_term(&self.return_ty.clone(), result_definition) {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "`?` requires the enclosing function to return Result",
                    span,
                )
                .with_note("the error value has no Result error-return variant to propagate to"),
            );
            let fallback = self.fresh_var(inner.span, "try operand");
            let _ = self.lower_expr(inner, fallback);
            return self.failed(expected.clone(), span);
        }

        let ok_ty = self.fresh_var(span, "try success payload");
        let error_ty = self.fresh_var(span, "try error type");
        // Lower the operand without constraining it to Result first: an Option
        // or other non-Result must be diagnosed structurally instead of
        // producing a mismatched Result type as a side effect.
        let operand_expectation = self.fresh_var(inner.span, "try operand");
        let value = self.lower_expr_value(inner, operand_expectation);
        if self.is_never_term(&value.ty) {
            // A diverging operand is bottom: `?` never observes a payload.
            return self.stop_with_never(span);
        }
        if !self.may_be_result_term(&value.ty, result_definition) {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "`?` requires a Result operand",
                    span,
                )
                .with_note("Option propagation and non-Result operands are not supported"),
            );
            return self.failed(expected.clone(), span);
        }
        let operand_ty = TypeTerm::Nominal {
            definition: result_definition,
            arguments: vec![ok_ty.clone(), error_ty.clone()],
        };
        self.inference.equalize(
            value.ty.clone(),
            operand_ty.clone(),
            span,
            ExpectedSource::Other("try operand".to_owned()),
        );

        let success_ty = self.fresh_var(span, "try success type");
        let return_result = TypeTerm::Nominal {
            definition: result_definition,
            arguments: vec![success_ty, error_ty.clone()],
        };
        // Propagation preserves the error type in both directions. Ordinary
        // value coercion alone would allow a nested `never` to change type.
        self.inference.require_same_type(
            self.return_ty.clone(),
            return_result,
            span,
            ExpectedSource::Other("try return".to_owned()),
        );

        let result_place = self.value_place(&value, span);
        // Both Result variants have one field. Once it has moved, the
        // temporary carrier is dead, including its tag. Keeping that tag
        // across a loop would partition later iterations by earlier `?` sites.
        let temporary = value
            .operand
            .as_local()
            .filter(|&local| self.builder.local_role(local) == Some(LocalRole::Temporary));
        let ok_block = self.builder.alloc_block(span);
        let err_block = self.builder.alloc_block(span);
        let targets: Vec<_> = variants
            .iter()
            .map(|variant| {
                let target = if variant.id == ok_variant.id {
                    ok_block
                } else {
                    err_block
                };
                (variant.id, target)
            })
            .collect();
        self.builder.terminate(
            span,
            TerminatorKind::SwitchTag {
                value: result_place,
                targets,
            },
        );

        self.builder.start_block(err_block);
        let error_payload_ty = self.fresh_var(span, "try error payload");
        self.inference.variant_field(
            operand_ty.clone(),
            err_variant.id,
            0,
            error_payload_ty.clone(),
            span,
        );
        let error_place =
            self.project_place(result_place, Projection::VariantPayload(err_variant.id, 0));
        let (error_local, error_destination) = self.new_temp(error_payload_ty, span);
        self.builder.emit_concrete(
            span,
            OperationKind::Move {
                source: error_place,
                destination: error_destination,
            },
        );
        if let Some(local) = temporary {
            self.emit_drop(local, CleanupReason::Temporary, span);
        }
        let return_place = self.direct_place(self.return_local);
        self.builder.emit_concrete(
            span,
            OperationKind::Construct {
                kind: AggregateKind::Variant(err_variant.id, 1),
                fields: vec![Operand::Local(error_local)],
                destination: return_place,
            },
        );
        let mut skip = BTreeSet::new();
        skip.insert(error_local);
        skip.insert(self.return_local);
        self.emit_cleanup_all_except(CleanupReason::Return, span, &skip);
        self.builder.terminate(span, TerminatorKind::Return);

        self.builder.start_block(ok_block);
        self.inference
            .variant_field(operand_ty, ok_variant.id, 0, ok_ty.clone(), span);
        let ok_place =
            self.project_place(result_place, Projection::VariantPayload(ok_variant.id, 0));
        let (ok_local, ok_destination) = self.new_temp(ok_ty.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Move {
                source: ok_place,
                destination: ok_destination,
            },
        );
        if let Some(local) = temporary {
            self.emit_drop(local, CleanupReason::Temporary, span);
        }
        Value {
            operand: Operand::Local(ok_local),
            ty: ok_ty,
        }
    }

    fn may_be_result_term(
        &self,
        term: &TypeTerm,
        result_definition: crate::ids::TypeDefId,
    ) -> bool {
        match term {
            TypeTerm::Var(_) => true,
            TypeTerm::Nominal { definition, .. } => *definition == result_definition,
            TypeTerm::Resolved(id) => matches!(
                self.types.get(*id),
                Some(TypeKind::Nominal { definition, .. })
                    if *definition == result_definition
            ),
            _ => false,
        }
    }

    fn lower_path(&mut self, path: &ast::PathExpr, expected: TypeTerm) -> Value {
        self.lower_path_mode(path, expected, ReadMode::Copy)
    }

    fn unknown_value_path(&mut self, path: &ast::PathExpr) {
        let name = path
            .segments
            .iter()
            .map(|segment| segment.name.as_str())
            .collect::<Vec<_>>()
            .join("::");
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::UnknownName),
            format!("unresolved value path `{name}`"),
            path.span,
        ));
    }

    fn lower_path_mode(
        &mut self,
        path: &ast::PathExpr,
        expected: TypeTerm,
        mode: ReadMode,
    ) -> Value {
        let segment = match path.segments.as_slice() {
            [segment] => segment,
            [type_segment, variant_segment]
                if self.definitions.type_def_id(&type_segment.name).is_some() =>
            {
                return self.lower_unit_variant_path(path, type_segment, variant_segment, expected);
            }
            _ => {
                if let Some(first) = path.segments.first() {
                    if self.definitions.type_def_id(&first.name).is_none() {
                        self.diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::UnknownName),
                            format!("unknown type `{}`", first.name),
                            first.name_span,
                        ));
                        return self.poisoned(path.span);
                    }
                }
                self.unknown_value_path(path);
                return self.poisoned(path.span);
            }
        };
        match self.scope.resolve(&segment.name, segment.name_span) {
            Ok(Resolution::Local(_)) => {
                let Some(place) = self.lower_place_inner(&ast::Expr {
                    kind: ast::ExprKind::Path(path.clone()),
                    span: path.span,
                }) else {
                    return self.dummy(path.span);
                };
                self.read_place(place, path.span, mode)
            }
            Ok(Resolution::Global(def_id)) => {
                self.lower_function_item(def_id, &[], expected, path.span)
            }
            Ok(Resolution::Capture { binding, .. }) => {
                if let Some(capture) = self.capture_places.get(&binding.id).cloned() {
                    self.read_place(capture, path.span, mode)
                } else {
                    self.unsupported("captured value reads", segment.name_span);
                    self.poisoned(path.span)
                }
            }
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                self.dummy(path.span)
            }
        }
    }

    /// Reborrow a reference-typed parameter when it is passed to another
    /// reference parameter.
    ///
    /// Parameters are loan providers: passing `m: &mut T` to a `&mut T`
    /// parameter borrows `*m` for the call instead of moving the parameter
    /// reference. Locals that merely hold an exclusive reference still require
    /// an explicit `move`, preserving the source-level afford-ance rule.
    fn reborrow_parameter_reference(
        &mut self,
        expression: &ast::Expr,
        convention: ArgumentConvention,
    ) -> Option<Value> {
        if !matches!(
            convention,
            ArgumentConvention::Reference(RefMode::Exclusive)
        ) {
            return None;
        }
        let inner = strip_parens(expression);
        let place = self.lower_place(inner)?;
        let base = self.builder.place(place.place)?.base;
        if self.builder.local_role(base) != Some(LocalRole::Parameter) {
            return None;
        }
        let resolved = self.inference.resolve_term(&place.ty);
        if !matches!(
            resolved,
            TypeTerm::Reference {
                mode: RefMode::Exclusive,
                ..
            }
        ) {
            return None;
        }
        let target = self.dereference_target(&place.ty, inner.span);
        let ty = TypeTerm::Reference {
            mode: RefMode::Exclusive,
            target: Box::new(target),
        };
        let source = self.project_place(place.place, Projection::Dereference);
        let (local, destination) = self.new_temp(ty.clone(), inner.span);
        self.builder.emit_concrete(
            inner.span,
            OperationKind::Borrow {
                source,
                mode: RefMode::Exclusive,
                destination,
            },
        );
        Some(Value {
            operand: Operand::Local(local),
            ty,
        })
    }

    fn expected_parameter_vacancies(&mut self, expected: &TypeTerm) -> Option<Vec<bool>> {
        if let Some(vacancies) = self.resolved_parameter_vacancies(expected) {
            return Some(vacancies);
        }
        // The expected type may still be a variable that is equalized to a
        // callable through a generic substitution. Solve a snapshot so the
        // vacancy metadata on the resolved signature is not erased by the
        // `TypeTerm::Function` representation (which carries no vacancy bits).
        let snapshot = self.inference.solved_snapshot(self.types);
        let resolved = snapshot.resolve_term(expected);
        self.resolved_parameter_vacancies(&resolved)
    }

    fn resolved_parameter_vacancies(&self, expected: &TypeTerm) -> Option<Vec<bool>> {
        match expected {
            TypeTerm::Function {
                parameters,
                vacancies,
                ..
            } => {
                if parameters.len() == vacancies.len() {
                    Some(vacancies.clone())
                } else {
                    Some(vec![false; parameters.len()])
                }
            }
            TypeTerm::Closure {
                arguments,
                vacancies,
                ..
            } => {
                if arguments.len() == vacancies.len() {
                    Some(vacancies.clone())
                } else {
                    Some(vec![false; arguments.len()])
                }
            }
            TypeTerm::Resolved(id) => match self.types.get(*id)? {
                TypeKind::Function(signature) => {
                    let signature = self.types.callable(*signature)?;
                    Some(
                        signature
                            .parameters
                            .iter()
                            .map(|parameter| parameter.permits_vacancy_on_error)
                            .collect(),
                    )
                }
                TypeKind::Closure {
                    arguments,
                    vacancies,
                    ..
                } => {
                    if arguments.len() == vacancies.len() {
                        Some(vacancies.clone())
                    } else {
                        Some(vec![false; arguments.len()])
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Construct a callable for a named top-level function.
    fn lower_function_item(
        &mut self,
        def_id: crate::ids::DefId,
        explicit_types: &[ast::Type],
        expected: TypeTerm,
        span: Span,
    ) -> Value {
        let Some(value) = self
            .definitions
            .values()
            .find(|candidate| candidate.def_id == def_id)
            .cloned()
        else {
            self.unsupported("this function item", span);
            return self.poisoned(span);
        };
        if value.kind != ValueKind::Function {
            self.unsupported("this function item", span);
            return self.poisoned(span);
        }
        let Some(target_body) = self.body_of.get(&value.def_id).copied() else {
            self.unsupported("this function item", span);
            return self.poisoned(span);
        };

        if let Some(expected_vacancies) = self.expected_parameter_vacancies(&expected) {
            if expected_vacancies.len() == value.params.len() {
                for (index, (expected_vacant, parameter)) in expected_vacancies
                    .iter()
                    .zip(value.params.iter())
                    .enumerate()
                {
                    if *expected_vacant != parameter.vacant {
                        self.diagnostics.push(
                            Diagnostic::new(
                                DiagnosticCode::Type(TypeCode::Mismatch),
                                format!("vacancy contract mismatch for parameter {index}"),
                                span,
                            )
                            .with_note(
                                "a callable value cannot add or drop a `vacant` parameter contract",
                            ),
                        );
                        break;
                    }
                }
            }
        }

        let generic_ids: Vec<GenericParamId> =
            value.generics.iter().map(|generic| generic.id).collect();
        if !explicit_types.is_empty() && explicit_types.len() != generic_ids.len() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "function value expects {} type argument(s), found {}",
                    generic_ids.len(),
                    explicit_types.len()
                ),
                span,
            ));
        }
        let explicit_terms: Vec<_> = explicit_types
            .iter()
            .map(|ty| self.resolve_annotation(ty))
            .collect();
        let mut substitution = BTreeMap::new();
        let mut type_argument_terms = Vec::with_capacity(generic_ids.len());
        for (index, parameter) in generic_ids.iter().enumerate() {
            let term = explicit_terms
                .get(index)
                .cloned()
                .unwrap_or_else(|| self.fresh_var(span, "function value type argument"));
            substitution.insert(*parameter, term.clone());
            type_argument_terms.push(term);
        }
        let parameter_terms: Vec<TypeTerm> = value
            .params
            .iter()
            .map(|parameter| {
                substitute_term(TypeTerm::from_type(parameter.ty, self.types), &substitution)
            })
            .collect();
        let result_ty =
            substitute_term(TypeTerm::from_type(value.result, self.types), &substitution);
        if let (Some(parameters), Some(result)) = self.expected_closure_parts(&expected) {
            let vacancies: Vec<_> = value.params.iter().map(|p| p.vacant).collect();
            self.inference.equalize(
                TypeTerm::Function {
                    parameters: parameter_terms.clone(),
                    vacancies: vacancies.clone(),
                    result: Box::new(result_ty.clone()),
                },
                TypeTerm::Function {
                    parameters,
                    vacancies,
                    result: Box::new(result),
                },
                span,
                ExpectedSource::Contextual,
            );
        }
        let body_id = self.function_item_adapter(
            &value,
            target_body,
            &parameter_terms,
            &result_ty,
            type_argument_terms,
            span,
        );
        let function_ty = TypeTerm::Function {
            parameters: parameter_terms,
            result: Box::new(result_ty.clone()),
            vacancies: value
                .params
                .iter()
                .map(|parameter| parameter.vacant)
                .collect(),
        };
        let (local, destination) = self.new_temp(function_ty.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { body: body_id },
                fields: Vec::new(),
                destination,
            },
        );
        self.inference.closure_result(body_id, result_ty);
        self.inference.equalize(
            function_ty.clone(),
            expected,
            span,
            ExpectedSource::Contextual,
        );
        Value {
            operand: Operand::Local(local),
            ty: function_ty,
        }
    }

    /// Each use constructs a new callable. Share its empty forwarding body
    /// only when neither the target nor its enclosing scope supplies type arguments.
    fn function_item_adapter(
        &mut self,
        value: &ValueDef,
        target_body: BodyId,
        parameter_terms: &[TypeTerm],
        result_ty: &TypeTerm,
        type_argument_terms: Vec<TypeTerm>,
        span: Span,
    ) -> BodyId {
        let shared = value.generics.is_empty() && self.generic_scope.is_empty();
        if shared {
            if let Some(&body) = self.closure_ids.adapters.get(&value.def_id) {
                return body;
            }
        }
        let body_id = self.closure_ids.fresh();
        // Shared code belongs to the definition. Each construction keeps its use span.
        let span = if shared { value.span } else { span };
        self.definitions.set_closure_copyable(body_id, true);
        self.definitions
            .set_closure_mutates_environment(body_id, false);

        let environment_ty = TypeTerm::Internal(InternalType::CallableEnvironment);
        let mut builder = DraftBuilder::new(body_id, SignatureId::from_u32(0), BodyKind::Closure);
        let root_scope = builder.alloc_scope(ScopeData::new(None, None));
        builder.alloc_local(LocalDecl::new(
            environment_ty,
            SourceRef::new(span),
            root_scope,
            LocalRole::Environment,
            BindingMutability::Immutable,
        ));
        let mut parameter_locals = Vec::with_capacity(value.params.len());
        for term in parameter_terms {
            let ty = term.clone();
            let local = builder.alloc_local(LocalDecl::new(
                ty,
                SourceRef::new(span),
                root_scope,
                LocalRole::Parameter,
                BindingMutability::Immutable,
            ));
            parameter_locals.push(local);
        }
        let return_local = builder.alloc_local(LocalDecl::new(
            result_ty.clone(),
            SourceRef::new(span),
            root_scope,
            LocalRole::Return,
            BindingMutability::Immutable,
        ));
        builder.return_local = Some(return_local);
        let _entry = builder.new_block(span);
        let return_place = builder.alloc_place(Place::direct(return_local));
        let arguments: Vec<crate::mir::CallArgument> = parameter_locals
            .iter()
            .zip(value.params.iter())
            .map(|(local, parameter)| {
                let convention = if parameter.vacant {
                    ArgumentConvention::Vacant
                } else {
                    self.types
                        .get(parameter.ty)
                        .and_then(|kind| match kind {
                            TypeKind::Reference { mode, .. } => {
                                Some(ArgumentConvention::Reference(*mode))
                            }
                            _ => None,
                        })
                        .unwrap_or(ArgumentConvention::Value)
                };
                crate::mir::CallArgument {
                    operand: Operand::Local(*local),
                    convention,
                }
            })
            .collect();
        let point = builder.current_terminator_point();
        let continuation = builder.alloc_block(span);
        let site = CallSiteId::from_u32(0);
        let type_arguments = if type_argument_terms.is_empty() {
            Vec::new()
        } else {
            vec![TypeId::from_u32(0); type_argument_terms.len()]
        };
        builder.terminate(
            span,
            TerminatorKind::Call {
                site,
                target: CallTarget::Direct(target_body),
                arguments,
                destination: return_place,
                continuation,
                type_arguments,
            },
        );
        builder.start_block(continuation);
        builder.terminate(span, TerminatorKind::Return);

        let mut call_type_args = BTreeMap::new();
        if !type_argument_terms.is_empty() {
            call_type_args.insert(point, type_argument_terms);
        }
        self.closures.push(ClosureChild {
            body: builder.finish(),
            children: Vec::new(),
            sites: BTreeMap::new(),
            call_type_args,
            diagnostics: Vec::new(),
            parameters: parameter_terms.to_vec(),
            result: result_ty.clone(),
            captures: Vec::new(),
            vacant_params: value
                .params
                .iter()
                .map(|p| p.vacant.then_some(span))
                .collect(),
            definition: value.def_id,
            span,
        });
        if shared {
            self.closure_ids.adapters.insert(value.def_id, body_id);
        }
        body_id
    }

    // ------------------------------------------------------------------
    // Records, variants, and match
    // ------------------------------------------------------------------

    fn resolve_nominal_path(
        &mut self,
        expression: &ast::Expr,
    ) -> Option<(crate::ids::TypeDefId, Option<Vec<TypeTerm>>)> {
        match &expression.kind {
            ast::ExprKind::Paren(inner) => self.resolve_nominal_path(inner),
            ast::ExprKind::Path(path) => {
                let [segment] = path.segments.as_slice() else {
                    return None;
                };
                self.definitions
                    .type_def_id(&segment.name)
                    .map(|definition| (definition, None))
            }
            ast::ExprKind::Generic(generic) => {
                let ast::ExprKind::Path(path) = &generic.base.kind else {
                    return None;
                };
                let [segment] = path.segments.as_slice() else {
                    return None;
                };
                let definition = self.definitions.type_def_id(&segment.name)?;
                let arguments = generic
                    .args
                    .iter()
                    .map(|argument| self.resolve_annotation(argument))
                    .collect();
                Some((definition, Some(arguments)))
            }
            _ => None,
        }
    }

    fn nominal_arguments_from(
        &mut self,
        expected: &TypeTerm,
        definition: crate::ids::TypeDefId,
        arity: usize,
    ) -> Option<Vec<TypeTerm>> {
        match expected {
            TypeTerm::Nominal {
                definition: candidate,
                arguments,
            } if *candidate == definition && arguments.len() == arity => Some(arguments.clone()),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Nominal {
                    definition: candidate,
                    arguments,
                }) if *candidate == definition && arguments.len() == arity => Some(
                    arguments
                        .iter()
                        .map(|argument| TypeTerm::from_type(*argument, self.types))
                        .collect(),
                ),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn nominal_for_definition(
        &mut self,
        definition: crate::ids::TypeDefId,
        explicit: Option<Vec<TypeTerm>>,
        expected: &TypeTerm,
        span: Span,
    ) -> TypeTerm {
        let arity = self.definitions.generic_arity(definition).unwrap_or(0);
        let arguments = match explicit {
            Some(arguments) if arguments.len() == arity => arguments,
            Some(arguments) => {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::ArityMismatch),
                    format!(
                        "type expects {arity} generic argument(s), found {}",
                        arguments.len()
                    ),
                    span,
                ));
                (0..arity)
                    .map(|_| self.fresh_var(span, "generic argument"))
                    .collect()
            }
            None => match self.nominal_arguments_from(expected, definition, arity) {
                Some(arguments) => arguments,
                None => (0..arity)
                    .map(|_| self.fresh_var(span, "generic argument"))
                    .collect(),
            },
        };
        TypeTerm::Nominal {
            definition,
            arguments,
        }
    }

    pub(crate) fn project_place(&mut self, base: PlaceId, projection: Projection) -> PlaceId {
        let place = self
            .builder
            .place(base)
            .cloned()
            .map(|mut place| {
                place.push_projection(projection);
                place
            })
            .unwrap_or_else(|| Place::direct(LocalId::from_u32(0)));
        self.builder.alloc_place(place)
    }

    /// Extend a place reference by one projection.
    ///
    /// A chain that already contains deferred named fields has to stay on one
    /// shared place so finalization can insert those fields in source order.
    /// Otherwise the projection is applied to a fresh place as usual.
    fn project_place_ref(&mut self, base: &PlaceRef, projection: Projection) -> PlaceId {
        if self
            .pending_field_projections
            .get(&base.place)
            .copied()
            .unwrap_or(0)
            == 0
        {
            return self.project_place(base.place, projection);
        }
        if let Some(place) = self.builder.place_mut(base.place) {
            place.push_projection(projection);
        }
        base.place
    }

    pub(crate) fn pattern_alloc_block(&mut self, span: Span) -> BlockId {
        self.builder.alloc_block(span)
    }

    pub(crate) fn pattern_start_block(&mut self, block: BlockId) {
        self.builder.start_block(block);
    }

    pub(crate) fn pattern_terminate(&mut self, span: Span, kind: TerminatorKind) {
        self.builder.terminate(span, kind);
    }

    pub(crate) fn pattern_emit(&mut self, span: Span, kind: OperationKind) -> ProgramPoint {
        self.builder.emit_concrete(span, kind)
    }

    pub(crate) fn allocate_pattern_local(
        &mut self,
        ty: TypeTerm,
        source: SourceRef,
        mutability: BindingMutability,
    ) -> LocalId {
        let scope = self.current_scope();
        let local = self.builder.alloc_local(LocalDecl::new(
            ty.clone(),
            source,
            scope,
            LocalRole::Binding,
            mutability,
        ));
        self.known_local_ty.insert(local, ty);
        self.initialized.insert(local);
        if let Some(frame) = self.scopes.last_mut() {
            frame.locals.push(local);
        }
        local
    }

    fn resolve_enum_variant(
        &mut self,
        type_segment: &ast::PathExprSegment,
        variant_segment: &ast::PathExprSegment,
        span: Span,
    ) -> Option<(crate::ids::TypeDefId, crate::types::VariantDef)> {
        let Some(definition_id) = self.definitions.type_def_id(&type_segment.name) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unknown enum type `{}`", type_segment.name),
                type_segment.name_span,
            ));
            return None;
        };
        let Some(definition) = self.definitions.type_def(definition_id) else {
            self.internal("enum definition is not present", type_segment.name_span);
            return None;
        };
        if definition.variants().is_none() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("`{}` is not an enum", type_segment.name),
                type_segment.name_span,
            ));
            return None;
        }
        let Some(variant) = self
            .definitions
            .variant_by_name(definition_id, &variant_segment.name)
            .cloned()
        else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!(
                    "enum `{}` has no variant `{}`",
                    type_segment.name, variant_segment.name
                ),
                span,
            ));
            return None;
        };
        Some((definition_id, variant))
    }

    fn enum_variant_from_expression(
        &mut self,
        expression: &ast::Expr,
    ) -> Option<(
        crate::ids::TypeDefId,
        crate::types::VariantDef,
        Option<Vec<TypeTerm>>,
    )> {
        let (expression, arguments) = match &strip_parens(expression).kind {
            ast::ExprKind::Generic(generic) => (strip_parens(&generic.base), Some(&generic.args)),
            _ => (strip_parens(expression), None),
        };
        let ast::ExprKind::Path(path) = &expression.kind else {
            return None;
        };
        let [type_segment, variant_segment] = path.segments.as_slice() else {
            return None;
        };
        self.definitions.type_def_id(&type_segment.name)?;
        let (definition, variant) =
            self.resolve_enum_variant(type_segment, variant_segment, path.span)?;
        let arguments =
            arguments.map(|args| args.iter().map(|t| self.resolve_annotation(t)).collect());
        Some((definition, variant, arguments))
    }

    fn lower_unit_variant_path(
        &mut self,
        path: &ast::PathExpr,
        type_segment: &ast::PathExprSegment,
        variant_segment: &ast::PathExprSegment,
        expected: TypeTerm,
    ) -> Value {
        let Some((definition_id, variant)) =
            self.resolve_enum_variant(type_segment, variant_segment, path.span)
        else {
            return self.dummy(path.span);
        };
        self.lower_unit_variant(definition_id, variant, None, expected, path.span)
    }

    fn lower_unit_variant(
        &mut self,
        definition_id: crate::ids::TypeDefId,
        variant: crate::types::VariantDef,
        arguments: Option<Vec<TypeTerm>>,
        expected: TypeTerm,
        span: Span,
    ) -> Value {
        if !variant.payload.is_empty() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "variant `{}` expects {} payload value(s)",
                    self.definitions
                        .symbol_name(variant.name)
                        .unwrap_or("<variant>"),
                    variant.payload.len()
                ),
                span,
            ));
            return self.dummy(span);
        }
        let base_ty = self.nominal_for_definition(definition_id, arguments, &expected, span);
        self.inference
            .equalize(base_ty.clone(), expected, span, ExpectedSource::Contextual);
        self.build_variant(base_ty, &variant, Vec::new(), span)
    }

    fn build_variant(
        &mut self,
        base_ty: TypeTerm,
        variant: &crate::types::VariantDef,
        fields: Vec<Operand>,
        span: Span,
    ) -> Value {
        let (local, destination) = self.new_temp(base_ty.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Construct {
                kind: AggregateKind::Variant(variant.id, variant.payload.len() as u32),
                fields,
                destination,
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: base_ty,
        }
    }

    fn lower_variant_call(
        &mut self,
        definition_id: crate::ids::TypeDefId,
        variant: crate::types::VariantDef,
        arguments: Option<Vec<TypeTerm>>,
        call: &ast::CallExpr,
        expected: TypeTerm,
    ) -> Value {
        if variant.payload.is_empty() && call.args.is_empty() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                "unit variants omit parentheses",
                call.span,
            ));
            return self.dummy(call.span);
        }
        let base_ty = self.nominal_for_definition(definition_id, arguments, &expected, call.span);
        self.inference.equalize(
            base_ty.clone(),
            expected,
            call.span,
            ExpectedSource::Contextual,
        );
        let mut fields = Vec::with_capacity(call.args.len());
        let mut saw_never = false;
        for (index, argument) in call.args.iter().enumerate() {
            if argument.vacant {
                self.unsupported("vacant variant arguments", argument.span);
            }
            let payload_expectation = self.variant_payload_expectation(
                definition_id,
                &base_ty,
                variant.payload.get(index).copied(),
                argument.expr.span,
            );
            let value = self.lower_expr_value(&argument.expr, payload_expectation.clone());
            if self.is_never_term(&value.ty) {
                saw_never = true;
                self.inference
                    .bottom_default(payload_expectation, argument.span, Vec::new());
            } else if index < variant.payload.len() {
                self.inference.variant_field(
                    base_ty.clone(),
                    variant.id,
                    index,
                    value.ty.clone(),
                    argument.span,
                );
            }
            self.hold_operand(value.operand);
            fields.push(value.operand);
        }
        if saw_never {
            return self.stop_with_never(call.span);
        }
        if fields.len() != variant.payload.len() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "variant expects {} payload value(s), found {}",
                    variant.payload.len(),
                    fields.len()
                ),
                call.span,
            ));
            return self.dummy(call.span);
        }
        self.build_variant(base_ty, &variant, fields, call.span)
    }

    fn parameter_convention(&self, ty: TypeId) -> ArgumentConvention {
        match self.types.get(ty) {
            Some(TypeKind::Reference { mode, .. }) => ArgumentConvention::Reference(*mode),
            _ => ArgumentConvention::Value,
        }
    }

    fn simple_capture_source(&mut self, expression: &ast::Expr) -> Option<BindingId> {
        match &expression.kind {
            ast::ExprKind::Path(path) => {
                let [segment] = path.segments.as_slice() else {
                    return None;
                };
                match self.scope.resolve(&segment.name, segment.name_span) {
                    Ok(Resolution::Local(local)) => Some(local.binding),
                    Ok(Resolution::Capture { binding, .. }) => Some(binding.id),
                    Ok(Resolution::Global(_)) | Err(_) => None,
                }
            }
            ast::ExprKind::Paren(inner) => self.simple_capture_source(inner),
            ast::ExprKind::Unary(unary)
                if matches!(
                    unary.op,
                    ast::UnaryOp::Move
                        | ast::UnaryOp::Ref
                        | ast::UnaryOp::RefMut
                        | ast::UnaryOp::Pos
                        | ast::UnaryOp::Neg
                ) =>
            {
                self.simple_capture_source(&unary.expr)
            }
            _ => None,
        }
    }

    fn place_for_resolution(&mut self, resolution: Resolution, span: Span) -> Option<PlaceRef> {
        match resolution {
            Resolution::Local(local) => {
                if let Some(capture) = self.capture_places.get(&local.binding) {
                    return Some(capture.clone());
                }
                let Some(local_id) = self.bindings.get(&local.binding).copied() else {
                    self.internal(format!("binding {} has no MIR local", local.binding), span);
                    return None;
                };
                let ty = self
                    .known_local_ty
                    .get(&local_id)
                    .cloned()
                    .or_else(|| self.builder.local_type(local_id).cloned())
                    .unwrap_or_else(|| TypeTerm::Resolved(self.types.void()));
                let place = self.direct_place(local_id);
                Some(PlaceRef { place, ty })
            }
            Resolution::Capture { binding, .. } => {
                if let Some(capture) = self.capture_places.get(&binding.id) {
                    Some(capture.clone())
                } else {
                    self.unsupported("captured value", span);
                    None
                }
            }
            Resolution::Global(_) => {
                self.unsupported("global value", span);
                None
            }
        }
    }

    fn expected_closure_parts(
        &mut self,
        expected: &TypeTerm,
    ) -> (Option<Vec<TypeTerm>>, Option<TypeTerm>) {
        let resolved = self.inference.resolve_term(expected);
        match resolved {
            TypeTerm::Function {
                parameters, result, ..
            } => (Some(parameters), Some(*result)),
            TypeTerm::Closure {
                body, arguments, ..
            } => (
                Some(arguments),
                self.inference.closure_result_type(body).cloned(),
            ),
            TypeTerm::Resolved(id) => match self.types.get(id).cloned() {
                Some(TypeKind::Function(signature)) => {
                    let Some(signature) = self.types.callable(signature).cloned() else {
                        return (None, None);
                    };
                    let parameters = signature
                        .parameters
                        .iter()
                        .map(|parameter| TypeTerm::from_type(parameter.passing_type, self.types))
                        .collect();
                    let result = TypeTerm::from_type(signature.result, self.types);
                    (Some(parameters), Some(result))
                }
                Some(TypeKind::Closure {
                    body, arguments, ..
                }) => (
                    Some(
                        arguments
                            .iter()
                            .map(|argument| TypeTerm::from_type(*argument, self.types))
                            .collect(),
                    ),
                    self.inference.closure_result_type(body).cloned(),
                ),
                _ => (None, None),
            },
            _ => (None, None),
        }
    }

    fn term_convention(&self, term: &TypeTerm) -> ArgumentConvention {
        match term {
            TypeTerm::Reference { mode, .. } => ArgumentConvention::Reference(*mode),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Reference { mode, .. }) => ArgumentConvention::Reference(*mode),
                _ => ArgumentConvention::Value,
            },
            _ => ArgumentConvention::Value,
        }
    }

    /// Lower one closure expression into an environment construction plus a
    /// separate closure body.
    ///
    /// Capture discovery uses a cloned [`ScopeStack`] and
    /// [`ScopeStack::resolve_closure_expr`] as a pre-scan. The pre-scan supplies
    /// the explicit captures in written order and the remaining implicit
    /// captures in first-resolved-use order. The real scope stack then enters a
    /// closure with those names so the body sees them as ordinary locals; this
    /// lowering maps those bindings to environment fields instead of storage
    /// locals. Capture initializers themselves are lowered in the enclosing
    /// computation, before `enter_closure`, so an initializer `?` targets the
    /// enclosing result. The body is lowered into its own `BodyKind::Closure`
    /// body, where `?` and `return` target the closure result.
    ///
    /// The hidden environment parameter has type
    /// `InternalType::CallableEnvironment` and is treated as an exclusive
    /// package handle. A capture place is
    /// `env.Dereference.TupleField(index)`; reads, moves, borrows, assignments,
    /// and compound assignments all use that same projection path.
    fn lower_closure(
        &mut self,
        closure: &ast::ClosureExpr,
        expected: TypeTerm,
        span: Span,
    ) -> Value {
        let captures: ClosureCaptures = {
            let mut probe = self.scope.clone();
            // Interface selection has already resolved a frame's next operation.
            // Exclude that generated callee from closure capture discovery.
            probe.add_global(
                crate::frontend::interfaces::frames::FRAME_NEXT,
                DefId::from_u32(0),
            );
            match probe.resolve_closure_expr(closure) {
                Ok(captures) => captures,
                Err(diagnostic) => {
                    self.diagnostics.push(diagnostic);
                    self.unsupported("closure error recovery", span);
                    return self.poisoned(span);
                }
            }
        };

        let explicit_len = closure.captures.len();
        let mut field_values = Vec::with_capacity(explicit_len);
        let mut inputs = Vec::with_capacity(explicit_len + captures.implicit.len());
        let mut diverges = false;
        for capture in &closure.captures {
            let initializer_expectation = self.fresh_var(capture.init.span, "capture initializer");
            let value = self.lower_expr(&capture.init, initializer_expectation);
            if let Some(annotated) = &capture.ty {
                let annotated = self.resolve_annotation(annotated);
                self.inference.equalize(
                    value.ty.clone(),
                    annotated,
                    capture.span,
                    ExpectedSource::Annotation,
                );
            }
            if self.is_never_term(&value.ty) {
                // Later captures and the closure body still need checking.
                // No path from the initializer can construct this environment.
                diverges = true;
                self.builder.close_unreachable(capture.init.span);
                self.builder.new_block(span);
            }
            self.hold_operand(value.operand);
            field_values.push(value);
            let source = self.simple_capture_source(&capture.init);
            inputs.push(ExplicitCaptureInput::new(
                capture.name.clone(),
                capture.name_span,
                source,
            ));
        }

        let implicit_uses: Vec<(String, Span)> = captures
            .uses
            .iter()
            .filter(|capture| !capture.explicit)
            .map(|capture| (capture.name.clone(), capture.span))
            .collect();
        let mut implicit_values = Vec::with_capacity(implicit_uses.len());
        for (name, use_span) in &implicit_uses {
            let resolution = match self.scope.resolve(name, *use_span) {
                Ok(resolution) => resolution,
                Err(diagnostic) => {
                    self.diagnostics.push(diagnostic);
                    implicit_values.push(self.dummy(*use_span));
                    inputs.push(ExplicitCaptureInput::new(name.clone(), *use_span, None));
                    continue;
                }
            };
            let source = match resolution {
                Resolution::Local(local) => Some(local.binding),
                Resolution::Capture { binding, .. } => Some(binding.id),
                Resolution::Global(_) => None,
            };
            match self.place_for_resolution(resolution, *use_span) {
                Some(place) => {
                    let value = self.read_place(place, *use_span, ReadMode::Copy);
                    implicit_values.push(value);
                }
                None => implicit_values.push(self.dummy(*use_span)),
            }
            inputs.push(ExplicitCaptureInput::new(name.clone(), *use_span, source));
        }

        if let Err(diagnostic) = self.scope.enter_closure(&inputs) {
            self.diagnostics.push(diagnostic);
            self.unsupported("closure capture/parameter collisions", span);
            return self.dummy(span);
        }

        let mut capture_infos = Vec::with_capacity(inputs.len());
        for (index, input) in inputs.iter().enumerate() {
            let binding = match self.scope.resolve(&input.name, input.name_span) {
                Ok(Resolution::Local(local)) => local.binding,
                Ok(Resolution::Capture { binding, .. }) => binding.id,
                Ok(Resolution::Global(_)) | Err(_) => continue,
            };
            let field_ty = if index < explicit_len {
                field_values[index].ty.clone()
            } else {
                implicit_values[index - explicit_len].ty.clone()
            };
            capture_infos.push((binding, index, field_ty));
        }

        let param_bindings = match self.scope.declare_closure_params(&closure.params) {
            Ok(bindings) => bindings,
            Err(diagnostic) => {
                self.diagnostics.push(diagnostic);
                self.unsupported("closure capture/parameter collisions", span);
                let _ = self.scope.finish_closure();
                return self.dummy(span);
            }
        };

        let (expected_params, expected_result) = self.expected_closure_parts(&expected);
        if let Some(expected_vacancies) = self.expected_parameter_vacancies(&expected) {
            if expected_vacancies.len() == closure.params.len() {
                for (index, (expected_vacant, parameter)) in expected_vacancies
                    .iter()
                    .zip(closure.params.iter())
                    .enumerate()
                {
                    if *expected_vacant != parameter.vacant {
                        self.diagnostics.push(
                            Diagnostic::new(
                                DiagnosticCode::Type(TypeCode::Mismatch),
                                format!("vacancy contract mismatch for parameter {index}"),
                                parameter.name_span,
                            )
                            .with_note(
                                "a callable value cannot add or drop a `vacant` parameter contract",
                            ),
                        );
                        break;
                    }
                }
            }
        }
        let annotations: Vec<Option<TypeTerm>> = closure
            .params
            .iter()
            .map(|parameter| parameter.ty.as_ref().map(|ty| self.resolve_annotation(ty)))
            .collect();
        let generic_scope = self.generic_scope.clone();

        let body_id = self.closure_ids.fresh();
        let child = lower_closure_body(
            body_id,
            self.inference,
            &mut self.next_request_key,
            closure,
            annotations.clone(),
            expected_params,
            expected_result,
            capture_infos,
            param_bindings,
            self.definitions,
            self.body_of,
            self.body_signatures,
            self.types,
            self.constants,
            self.signatures,
            self.closure_ids,
            self.next_cleanup_set,
            self.saved_assignments,
            self.scope,
            generic_scope,
            span,
        );
        let _ = self.scope.finish_closure();

        let param_terms = child.parameters.clone();
        let result_term = child.result.clone();
        self.inference
            .closure_captures(body_id, child.captures.clone());
        let closure_ty = TypeTerm::Closure {
            body: body_id,
            arguments: param_terms.clone(),
            vacancies: closure.params.iter().map(|param| param.vacant).collect(),
        };
        self.inference.closure_result(body_id, result_term.clone());
        if !diverges {
            self.inference
                .closure_expected_at(closure_ty.clone(), expected, span);
        }
        if annotations.iter().any(Option::is_some) {
            self.inference.closure_annotation(
                closure_ty.clone(),
                param_terms,
                Some(result_term),
                span,
            );
        }

        let mut fields = Vec::with_capacity(field_values.len() + implicit_values.len());
        for value in field_values.iter().chain(implicit_values.iter()) {
            fields.push(value.operand);
        }
        let (local, destination) = self.new_temp(closure_ty.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { body: body_id },
                fields,
                destination,
            },
        );
        self.closures.push(child);
        if diverges {
            return self.stop_with_never(span);
        }
        Value {
            operand: Operand::Local(local),
            ty: closure_ty,
        }
    }

    fn callable_parameter_terms(&mut self, ty: &TypeTerm) -> Option<Vec<TypeTerm>> {
        let resolved = self.inference.resolve_term(ty);
        match resolved {
            TypeTerm::Function { parameters, .. } => Some(parameters),
            TypeTerm::Closure { arguments, .. } => Some(arguments),
            TypeTerm::Resolved(id) => match self.types.get(id).cloned() {
                Some(TypeKind::Function(signature)) => {
                    let signature = self.types.callable(signature)?;
                    Some(
                        signature
                            .parameters
                            .iter()
                            .map(|parameter| {
                                TypeTerm::from_type(parameter.passing_type, self.types)
                            })
                            .collect(),
                    )
                }
                Some(TypeKind::Closure { arguments, .. }) => Some(
                    arguments
                        .iter()
                        .map(|argument| TypeTerm::from_type(*argument, self.types))
                        .collect(),
                ),
                _ => None,
            },
            _ => None,
        }
    }

    fn reject_callable_type_arguments(&mut self, span: Span) {
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::ArityMismatch),
            "a callable value takes no explicit type arguments",
            span,
        ));
    }

    fn lower_callable_call(&mut self, call: &ast::CallExpr, expected: TypeTerm) -> Value {
        let span = call.span;
        let callee_expr = strip_parens(&call.callee);
        if let ast::ExprKind::Generic(generic) = &callee_expr.kind {
            self.reject_callable_type_arguments(generic.args_span);
            return self.dummy(span);
        }
        let Some(callee_place) = self.projection_base(callee_expr, "callable callee") else {
            for argument in &call.args {
                self.lower_unreachable_expr(&argument.expr);
            }
            return self.stop_with_never(span);
        };
        let callee_ty = callee_place.ty.clone();
        self.check_indexed_place(callee_place.place, callee_expr.span);
        if self.callable_requires_mutable_binding(&callee_place, span) {
            return self.stop_with_never(span);
        }
        // An immediately invoked closure (or a callable field of a
        // temporary) is itself an evaluated operand. Its captures may
        // already borrow locals when a later argument exits early.
        let temporary_callee = self
            .builder
            .place(callee_place.place)
            .map(|p| p.base)
            .filter(|&local| self.builder.local_role(local) == Some(LocalRole::Temporary));
        if let Some(local) = temporary_callee {
            self.hold_operand(Operand::Local(local));
        }
        let parameter_terms = self.callable_parameter_terms(&callee_ty);
        if parameter_terms.is_none() {
            let resolved = self.inference.resolve_term(&callee_ty);
            if let TypeTerm::Resolved(id) = resolved {
                if !matches!(
                    self.types.get(id),
                    Some(TypeKind::Function(_)) | Some(TypeKind::Closure { .. })
                ) {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "cannot call a value of a non-callable type",
                            span,
                        )
                        .with_note("the callee type has no callable parameter or result shape"),
                    );
                    return self.dummy(span);
                }
            }
        }

        let mut arguments = Vec::with_capacity(call.args.len() + 1);
        let mut argument_terms = Vec::with_capacity(call.args.len());
        let mut conventions = Vec::with_capacity(call.args.len());
        let mut saw_never_argument = false;
        for (index, argument) in call.args.iter().enumerate() {
            let parameter = parameter_terms.as_ref().and_then(|terms| terms.get(index));
            let expected_argument = parameter
                .cloned()
                .unwrap_or_else(|| self.fresh_var(argument.expr.span, "callable argument"));
            let convention = if argument.vacant {
                ArgumentConvention::Vacant
            } else {
                parameter
                    .map(|term| self.term_convention(term))
                    .unwrap_or(ArgumentConvention::Value)
            };
            let expected_argument = expected_argument.clone();
            let value = self.lower_expr(&argument.expr, expected_argument.clone());
            if self.is_never_term(&value.ty) {
                saw_never_argument = true;
            }
            let operand = match value.operand {
                Operand::Local(_) => value.operand,
                Operand::Constant(constant) => {
                    let (local, destination) = self.new_temp(value.ty.clone(), argument.span);
                    self.builder.emit_concrete(
                        argument.span,
                        OperationKind::Constant {
                            value: constant,
                            destination,
                        },
                    );
                    Operand::Local(local)
                }
            };
            argument_terms.push(if self.is_never_term(&value.ty) {
                expected_argument
            } else {
                value.ty
            });
            conventions.push(convention);
            self.hold_operand(operand);
            arguments.push(CallArgument {
                operand,
                convention,
            });
        }

        if saw_never_argument {
            return self.stop_with_never(span);
        }

        // Borrow the callable environment only after the arguments have been
        // evaluated. A nested call in an argument can borrow the same callable
        // first; its environment loan must finish before this call starts.
        let environment_ty = TypeTerm::Internal(InternalType::CallableEnvironment);
        let (environment_local, environment_place) = self.new_temp(environment_ty, span);
        self.builder.emit_concrete(
            span,
            OperationKind::Borrow {
                source: callee_place.place,
                mode: RefMode::Exclusive,
                destination: environment_place,
            },
        );
        arguments.insert(
            0,
            CallArgument::callable_environment(Operand::Local(environment_local)),
        );

        let result_ty = self.fresh_var(span, "callable result");
        self.inference.call(
            callee_ty.clone(),
            argument_terms,
            result_ty.clone(),
            conventions,
            span,
        );
        if !self.is_never_term(&result_ty) {
            self.inference.equalize(
                result_ty.clone(),
                expected,
                span,
                ExpectedSource::Contextual,
            );
        }

        let continuation = self.builder.alloc_block(span);
        let site = CallSiteId::from_u32(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        let (local, destination) = self.new_temp(result_ty.clone(), span);
        self.builder.terminate(
            span,
            TerminatorKind::Call {
                site,
                target: CallTarget::Callable(callee_place.place),
                arguments,
                destination,
                continuation,
                type_arguments: Vec::new(),
            },
        );
        if !self.is_never_term(&result_ty) {
            self.builder.start_block(continuation);
            // The environment borrow lasts for the call only. Ending it here
            // lets an enclosing call borrow the same callable immediately.
            self.builder.emit_concrete(
                span,
                OperationKind::Drop {
                    target: environment_place,
                    reason: CleanupReason::Temporary,
                },
            );
            if let Some(local) = temporary_callee {
                self.emit_drop(local, CleanupReason::Temporary, span);
            }
        }
        Value {
            operand: Operand::Local(local),
            ty: result_ty,
        }
    }

    /// Recognize the frame implementation selected by interface elaboration.
    fn is_generator_resume_call(&mut self, call: &ast::CallExpr) -> bool {
        let callee = strip_parens(&call.callee);
        let ast::ExprKind::Path(path) = &callee.kind else {
            return false;
        };
        let [segment] = path.segments.as_slice() else {
            return false;
        };
        segment.name == crate::frontend::interfaces::frames::FRAME_NEXT
    }

    /// Resolve a type term to a generator body and its instantiated arguments.
    /// Exclusive references to a frame are accepted as well as frame values.
    fn generator_frame_from_term(&mut self, term: &TypeTerm) -> Option<(BodyId, Vec<TypeTerm>)> {
        let resolved = self.inference.resolve_term(term);
        let term = if resolved.variables().is_empty() {
            resolved
        } else {
            // A call result such as `unbox(boxed(frame))` is still a type
            // variable during lowering even though its call argument already
            // determines the concrete frame. Materialize against a solved
            // snapshot so the receiver shape is not reported as ambiguous.
            self.solved_type_id(&resolved)
                .map(|id| TypeTerm::from_type(id, self.types))
                .unwrap_or(resolved)
        };
        match term {
            TypeTerm::GeneratorFrame { body, arguments } => Some((body, arguments)),
            TypeTerm::Reference {
                mode: RefMode::Exclusive,
                target,
            } => self.generator_frame_from_term(&target),
            TypeTerm::Resolved(id) => match self.types.get(id) {
                Some(TypeKind::GeneratorFrame { body, arguments }) => Some((
                    *body,
                    arguments
                        .iter()
                        .map(|argument| TypeTerm::from_type(*argument, self.types))
                        .collect(),
                )),
                Some(TypeKind::Reference {
                    mode: RefMode::Exclusive,
                    target,
                }) => {
                    let target = TypeTerm::from_type(*target, self.types);
                    self.generator_frame_from_term(&target)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Substitute a generator signature's declared yielded type with the
    /// frame's instantiated generic arguments.
    fn generator_yielded_term(&mut self, body: BodyId, arguments: &[TypeTerm]) -> Option<TypeTerm> {
        let signature_id = *self.body_signatures.get(&body)?;
        let signature = self.signatures.get(signature_id)?;
        let yielded = signature.yielded?;
        let generics = signature.generic_params.clone();
        let substitution: BTreeMap<GenericParamId, TypeTerm> = generics
            .iter()
            .copied()
            .zip(arguments.iter().cloned())
            .collect();
        Some(substitute_term(
            TypeTerm::from_type(yielded, self.types),
            &substitution,
        ))
    }

    fn generator_option_type(&mut self, yielded: TypeTerm, span: Span) -> Option<TypeTerm> {
        let Some(option) = self.definitions.prelude_type_ids().map(|ids| ids.option) else {
            self.internal("the prelude has no Option definition", span);
            return None;
        };
        Some(TypeTerm::Nominal {
            definition: option,
            arguments: vec![yielded],
        })
    }

    /// Lower the exclusive receiver of a frame's next operation.
    ///
    /// A `&mut` receiver always creates a real exclusive borrow, including a
    /// boxed frame reached as `&mut *box`, so the analysis observes the loan.
    fn lower_resume_receiver(&mut self, argument: &ast::Expr) -> Value {
        let inner = strip_parens(argument);
        if let ast::ExprKind::Unary(unary) = &inner.kind {
            if unary.op == ast::UnaryOp::RefMut {
                if let Some(place) = self.lower_place(&unary.expr) {
                    let ty = TypeTerm::Reference {
                        mode: RefMode::Exclusive,
                        target: Box::new(place.ty.clone()),
                    };
                    if !self.check_mutation_allowed(&place, unary.op_span, "borrow exclusively") {
                        return self.failed(ty, unary.op_span);
                    }
                    let scope = if self.scopes.len() >= 2 {
                        self.scopes[self.scopes.len() - 2].scope
                    } else {
                        self.current_scope()
                    };
                    let local = self.builder.alloc_local(LocalDecl::new(
                        ty.clone(),
                        SourceRef::new(unary.op_span),
                        scope,
                        LocalRole::Temporary,
                        BindingMutability::Mutable,
                    ));
                    let destination = self.direct_place(local);
                    self.builder.emit_concrete(
                        unary.op_span,
                        OperationKind::Borrow {
                            source: place.place,
                            mode: RefMode::Exclusive,
                            destination,
                        },
                    );
                    return Value {
                        operand: Operand::Local(local),
                        ty,
                    };
                }
                if self.builder.terminated {
                    return self.stop_with_never(argument.span);
                }
            }
        }
        let expectation = self.fresh_var(argument.span, "resume frame");
        self.lower_expr(argument, expectation)
    }

    /// Lower the prelude frame implementation to a MIR resume with result `Option<Y>`.
    fn lower_resume(&mut self, call: &ast::CallExpr, expected: TypeTerm) -> Value {
        let span = call.span;
        if call.args.len() != 1 {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                "`next` expects one exclusive frame reference",
                span,
            ));
            return self.dummy(span);
        }
        let argument = &call.args[0];
        if argument.vacant {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "`next` does not accept a vacant argument",
                    argument.span,
                )
                .with_note("pass an exclusive frame reference"),
            );
        }
        let value = self.lower_resume_receiver(&argument.expr);
        if self.is_never_term(&value.ty) {
            return self.stop_with_never(span);
        }
        let Some((body, frame_arguments, _)) = self.exclusive_generator_frame(&value.ty) else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "`next` requires an exclusive reference to the selected frame",
                argument.expr.span,
            ));
            return self.failed(expected, span);
        };
        let Some(yielded) = self.generator_yielded_term(body, &frame_arguments) else {
            self.internal(
                format!("generator body {body} has no declared yielded type"),
                span,
            );
            return self.failed(expected, span);
        };
        let Some(option_ty) = self.generator_option_type(yielded, span) else {
            return self.failed(expected, span);
        };
        self.inference.equalize(
            option_ty.clone(),
            expected,
            span,
            ExpectedSource::Other("generator resume".to_owned()),
        );

        let frame_place = self.value_place(&value, argument.expr.span);
        let receiver_arguments = vec![CallArgument::value(value.operand)];
        let continuation = self.builder.alloc_block(span);
        let site = CallSiteId::from_u32(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        let (local, destination) = self.new_temp(option_ty.clone(), span);
        self.builder.terminate(
            span,
            TerminatorKind::Call {
                site,
                target: CallTarget::GeneratorResume { frame: frame_place },
                arguments: receiver_arguments,
                destination,
                continuation,
                type_arguments: Vec::new(),
            },
        );
        self.builder.start_block(continuation);
        Value {
            operand: Operand::Local(local),
            ty: option_ty,
        }
    }

    /// `parse_i64` borrows owned sequences for the duration of the call.
    /// Evaluate the operand once, including any projected index.
    fn lower_byte_input(&mut self, expression: &ast::Expr, expected: TypeTerm) -> Value {
        let inner = strip_parens(expression);
        if borrowed_array_span(inner).is_some() {
            return self.lower_expr(inner, expected);
        }
        let span = expression.span;
        let place = match &inner.kind {
            ast::ExprKind::Field(_)
            | ast::ExprKind::Index(_)
            | ast::ExprKind::Unary(ast::UnaryExpr {
                op: ast::UnaryOp::Deref,
                ..
            }) => self.lower_place(inner),
            ast::ExprKind::Path(path)
                if path.segments.len() == 1
                    && matches!(
                        self.scope.resolve(&path.segments[0].name, span),
                        Ok(Resolution::Local(_) | Resolution::Capture { .. })
                    ) =>
            {
                self.lower_place(inner)
            }
            _ => None,
        };
        let mut evaluated = None;
        let place = match place {
            Some(place) => place,
            None if self.builder.terminated => return self.stop_with_never(span),
            None => {
                let context = match &inner.kind {
                    ast::ExprKind::Array(elements) => TypeTerm::InlineArray {
                        length: elements.len() as u64,
                        element: Box::new(TypeTerm::Resolved(self.types.u8())),
                    },
                    _ => self.fresh_var(span, "byte input"),
                };
                let value = self.lower_expr(expression, context);
                if self.is_never_term(&value.ty) {
                    return value;
                }
                let place = PlaceRef {
                    place: self.value_place(&value, span),
                    ty: value.ty.clone(),
                };
                evaluated = Some(value);
                place
            }
        };
        let operand_ty = self.structural_term(&place.ty);
        if let Some(element) = self.sequence_element(&operand_ty) {
            let sequence = PlaceRef {
                place: self.project_place_ref(
                    &place,
                    Projection::Subslice {
                        start: None,
                        end: None,
                    },
                ),
                ty: TypeTerm::Slice {
                    element: Box::new(element),
                },
            };
            self.borrow_place(sequence, RefMode::Shared, span)
        } else {
            let value = evaluated.unwrap_or_else(|| {
                let value = self.read_place(place.clone(), span, ReadMode::Copy);
                self.drop_temporary_place_base(&place, span);
                value
            });
            self.inference.equalize(
                value.ty.clone(),
                expected,
                span,
                ExpectedSource::CallArgument,
            );
            value
        }
    }

    /// A single annotated access must lower to the same operations as
    /// the original access. A block result temporary would add a holder
    /// and a cleanup edge that the diagnostic preview never checked.
    fn single_assumption<'b>(
        &self,
        block: &'b ast::Block,
    ) -> Option<(AssumptionKind, &'b ast::CallExpr)> {
        let [statement] = block.stmts.as_slice() else {
            return None;
        };
        let StmtKind::Expr {
            expr,
            semicolon: false,
        } = &statement.kind
        else {
            return None;
        };
        let ast::ExprKind::Call(call) = &strip_parens(expr).kind else {
            return None;
        };
        Some((self.scope.assumption_kind(call)?, call))
    }

    fn lower_assumption(
        &mut self,
        kind: AssumptionKind,
        call: &ast::CallExpr,
        expected: TypeTerm,
    ) -> Value {
        if !self.assumptions_allowed {
            self.diagnostics.push(kind.needs_unsafe(call.span));
            return self.poisoned(call.span);
        }
        let input = match kind.operands(call, |inner| self.scope.assumption_kind(inner)) {
            Ok(input) => input,
            Err(error) => {
                self.diagnostics.push(error);
                return self.poisoned(call.span);
            }
        };
        let mut claims = Vec::with_capacity(input.claims.len());
        for claim in input.claims {
            let mut anchors = Vec::with_capacity(claim.bindings.len());
            for binding in claim.bindings {
                let Some(&anchor) = self
                    .scope
                    .assumption_anchor(&binding.name)
                    .and_then(|id| self.bindings.get(&id))
                else {
                    self.diagnostics
                        .push(claim.kind.needs_binding(binding.name_span));
                    return self.poisoned(call.span);
                };
                anchors.push(anchor);
            }
            claims.push(Assumption {
                kind: claim.kind,
                anchors: anchors.into_boxed_slice(),
                span: claim.span,
            });
        }
        let claims = claims.into_boxed_slice();
        match input.access {
            AssumptionAccess::Borrow(unary) => self.lower_borrow(unary, expected, claims),
            AssumptionAccess::Move(unary) => self.lower_move(unary, claims),
            AssumptionAccess::Copy(expr) => self.lower_copy(expr, claims),
        }
    }

    fn lower_call(&mut self, call: &ast::CallExpr, expected: TypeTerm) -> Value {
        if let Some(kind) = self.scope.assumption_kind(call) {
            return self.lower_assumption(kind, call, expected);
        }
        let arrays: Vec<_> = call
            .args
            .iter()
            .filter_map(|arg| borrowed_array_span(&arg.expr))
            .collect();
        if arrays.is_empty() {
            return self.lower_call_body(call, expected);
        }
        self.push_scope();
        let frame = self.scopes.len() - 1;
        self.scopes[frame].array_argument_spans = arrays;
        let result = self.lower_call_body(call, expected);
        if !self.builder.terminated {
            self.emit_cleanup_frame(frame, CleanupReason::Temporary, call.span);
        }
        self.pop_scope_metadata();
        result
    }

    fn lower_call_body(&mut self, call: &ast::CallExpr, expected: TypeTerm) -> Value {
        if self.is_generator_resume_call(call) {
            return self.lower_resume(call, expected);
        }
        if let Some((definition_id, variant, arguments)) =
            self.enum_variant_from_expression(&call.callee)
        {
            return self.lower_variant_call(definition_id, variant, arguments, call, expected);
        }

        let callee_expr = strip_parens(&call.callee);
        let (path, explicit_types) = match &callee_expr.kind {
            ast::ExprKind::Path(path) => (path, &[][..]),
            ast::ExprKind::Generic(generic) => {
                let base = strip_parens(&generic.base);
                match &base.kind {
                    ast::ExprKind::Path(path) => (path, generic.args.as_slice()),
                    _ => return self.lower_callable_call(call, expected),
                }
            }
            _ => return self.lower_callable_call(call, expected),
        };

        let [segment] = path.segments.as_slice() else {
            if let Some(first) = path.segments.first() {
                if self.definitions.type_def_id(&first.name).is_none() {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        format!("unknown type `{}`", first.name),
                        first.name_span,
                    ));
                    return self.dummy(call.span);
                }
            }
            self.unknown_value_path(path);
            return self.poisoned(call.span);
        };

        let def_id = match self.scope.resolve(&segment.name, segment.name_span) {
            Ok(Resolution::Global(def_id)) => def_id,
            Ok(Resolution::Local(_)) | Ok(Resolution::Capture { .. }) => {
                return self.lower_callable_call(call, expected);
            }
            Err(diagnostic) => {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        format!("unknown function `{}`", segment.name),
                        segment.name_span,
                    )
                    .with_note(diagnostic.message),
                );
                return self.dummy(call.span);
            }
        };

        let Some(value) = self
            .definitions
            .values()
            .find(|candidate| candidate.def_id == def_id)
            .cloned()
        else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unknown function `{}`", segment.name),
                segment.name_span,
            ));
            return self.dummy(call.span);
        };

        let generator_body = if value.intrinsic.is_none() && value.kind == ValueKind::Generator {
            match self.body_of.get(&value.def_id) {
                Some(body_id) => Some(*body_id),
                None => {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Internal(InternalCode::InvariantViolation),
                        format!(
                            "generator `{}` has no lowered body for its constructor",
                            segment.name
                        ),
                        call.span,
                    ));
                    return self.dummy(call.span);
                }
            }
        } else {
            None
        };

        let intrinsic_kind = value
            .intrinsic
            .and_then(|id| self.definitions.intrinsic(id))
            .map(|def| def.intrinsic_kind);
        let target = match value.intrinsic {
            Some(intrinsic) => match intrinsic_kind {
                Some(IntrinsicKind::Spawn) => CallTarget::Spawn,
                Some(IntrinsicKind::SpawnIn) => CallTarget::SpawnIn,
                Some(IntrinsicKind::Join) => CallTarget::Join,
                _ => CallTarget::Intrinsic(intrinsic),
            },
            None => match generator_body {
                Some(body_id) => CallTarget::GeneratorConstructor(body_id),
                None => match self.body_of.get(&value.def_id) {
                    Some(body_id) => CallTarget::Direct(*body_id),
                    None => {
                        self.diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Internal(InternalCode::InvariantViolation),
                            format!(
                                "function `{}` has no lowered body for a direct call",
                                segment.name
                            ),
                            call.span,
                        ));
                        return self.dummy(call.span);
                    }
                },
            },
        };

        let generic_ids: Vec<GenericParamId> =
            value.generics.iter().map(|generic| generic.id).collect();

        if !explicit_types.is_empty() && explicit_types.len() != generic_ids.len() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "call to `{}` expects {} type argument(s), found {}",
                    segment.name,
                    generic_ids.len(),
                    explicit_types.len()
                ),
                call.span,
            ));
        }

        let explicit_terms: Vec<_> = explicit_types
            .iter()
            .map(|ty| self.resolve_annotation(ty))
            .collect();

        let mut substitution = BTreeMap::new();
        let mut type_argument_terms = Vec::with_capacity(generic_ids.len());
        for (index, parameter) in generic_ids.iter().enumerate() {
            let term = match explicit_terms.get(index) {
                Some(term) => term.clone(),
                None => self.fresh_var(call.span, "call type argument"),
            };
            substitution.insert(*parameter, term.clone());
            type_argument_terms.push(term);
        }

        let parameter_terms: Vec<TypeTerm> = value
            .params
            .iter()
            .map(|parameter| {
                substitute_term(TypeTerm::from_type(parameter.ty, self.types), &substitution)
            })
            .collect();
        if let Some(arg) = type_argument_terms.first() {
            match intrinsic_kind.and_then(IntrinsicKind::atomic_integers_only) {
                Some(false) => self.inference.atomic_scalar(arg.clone(), call.span),
                Some(true) => self.inference.integer_only(arg.clone(), call.span),
                None => {}
            }
        }
        let declared_result_term =
            substitute_term(TypeTerm::from_type(value.result, self.types), &substitution);
        let conventions: Vec<ArgumentConvention> = value
            .params
            .iter()
            .map(|parameter| self.parameter_convention(parameter.ty))
            .collect();

        let arity_ok = call.args.len() == value.params.len();
        let mut arguments = Vec::with_capacity(call.args.len());
        let mut argument_terms = Vec::with_capacity(call.args.len());
        let mut saw_never_argument = false;
        for (index, argument) in call.args.iter().enumerate() {
            let expected_parameter = parameter_terms
                .get(index)
                .cloned()
                .unwrap_or_else(|| self.fresh_var(argument.expr.span, "call argument"));
            let mut convention = conventions
                .get(index)
                .copied()
                .unwrap_or(ArgumentConvention::Value);
            if argument.vacant {
                convention = ArgumentConvention::Vacant;
                let permits_vacancy = value
                    .params
                    .get(index)
                    .is_some_and(|parameter| parameter.vacant);
                if !permits_vacancy {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            format!("vacant argument {index} requires a vacant parameter"),
                            argument.span,
                        )
                        .with_note(
                            "a `vacant` argument is contract metadata for an explicit `vacant &mut` parameter",
                        ),
                    );
                }
            }

            let value = if index == 0 && matches!(intrinsic_kind, Some(IntrinsicKind::ParseI64)) {
                self.lower_byte_input(&argument.expr, expected_parameter.clone())
            } else {
                self.reborrow_parameter_reference(&argument.expr, convention)
                    .unwrap_or_else(|| self.lower_expr(&argument.expr, expected_parameter.clone()))
            };
            if self.is_never_term(&value.ty) {
                saw_never_argument = true;
            }
            let operand = match value.operand {
                Operand::Local(_) => value.operand,
                Operand::Constant(constant) => {
                    let (local, destination) = self.new_temp(value.ty.clone(), argument.span);
                    self.builder.emit_concrete(
                        argument.span,
                        OperationKind::Constant {
                            value: constant,
                            destination,
                        },
                    );
                    Operand::Local(local)
                }
            };
            argument_terms.push(if self.is_never_term(&value.ty) {
                expected_parameter
            } else {
                value.ty
            });
            self.hold_operand(operand);
            arguments.push(CallArgument {
                operand,
                convention,
            });
        }

        if saw_never_argument {
            return self.stop_with_never(call.span);
        }

        if !arity_ok {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::ArityMismatch),
                format!(
                    "call to `{}` expects {} argument(s), found {}",
                    segment.name,
                    value.params.len(),
                    call.args.len()
                ),
                call.span,
            ));
            return self.dummy(call.span);
        }

        let result_term = if let Some(body_id) = generator_body {
            // A generator constructor builds a frame. Its arguments keep the
            // ordinary written order and are checked against the declared
            // generator parameters.
            for (argument, parameter) in argument_terms.iter().zip(parameter_terms.iter()) {
                self.inference.equalize(
                    argument.clone(),
                    parameter.clone(),
                    call.span,
                    ExpectedSource::CallArgument,
                );
            }
            let frame = TypeTerm::GeneratorFrame {
                body: body_id,
                arguments: type_argument_terms.clone(),
            };
            self.inference.generator_constructor_at(
                body_id,
                type_argument_terms.clone(),
                declared_result_term,
                frame.clone(),
                call.span,
            );
            self.inference.equalize(
                frame.clone(),
                expected,
                call.span,
                ExpectedSource::Contextual,
            );
            frame
        } else {
            let vacancies = vec![false; parameter_terms.len()];
            let callee_term = TypeTerm::Function {
                parameters: parameter_terms,
                vacancies,
                result: Box::new(declared_result_term.clone()),
            };
            self.inference.call(
                callee_term,
                argument_terms,
                declared_result_term.clone(),
                conventions,
                call.span,
            );
            if !self.is_never_term(&declared_result_term) {
                self.inference.equalize(
                    declared_result_term.clone(),
                    expected,
                    call.span,
                    ExpectedSource::Contextual,
                );
            }
            declared_result_term
        };

        if intrinsic_kind == Some(IntrinsicKind::MemReplace) {
            // Both arguments are already evaluated. Use one place for both
            // accesses so no user operation can observe the vacant target.
            let reference = arguments[0]
                .operand
                .as_local()
                .expect("materialized reference");
            let incoming = arguments[1].operand.as_local().expect("materialized value");
            let base = self.direct_place(reference);
            let slot = self.project_place(base, Projection::Dereference);
            let value = self.direct_place(incoming);
            let (local, result) = self.new_temp(result_term.clone(), call.span);
            for (source, destination) in [(slot, result), (value, slot)] {
                self.builder.emit_concrete(
                    call.span,
                    OperationKind::Move {
                        source,
                        destination,
                    },
                );
            }
            self.emit_drop(reference, CleanupReason::Temporary, call.span);
            return Value {
                operand: Operand::Local(local),
                ty: result_term,
            };
        }

        let point = self.builder.current_terminator_point();
        let continuation = self.builder.alloc_block(call.span);
        let site = CallSiteId::from_u32(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        let type_arguments = if type_argument_terms.is_empty() {
            Vec::new()
        } else {
            vec![TypeId::from_u32(0); type_argument_terms.len()]
        };
        let (local, destination) = self.new_temp(result_term.clone(), call.span);
        self.builder.terminate(
            call.span,
            TerminatorKind::Call {
                site,
                target,
                arguments,
                destination,
                continuation,
                type_arguments,
            },
        );
        if !type_argument_terms.is_empty() {
            self.call_type_args.insert(point, type_argument_terms);
        }
        // A call whose declared result is `never` does not continue. Leaving
        // the builder terminated keeps the following block unreachable and
        // stops enclosing blocks from treating the call as a `void` value.
        if !self.is_never_term(&result_term) {
            self.builder.start_block(continuation);
        }
        Value {
            operand: Operand::Local(local),
            ty: result_term,
        }
    }

    /// The declared field type under the constructed record's generic
    /// arguments, used as the expectation for the field initializer. This
    /// pushes a callable field type (including `fn` shapes) into closures and
    /// other expected-type-directed expressions before inference solves.
    fn record_field_expectation(
        &mut self,
        definition: crate::ids::TypeDefId,
        base_ty: &TypeTerm,
        field_ty: crate::ids::TypeId,
        span: Span,
    ) -> TypeTerm {
        let arity = self.definitions.generic_arity(definition).unwrap_or(0);
        let arguments = self.nominal_arguments_from(base_ty, definition, arity);
        let Some(arguments) = arguments else {
            return TypeTerm::from_type(field_ty, self.types);
        };
        let mut substitution = BTreeMap::new();
        if let Some(definition) = self.definitions.type_def(definition) {
            for (generic, argument) in definition.generics.iter().zip(arguments.iter()) {
                substitution.insert(generic.id, argument.clone());
            }
        }
        if substitution.is_empty() {
            return TypeTerm::from_type(field_ty, self.types);
        }
        let _ = span;
        substitute_term(TypeTerm::from_type(field_ty, self.types), &substitution)
    }

    fn variant_payload_expectation(
        &mut self,
        definition: crate::ids::TypeDefId,
        base_ty: &TypeTerm,
        payload: Option<crate::ids::TypeId>,
        span: Span,
    ) -> TypeTerm {
        let Some(payload) = payload else {
            return self.fresh_var(span, "variant payload");
        };
        let arity = self.definitions.generic_arity(definition).unwrap_or(0);
        let Some(arguments) = self.nominal_arguments_from(base_ty, definition, arity) else {
            return TypeTerm::from_type(payload, self.types);
        };
        let mut substitution = BTreeMap::new();
        if let Some(definition) = self.definitions.type_def(definition) {
            for (generic, argument) in definition.generics.iter().zip(arguments.iter()) {
                substitution.insert(generic.id, argument.clone());
            }
        }
        if substitution.is_empty() {
            TypeTerm::from_type(payload, self.types)
        } else {
            substitute_term(TypeTerm::from_type(payload, self.types), &substitution)
        }
    }

    fn lower_record(&mut self, record: &ast::RecordExpr, expected: TypeTerm) -> Value {
        let Some((definition_id, explicit)) = self.resolve_nominal_path(&record.path) else {
            self.unsupported("record construction of an unresolved type", record.span);
            for field in &record.fields {
                let expectation = self.fresh_var(field.value.span, "record field");
                let _ = self.lower_expr(&field.value, expectation);
            }
            return self.dummy(record.span);
        };
        let Some(definition) = self.definitions.type_def(definition_id).cloned() else {
            self.internal("record definition is not present", record.span);
            return self.dummy(record.span);
        };
        let Some(declared) = definition.fields() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!(
                    "`{}` is not a record type",
                    self.definitions
                        .type_name(definition_id)
                        .unwrap_or("record")
                ),
                record.span,
            ));
            return self.dummy(record.span);
        };
        let declared = declared.to_vec();
        let type_name = self
            .definitions
            .type_name(definition_id)
            .unwrap_or("record")
            .to_owned();
        let base_ty = self.nominal_for_definition(definition_id, explicit, &expected, record.span);
        self.inference.equalize(
            base_ty.clone(),
            expected,
            record.span,
            ExpectedSource::Contextual,
        );

        let mut operands: Vec<Option<Operand>> = vec![None; declared.len()];
        let mut seen: BTreeMap<crate::ids::FieldId, Span> = BTreeMap::new();
        let mut valid = true;
        let mut saw_never = false;
        for field in &record.fields {
            let symbol = self.definitions.symbol_id(&field.name);
            let position = symbol.and_then(|symbol| {
                declared
                    .iter()
                    .position(|candidate| candidate.name == symbol)
            });
            match position {
                Some(position) => {
                    let declared_field = &declared[position];
                    let field_expectation = self.record_field_expectation(
                        definition_id,
                        &base_ty,
                        declared_field.ty,
                        field.value.span,
                    );
                    let value = self.lower_expr_value(&field.value, field_expectation.clone());
                    if self.is_never_term(&value.ty) {
                        saw_never = true;
                    } else {
                        self.inference.equalize(
                            value.ty.clone(),
                            field_expectation.clone(),
                            field.span,
                            ExpectedSource::Contextual,
                        );
                    }
                    if let Some(previous) = seen.insert(declared_field.id, field.name_span) {
                        self.diagnostics.push(
                            Diagnostic::new(
                                DiagnosticCode::Type(TypeCode::Mismatch),
                                format!(
                                    "duplicate field `{}` in `{type_name}` construction",
                                    field.name
                                ),
                                field.name_span,
                            )
                            .with_related(previous, "first use of this field is here"),
                        );
                        valid = false;
                    } else {
                        self.inference.field_projection(
                            base_ty.clone(),
                            declared_field.id,
                            field_expectation,
                            field.span,
                        );
                        self.hold_operand(value.operand);
                        operands[position] = Some(value.operand);
                    }
                }
                None => {
                    let field_expectation = self.fresh_var(field.value.span, "record field");
                    let _ = self.lower_expr(&field.value, field_expectation);
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        format!(
                            "unknown field `{}` in `{type_name}` construction",
                            field.name
                        ),
                        field.name_span,
                    ));
                    valid = false;
                }
            }
        }
        if saw_never {
            return self.stop_with_never(record.span);
        }
        for declared_field in &declared {
            if !seen.contains_key(&declared_field.id) {
                let name = self
                    .definitions
                    .symbol_name(declared_field.name)
                    .unwrap_or("<field>")
                    .to_owned();
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    format!("missing field `{name}` in `{type_name}` construction"),
                    record.span,
                ));
                valid = false;
            }
        }
        if !valid {
            return self.dummy(record.span);
        }
        let mut fields = Vec::with_capacity(operands.len());
        for operand in operands {
            let Some(operand) = operand else {
                self.internal("record construction lost a field operand", record.span);
                return self.dummy(record.span);
            };
            fields.push(operand);
        }
        let (local, destination) = self.new_temp(base_ty.clone(), record.span);
        self.builder.emit_concrete(
            record.span,
            OperationKind::Construct {
                kind: AggregateKind::Record(definition_id),
                fields,
                destination,
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: base_ty,
        }
    }

    fn dereference_target(&mut self, ty: &TypeTerm, span: Span) -> TypeTerm {
        self.dereference_term(ty, span)
    }

    /// True when a dereference projection is structurally valid at this
    /// source point. References and `Box<T>` expose a pointee; integers, bools,
    /// tuples, and owned aggregates do not.
    fn is_dereferenceable(&mut self, ty: &TypeTerm) -> bool {
        let resolved = self.inference.resolve_term(ty);
        let resolved = if resolved.variables().is_empty() {
            resolved
        } else {
            self.solved_type_id(&resolved)
                .map(|id| TypeTerm::from_type(id, self.types))
                .unwrap_or(resolved)
        };
        match &resolved {
            TypeTerm::Reference { .. } => true,
            TypeTerm::Nominal { definition, .. } => self.is_box_definition(*definition),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Reference { .. }) => true,
                Some(TypeKind::Nominal { definition, .. }) => self.is_box_definition(*definition),
                _ => false,
            },
            _ => false,
        }
    }

    /// Resolve one dereference step. References and `Box<T>` both expose their
    /// pointee; the caller may apply this repeatedly for nested projections.
    fn dereference_term(&mut self, ty: &TypeTerm, span: Span) -> TypeTerm {
        let resolved = self.inference.resolve_term(ty);
        let resolved = if resolved.variables().is_empty() {
            resolved
        } else {
            // A `Box<GeneratorFrame<_>>` may still carry a type variable inside
            // its argument even though the surrounding call has constrained it.
            // Materialize against a solved snapshot so the pointee is the
            // concrete generator frame rather than an unresolved variable.
            self.solved_type_id(&resolved)
                .map(|id| TypeTerm::from_type(id, self.types))
                .unwrap_or(resolved)
        };
        match &resolved {
            TypeTerm::Reference { target, .. } => (**target).clone(),
            TypeTerm::Nominal {
                definition,
                arguments,
            } if self.is_box_definition(*definition) => arguments
                .first()
                .cloned()
                .unwrap_or_else(|| self.fresh_var(span, "dereference result")),
            TypeTerm::Resolved(id) => match self.types.get(*id) {
                Some(TypeKind::Reference { target, .. }) => {
                    TypeTerm::from_type(*target, self.types)
                }
                Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }) if self.is_box_definition(*definition) => match arguments.first().copied() {
                    Some(argument) => TypeTerm::from_type(argument, self.types),
                    None => self.fresh_var(span, "dereference result"),
                },
                _ => self.fresh_var(span, "dereference result"),
            },
            _ => self.fresh_var(span, "dereference result"),
        }
    }

    fn is_box_definition(&self, definition: crate::ids::TypeDefId) -> bool {
        self.definitions
            .type_def(definition)
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Box)
    }

    fn pattern_source(
        &mut self,
        pattern: &ast::Pattern,
        source: &PlaceRef,
    ) -> (PatternMode, PlaceRef) {
        if matches!(
            pattern.kind,
            PatternKind::Wildcard | PatternKind::Binding { .. }
        ) {
            return (PatternMode::ByValue, source.clone());
        }
        self.match_source(source)
    }

    fn match_source(&mut self, source: &PlaceRef) -> (PatternMode, PlaceRef) {
        let mut ty = self.inference.resolve_term(&source.ty);
        if matches!(ty, TypeTerm::Var(_)) {
            ty = self.inference.solved_snapshot(self.types).resolve_term(&ty);
        }
        if let TypeTerm::Resolved(id) = ty {
            ty = TypeTerm::from_type(id, self.types);
        }
        if let TypeTerm::Reference { mode, target } = ty {
            return (
                PatternMode::ByRef(mode),
                PlaceRef {
                    place: self.project_place_ref(source, Projection::Dereference),
                    ty: *target,
                },
            );
        }
        (PatternMode::ByValue, source.clone())
    }

    fn lower_match_operand(&mut self, operand: &ast::Expr) -> (PatternMode, PlaceRef) {
        let operand_expectation = self.fresh_var(operand.span, "match operand");
        let value = self.lower_expr(operand, operand_expectation);
        let place = self.value_place(&value, operand.span);
        if self.is_never_term(&value.ty) {
            return (
                PatternMode::ByValue,
                PlaceRef {
                    place,
                    ty: value.ty,
                },
            );
        }
        // The match owns its operand until an arm exits, including exits via
        // return, break, and continue. A binding can return a child reference.
        let local = self.builder.place(place).expect("match operand place").base;
        self.initialized.insert(local);
        self.scopes
            .last_mut()
            .expect("match scope")
            .locals
            .push(local);
        self.match_source(&PlaceRef {
            place,
            ty: value.ty,
        })
    }

    fn lower_match(&mut self, match_expr: &ast::MatchExpr, expected: TypeTerm) -> Value {
        let result_local = self.new_temp(expected.clone(), match_expr.span).0;
        self.push_scope();
        let (mode, mut source) = self.lower_match_operand(&match_expr.operand);
        let diverges = self.is_never_term(&source.ty);
        let expected = if diverges {
            self.builder.close_unreachable(match_expr.operand.span);
            // A bottom value has no tag or payload to inspect. Give the
            // detached pattern tests the shape inferred from the arms.
            let ty = self.fresh_var(match_expr.operand.span, "unreachable match operand");
            self.inference
                .bottom_default(ty.clone(), match_expr.operand.span, Vec::new());
            source = PlaceRef {
                place: self.new_temp(ty.clone(), match_expr.operand.span).1,
                ty,
            };
            let ty = self.fresh_var(match_expr.span, "unreachable match result");
            self.inference
                .bottom_default(ty.clone(), match_expr.span, Vec::new());
            self.builder.locals[result_local].ty = ty.clone();
            ty
        } else {
            expected
        };
        if !self.validate_match_patterns(&match_expr.arms, match_expr.span, &source.ty) {
            self.pop_scope_metadata();
            return self.failed(expected, match_expr.span);
        }

        let result_place = self.direct_place(result_local);
        let join_block = self.builder.alloc_block(match_expr.span);
        let no_match_block = self.builder.alloc_block(match_expr.span);
        let mut arm_blocks = Vec::with_capacity(match_expr.arms.len());
        for arm in &match_expr.arms {
            arm_blocks.push(self.builder.alloc_block(arm.span));
        }
        let first_target = arm_blocks.first().copied().unwrap_or(no_match_block);
        let mut has_continuing_arm = false;
        let dispatch = super::patterns::match_dispatch(
            &match_expr.arms,
            &arm_blocks,
            no_match_block,
            self.definitions,
        );
        let failures = match dispatch {
            _ if diverges => None,
            Some(dispatch) => {
                self.builder.terminate(
                    match_expr.operand.span,
                    TerminatorKind::SwitchTag {
                        value: source.place,
                        targets: dispatch.targets,
                    },
                );
                Some(dispatch.failures)
            }
            None => {
                self.builder
                    .terminate(match_expr.operand.span, TerminatorKind::Goto(first_target));
                None
            }
        };

        for (index, arm) in match_expr.arms.iter().enumerate() {
            self.builder.start_block(arm_blocks[index]);
            let next_arm = failures
                .as_ref()
                .map(|edges| edges[index])
                .or_else(|| arm_blocks.get(index + 1).copied())
                .unwrap_or(no_match_block);
            self.push_scope();
            let declared = match self
                .scope
                .declare_pattern_bindings(&arm.pattern, ResolveMutability::Immutable)
            {
                Ok(bindings) => bindings,
                Err(diagnostic) => {
                    self.diagnostics.push(diagnostic);
                    self.builder
                        .terminate(arm.span, TerminatorKind::Goto(next_arm));
                    self.pop_scope_metadata();
                    continue;
                }
            };
            let names = crate::frontend::resolve::pattern_binding_names(&arm.pattern);
            let mut bindings = BTreeMap::new();
            for (name, binding) in names.iter().zip(declared.iter()) {
                bindings.insert(name.name.clone(), binding.id);
            }

            let before_pattern = self.diagnostics.len();
            self.lower_arm_pattern(
                &arm.pattern,
                &source,
                mode,
                &bindings,
                Some(next_arm),
                failures.is_some(),
            );
            if self.diagnostics.len() != before_pattern {
                self.builder
                    .terminate(arm.span, TerminatorKind::Goto(next_arm));
                self.pop_scope_metadata();
                continue;
            }

            let value = self.lower_expr(&arm.body, expected.clone());
            if self.is_concrete_never_expectation(&expected) && !self.is_never_term(&value.ty) {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "a match expected to produce `never` must diverge",
                        arm.body.span,
                    )
                    .with_note(
                        "every arm must complete with `abort()`, `return`, or another diverging expression",
                    ),
                );
            }
            if !self.is_never_term(&value.ty) {
                self.inference.equalize(
                    value.ty.clone(),
                    expected.clone(),
                    arm.body.span,
                    ExpectedSource::Branch,
                );
            }
            if !self.builder.terminated {
                let body_place = self.value_place(&value, arm.body.span);
                self.builder.emit_concrete(
                    arm.body.span,
                    OperationKind::Move {
                        source: body_place,
                        destination: result_place,
                    },
                );
            }
            if !self.builder.terminated {
                self.emit_cleanup_scope(CleanupReason::ScopeExit, arm.span);
                self.builder
                    .terminate(arm.span, TerminatorKind::Goto(join_block));
                has_continuing_arm = true;
            }
            self.pop_scope_metadata();
        }

        self.builder.start_block(no_match_block);
        // The abstract tag switch keeps every written target edge, so the
        // unmatched block is a source abort rather than a structural
        // unreachable assertion even when exhaustiveness was proved.
        self.builder
            .terminate(match_expr.span, TerminatorKind::Abort);
        self.builder.start_block(join_block);
        if diverges || !has_continuing_arm {
            self.pop_scope_metadata();
            let value = self.stop_with_never(match_expr.span);
            // A diverging operand disconnects the entire match. Its arms
            // can still produce values in the detached control flow.
            if !has_continuing_arm {
                self.inference.equalize(
                    value.ty.clone(),
                    expected,
                    match_expr.span,
                    ExpectedSource::Branch,
                );
            }
            return value;
        }
        self.emit_cleanup_frame(
            self.scopes.len() - 1,
            CleanupReason::Temporary,
            match_expr.span,
        );
        self.pop_scope_metadata();
        Value {
            operand: Operand::Local(result_local),
            ty: expected,
        }
    }

    pub(crate) fn lower_int_literal(
        &mut self,
        literal: &crate::frontend::token::IntLiteral,
        negative: bool,
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        let Some(magnitude) = literal.value else {
            self.unsupported("malformed integer literals", span);
            return self.poisoned(span);
        };
        let numeric = self.expected_numeric(&expected);
        if let TypeTerm::Var(variable) = &expected {
            self.inference
                .default_if_unconstrained(*variable, self.types.i64(), span);
        }
        let radix = match literal.base {
            IntBase::Decimal => 10,
            IntBase::Hex => 16,
            IntBase::Binary => 2,
        };
        self.inference.literal(
            LiteralInfo::integer(magnitude, negative, radix, span),
            expected.clone(),
            span,
        );
        let int_kind = match numeric {
            Some(MirNumericType::Integer(kind)) => kind,
            _ => IntType::I64,
        };
        let type_id = self.types.integer(int_kind);
        let bits = integer_bits(int_kind, negative, magnitude);
        let (local, destination) = self.new_temp(expected.clone(), span);
        if self.defer_integer_constants
            || matches!(self.inference.resolve_term(&expected), TypeTerm::Var(_))
        {
            self.builder.emit_unresolved(
                span,
                UnresolvedOp::IntegerLiteral {
                    negative,
                    magnitude,
                    destination,
                    result_ty: expected.clone(),
                },
            );
        } else if let Ok(value) = self.constants.int(type_id, bits) {
            self.builder
                .emit_concrete(span, OperationKind::Constant { value, destination });
        } else {
            self.internal(
                "constant pool exhausted while lowering an integer literal",
                span,
            );
        }
        Value {
            operand: Operand::Local(local),
            ty: expected,
        }
    }

    pub(crate) fn lower_float_literal(
        &mut self,
        literal: &crate::frontend::token::FloatLiteral,
        negative: bool,
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        let Some(value) = literal.signed_value(negative) else {
            self.unsupported("malformed floating literals", span);
            return self.poisoned(span);
        };
        if let TypeTerm::Var(variable) = &expected {
            self.inference
                .default_if_unconstrained(*variable, self.types.f64(), span);
        }
        self.inference
            .literal(LiteralInfo::float(value, span), expected.clone(), span);
        let (local, destination) = self.new_temp(expected.clone(), span);
        if let Some(MirNumericType::Float(kind)) = self.expected_numeric(&expected) {
            if let Ok(value) = self.constants.float_literal(kind, value) {
                self.builder
                    .emit_concrete(span, OperationKind::Constant { value, destination });
            } else {
                self.internal(
                    "constant pool exhausted while lowering a floating literal",
                    span,
                );
            }
        } else {
            self.builder.emit_unresolved(
                span,
                UnresolvedOp::FloatLiteral {
                    literal: value,
                    destination,
                    result_ty: expected.clone(),
                },
            );
        }
        Value {
            operand: Operand::Local(local),
            ty: expected,
        }
    }

    pub(crate) fn lower_string_literal(
        &mut self,
        literal: &crate::frontend::token::StringLiteral,
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        let u8_ty = self.types.u8();
        let string_ty = TypeTerm::Reference {
            mode: RefMode::Shared,
            target: Box::new(TypeTerm::Slice {
                element: Box::new(TypeTerm::Resolved(u8_ty)),
            }),
        };
        self.inference
            .equalize(string_ty.clone(), expected, span, ExpectedSource::Literal);
        let (local, destination) = self.new_temp(string_ty.clone(), span);
        if let Ok(value) = self.constants.byte_string(&literal.value) {
            self.builder
                .emit_concrete(span, OperationKind::Constant { value, destination });
        } else {
            self.internal(
                "constant pool exhausted while lowering a string literal",
                span,
            );
        }
        Value {
            operand: Operand::Local(local),
            ty: string_ty,
        }
    }

    pub(crate) fn lower_bool_literal(
        &mut self,
        value: bool,
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        self.inference.equalize(
            bool_ty.clone(),
            expected.clone(),
            span,
            ExpectedSource::Literal,
        );
        let (local, destination) = self.new_temp(bool_ty.clone(), span);
        if let Ok(value) = self.constants.bool(value) {
            self.builder
                .emit_concrete(span, OperationKind::Constant { value, destination });
        } else {
            self.internal(
                "constant pool exhausted while lowering a Boolean literal",
                span,
            );
        }
        Value {
            operand: Operand::Local(local),
            ty: bool_ty,
        }
    }

    fn lower_unit(&mut self, span: Span, expected: TypeTerm) -> Value {
        let void_ty = TypeTerm::Resolved(self.types.void());
        self.inference.equalize(
            void_ty.clone(),
            expected.clone(),
            span,
            ExpectedSource::Literal,
        );
        let (local, destination) = self.new_temp(void_ty.clone(), span);
        if let Ok(value) = self.constants.unit() {
            self.builder
                .emit_concrete(span, OperationKind::Constant { value, destination });
        } else {
            self.internal(
                "constant pool exhausted while lowering the unit value",
                span,
            );
        }
        Value {
            operand: Operand::Local(local),
            ty: void_ty,
        }
    }

    fn loop_result(&mut self, span: Span, expected: TypeTerm) -> Value {
        if self.builder.terminated {
            self.stop_with_never(span)
        } else {
            self.lower_unit(span, expected)
        }
    }

    fn lower_borrowed_array(
        &mut self,
        elements: &[ast::Expr],
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        let element = match self.structural_term(&expected) {
            TypeTerm::Reference { target, .. } => self.sequence_element(&target),
            _ => None,
        }
        .unwrap_or_else(|| self.fresh_var(span, "borrowed array element"));
        let array = TypeTerm::InlineArray {
            length: elements.len() as u64,
            element: Box::new(element.clone()),
        };
        let storage = self.lower_array(elements, span, array);
        if self.is_never_term(&storage.ty) {
            return storage;
        }
        let owner = PlaceRef {
            place: self.value_place(&storage, span),
            ty: storage.ty,
        };
        let slice = PlaceRef {
            place: self.project_place_ref(
                &owner,
                Projection::Subslice {
                    start: None,
                    end: None,
                },
            ),
            ty: TypeTerm::Slice {
                element: Box::new(element),
            },
        };
        let value = self.borrow_place(slice, RefMode::Shared, span);
        self.inference
            .equalize(value.ty.clone(), expected, span, ExpectedSource::Contextual);
        value
    }

    fn lower_array(&mut self, elements: &[ast::Expr], span: Span, expected: TypeTerm) -> Value {
        let element_ty = self
            .callable_array_element_expectation(elements, &expected, span)
            .unwrap_or_else(|| self.array_element_expectation(&expected, span));
        let mut fields = Vec::with_capacity(elements.len());
        let mut saw_never = false;
        for element in elements {
            let value = self.lower_expr_value(element, element_ty.clone());
            if self.is_never_term(&value.ty) {
                saw_never = true;
            } else {
                self.inference.equalize(
                    value.ty.clone(),
                    element_ty.clone(),
                    element.span,
                    ExpectedSource::Contextual,
                );
            }
            let operand = self.coerce_callable_operand(value, &element_ty, element.span);
            self.hold_operand(operand);
            fields.push(operand);
        }
        if saw_never {
            return self.stop_with_never(span);
        }
        let result_ty = self
            .inference
            .array_literal(element_ty.clone(), elements.len(), span);
        self.inference.equalize(
            result_ty.clone(),
            expected,
            span,
            ExpectedSource::Contextual,
        );
        let (local, destination) = self.new_temp(result_ty.clone(), span);
        self.builder.emit_unresolved(
            span,
            UnresolvedOp::ArrayLiteral {
                element_ty,
                length: elements.len(),
                fields,
                destination,
                result_ty: result_ty.clone(),
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: result_ty,
        }
    }

    /// Infer a common function shape for an array of closures when no array
    /// element type is supplied by context.
    ///
    /// Distinct closure bodies still share a callable signature; without this
    /// they would unify as different closure identities and be rejected.
    fn callable_array_element_expectation(
        &mut self,
        elements: &[ast::Expr],
        expected: &TypeTerm,
        span: Span,
    ) -> Option<TypeTerm> {
        if elements.len() < 2 || !matches!(expected, TypeTerm::Var(_)) {
            return None;
        }
        let vacancies = self.array_callable_parameters(&elements[0])?;
        if !elements[1..]
            .iter()
            .all(|element| self.array_callable_parameters(element).is_some())
        {
            return None;
        }
        let parameters: Vec<TypeTerm> = (0..vacancies.len())
            .map(|_| self.fresh_var(span, "callable array parameter"))
            .collect();
        let result = self.fresh_var(span, "callable array result");
        Some(TypeTerm::Function {
            parameters,
            vacancies,
            result: Box::new(result),
        })
    }

    fn array_callable_parameters(&mut self, expression: &ast::Expr) -> Option<Vec<bool>> {
        let path = match &strip_parens(expression).kind {
            ast::ExprKind::Closure(closure) => {
                return Some(closure.params.iter().map(|p| p.vacant).collect());
            }
            ast::ExprKind::Path(path) => path,
            _ => return None,
        };
        let [segment] = path.segments.as_slice() else {
            return None;
        };
        let binding = match self.scope.resolve(&segment.name, segment.name_span).ok()? {
            Resolution::Global(id) => {
                let function = self
                    .definitions
                    .values()
                    .find(|value| value.def_id == id && value.kind == ValueKind::Function)?;
                return Some(function.params.iter().map(|p| p.vacant).collect());
            }
            Resolution::Local(local) => local.binding,
            Resolution::Capture { binding, .. } => binding.id,
        };
        let ty = self
            .capture_places
            .get(&binding)
            .map(|place| &place.ty)
            .or_else(|| self.known_local_ty.get(self.bindings.get(&binding)?))?;
        self.resolved_parameter_vacancies(&self.inference.resolve_term(ty))
    }

    /// Materialize a function-typed temporary when a closure operand fills a
    /// callable array slot. The array then carries one uniform callable shape.
    fn coerce_callable_operand(&mut self, value: Value, target: &TypeTerm, span: Span) -> Operand {
        if !self.term_is_closure(&value.ty) || !self.term_is_function(target) {
            return value.operand;
        }
        if self.term_type_id(&value.ty) == self.term_type_id(target) {
            return value.operand;
        }
        let (local, _) = self.new_temp(target.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Store {
                destination: local,
                incoming: value.operand,
            },
        );
        Operand::Local(local)
    }

    fn term_is_closure(&self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Closure { .. } => true,
            TypeTerm::Resolved(id) => matches!(self.types.get(id), Some(TypeKind::Closure { .. })),
            _ => false,
        }
    }

    fn term_is_function(&self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Function { .. } => true,
            TypeTerm::Resolved(id) => matches!(self.types.get(id), Some(TypeKind::Function(_))),
            _ => false,
        }
    }

    fn array_element_expectation(&mut self, expected: &TypeTerm, span: Span) -> TypeTerm {
        match expected {
            TypeTerm::InlineArray { element, .. } => (**element).clone(),
            TypeTerm::Nominal {
                definition,
                arguments,
            } if self.is_array_definition(*definition) => arguments
                .first()
                .cloned()
                .unwrap_or_else(|| self.fresh_var(span, "array element")),
            TypeTerm::Resolved(id) => {
                let known = match self.types.get(*id) {
                    Some(TypeKind::InlineArray { element, .. }) => Some(*element),
                    Some(TypeKind::Nominal {
                        definition,
                        arguments,
                    }) if self.is_array_definition(*definition) => arguments.first().copied(),
                    _ => None,
                };
                match known {
                    Some(element) => TypeTerm::from_type(element, self.types),
                    None => self.fresh_var(span, "array element"),
                }
            }
            _ => self.fresh_var(span, "array element"),
        }
    }

    fn is_array_definition(&self, definition: crate::ids::TypeDefId) -> bool {
        self.definitions
            .prelude_type_ids()
            .is_some_and(|ids| ids.array == definition)
    }

    fn lower_tuple(&mut self, elements: &[ast::Expr], span: Span, expected: TypeTerm) -> Value {
        if elements.is_empty() {
            return self.lower_unit(span, expected);
        }
        let expectations = self.tuple_expectations(&expected, elements.len(), span);
        let mut fields = Vec::with_capacity(elements.len());
        let mut element_terms = Vec::with_capacity(elements.len());
        let mut saw_never = false;
        for (element, expectation) in elements.iter().zip(expectations) {
            let value = self.lower_expr_value(element, expectation.clone());
            if self.is_never_term(&value.ty) {
                saw_never = true;
            } else {
                // A closure can defer its contextual check until this
                // component has a type. Bind it even for an inferred tuple.
                self.inference.equalize(
                    value.ty.clone(),
                    expectation,
                    element.span,
                    ExpectedSource::Contextual,
                );
            }
            element_terms.push(value.ty);
            self.hold_operand(value.operand);
            fields.push(value.operand);
        }
        if saw_never {
            return self.stop_with_never(span);
        }
        let result_ty = TypeTerm::Tuple(element_terms.clone());
        self.inference.equalize(
            result_ty.clone(),
            expected,
            span,
            ExpectedSource::Contextual,
        );
        let (local, destination) = self.new_temp(result_ty.clone(), span);
        match self.concrete_tuple(&element_terms) {
            Some(kind) => {
                self.builder.emit_concrete(
                    span,
                    OperationKind::Construct {
                        kind,
                        fields,
                        destination,
                    },
                );
            }
            None => {
                self.builder.emit_unresolved(
                    span,
                    UnresolvedOp::TupleConstruct {
                        elements: element_terms,
                        fields,
                        destination,
                        result_ty: result_ty.clone(),
                    },
                );
            }
        }
        Value {
            operand: Operand::Local(local),
            ty: result_ty,
        }
    }

    fn tuple_expectations(
        &mut self,
        expected: &TypeTerm,
        length: usize,
        span: Span,
    ) -> Vec<TypeTerm> {
        let expected = match self.inference.resolve_term(expected) {
            TypeTerm::Resolved(id) => TypeTerm::from_type(id, self.types),
            term => term,
        };
        if let TypeTerm::Tuple(elements) = expected {
            if elements.len() == length {
                return elements;
            }
        }
        (0..length)
            .map(|_| self.fresh_var(span, "tuple component"))
            .collect()
    }

    fn concrete_tuple(&mut self, elements: &[TypeTerm]) -> Option<AggregateKind> {
        let mut ids = Vec::with_capacity(elements.len());
        for element in elements {
            ids.push(self.term_type_id(element)?);
        }
        Some(AggregateKind::Tuple(ids))
    }

    fn lower_borrow(
        &mut self,
        unary: &ast::UnaryExpr,
        expected: TypeTerm,
        claims: Box<[Assumption]>,
    ) -> Value {
        let span = Span::new(unary.op_span.file, unary.op_span.start, unary.expr.span.end);
        if let (ast::UnaryOp::Ref, ast::ExprKind::Array(elements)) =
            (unary.op, &strip_parens(&unary.expr).kind)
        {
            return self.lower_borrowed_array(elements, unary.expr.span, expected);
        }
        let Some(place) = self.lower_place(&unary.expr) else {
            if self.builder.terminated {
                return self.stop_with_never(unary.op_span);
            }
            return self.dummy(unary.op_span);
        };
        let mode = if unary.op != ast::UnaryOp::Ref {
            RefMode::Exclusive
        } else {
            RefMode::Shared
        };
        if unary.op == ast::UnaryOp::RefMut
            && !self.check_mutation_allowed(&place, unary.op_span, "borrow exclusively")
        {
            return self.dummy(unary.op_span);
        }
        if unary.op == ast::UnaryOp::ReborrowView {
            if let Some((base, _, _)) = self.place_root_info(place.place) {
                let declaration = &mut self.builder.locals[base];
                if declaration.binding_mutability == BindingMutability::Immutable {
                    declaration.binding_mutability = BindingMutability::Reborrowable;
                }
            }
        }
        let value = self.borrow_with_claims(place, mode, span, claims);
        self.inference.equalize(
            value.ty.clone(),
            expected,
            unary.op_span,
            ExpectedSource::Operator,
        );
        value
    }

    fn lower_copy(&mut self, expr: &ast::Expr, claims: Box<[Assumption]>) -> Value {
        match self.lower_place(expr) {
            Some(place) => {
                let value = self.read_with_claims(place.clone(), expr.span, ReadMode::Copy, claims);
                self.drop_temporary_place_base(&place, expr.span);
                value
            }
            None if self.builder.terminated => self.stop_with_never(expr.span),
            None => self.dummy(expr.span),
        }
    }

    fn lower_move(&mut self, unary: &ast::UnaryExpr, claims: Box<[Assumption]>) -> Value {
        let span = Span::new(unary.op_span.file, unary.op_span.start, unary.expr.span.end);
        let Some(place) = self.lower_place(&unary.expr) else {
            if self.builder.terminated {
                return self.stop_with_never(unary.op_span);
            }
            return self.dummy(unary.op_span);
        };
        if self.reject_slice_value(&place, unary.op_span) {
            return self.poisoned(unary.op_span);
        }
        let (local, destination) = self.new_temp(place.ty.clone(), span);
        // A moved field can carry an allocation borrowed by a sibling
        // local. Resolve the cleanup order from the live loan targets.
        if let Some(source) = self.builder.place(place.place) {
            if !source.is_direct() || self.pending_field_projections.contains_key(&place.place) {
                self.partially_dropped.insert(source.base);
            }
        }
        let operation = DraftOperation::concrete(
            SourceRef::new(span),
            OperationKind::Move {
                source: place.place,
                destination,
            },
        );
        self.builder.emit(operation.with_assumptions(claims));
        self.drop_temporary_place_base(&place, unary.op_span);
        Value {
            operand: Operand::Local(local),
            ty: place.ty,
        }
    }

    fn lower_unary(&mut self, unary: &ast::UnaryExpr, expected: TypeTerm) -> Value {
        let span = Span::new(unary.op_span.file, unary.op_span.start, unary.expr.span.end);
        match unary.op {
            ast::UnaryOp::Move => self.lower_move(unary, Box::default()),
            ast::UnaryOp::Ref | ast::UnaryOp::RefMut | ast::UnaryOp::ReborrowView => {
                self.lower_borrow(unary, expected, Box::default())
            }
            ast::UnaryOp::Deref => match self.lower_place(&ast::Expr {
                kind: ast::ExprKind::Unary(unary.clone()),
                span: unary.op_span,
            }) {
                Some(place) => {
                    let value = self.read_place(place.clone(), span, ReadMode::Copy);
                    self.drop_temporary_place_base(&place, unary.op_span);
                    value
                }
                None if self.builder.terminated => self.stop_with_never(unary.op_span),
                None => self.dummy(unary.op_span),
            },
            ast::UnaryOp::Neg => {
                if let ast::ExprKind::Int(literal) = &strip_parens(&unary.expr).kind {
                    return self.lower_int_literal(literal, true, span, expected);
                }
                if let ast::ExprKind::Float(literal) = &strip_parens(&unary.expr).kind {
                    return self.lower_float_literal(literal, true, span, expected);
                }
                self.lower_numeric_unary(unary, expected, crate::mir::UnaryOp::Neg, false)
            }
            ast::UnaryOp::Pos => {
                self.lower_numeric_unary(unary, expected, crate::mir::UnaryOp::Plus, false)
            }
            ast::UnaryOp::Not => {
                self.lower_numeric_unary(unary, expected, crate::mir::UnaryOp::Not, false)
            }
            ast::UnaryOp::BitNot => {
                self.lower_numeric_unary(unary, expected, crate::mir::UnaryOp::BitNot, true)
            }
        }
    }

    fn lower_numeric_unary(
        &mut self,
        unary: &ast::UnaryExpr,
        expected: TypeTerm,
        op: crate::mir::UnaryOp,
        integer_only: bool,
    ) -> Value {
        let operand = self.lower_expr(&unary.expr, expected.clone());
        if self.is_never_term(&operand.ty) {
            return self.stop_with_never(unary.op_span);
        }
        match op {
            crate::mir::UnaryOp::Not => {
                let bool_ty = TypeTerm::Resolved(self.types.bool());
                self.inference.equalize(
                    operand.ty.clone(),
                    bool_ty.clone(),
                    unary.op_span,
                    ExpectedSource::Operator,
                );
                self.inference.equalize(
                    bool_ty.clone(),
                    expected,
                    unary.op_span,
                    ExpectedSource::Operator,
                );
                let (local, destination) = self.new_temp(bool_ty.clone(), unary.op_span);
                self.builder.emit_concrete(
                    unary.op_span,
                    OperationKind::Unary {
                        op,
                        argument: operand.operand,
                        destination,
                    },
                );
                Value {
                    operand: Operand::Local(local),
                    ty: bool_ty,
                }
            }
            crate::mir::UnaryOp::BitNot => {
                self.inference
                    .integer_only(operand.ty.clone(), unary.op_span);
                self.inference.equalize(
                    operand.ty.clone(),
                    expected,
                    unary.op_span,
                    ExpectedSource::Operator,
                );
                let (local, destination) = self.new_temp(operand.ty.clone(), unary.op_span);
                self.builder.emit_concrete(
                    unary.op_span,
                    OperationKind::Unary {
                        op,
                        argument: operand.operand,
                        destination,
                    },
                );
                Value {
                    operand: Operand::Local(local),
                    ty: operand.ty,
                }
            }
            _ => {
                if op == crate::mir::UnaryOp::Neg {
                    self.inference
                        .require_negatable(operand.ty.clone(), unary.op_span);
                } else if integer_only {
                    self.inference
                        .integer_only(operand.ty.clone(), unary.op_span);
                } else {
                    self.inference
                        .require_numeric(operand.ty.clone(), unary.op_span);
                }
                self.inference.equalize(
                    operand.ty.clone(),
                    expected,
                    unary.op_span,
                    ExpectedSource::Operator,
                );

                let (local, destination) = self.new_temp(operand.ty.clone(), unary.op_span);
                self.builder.emit_concrete(
                    unary.op_span,
                    OperationKind::Unary {
                        op,
                        argument: operand.operand,
                        destination,
                    },
                );
                Value {
                    operand: Operand::Local(local),
                    ty: operand.ty,
                }
            }
        }
    }

    fn lower_binary(&mut self, binary: &ast::BinaryExpr, expected: TypeTerm) -> Value {
        if matches!(binary.op, ast::BinOp::And | ast::BinOp::Or) {
            return self.lower_short_circuit(binary, expected);
        }
        let Some(op) = binary_op(binary.op) else {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "a range expression is only valid as a slice bound or a for-loop source",
                    binary.op_span,
                )
                .with_note("write the range inside `place[start..end]` or a `for` loop"),
            );
            return self.poisoned(binary.op_span);
        };
        let (lhs_expected, rhs_expected) = if op.is_comparison() {
            let operand_ty = self.fresh_var(binary.op_span, "comparison operand");
            (operand_ty.clone(), operand_ty)
        } else {
            (expected.clone(), expected.clone())
        };
        let lhs = self.lower_expr(&binary.lhs, lhs_expected);
        let rhs = self.lower_expr(&binary.rhs, rhs_expected);
        if self.is_never_term(&lhs.ty) || self.is_never_term(&rhs.ty) {
            return self.stop_with_never(binary.lhs.span);
        }
        let result_ty =
            self.apply_binary_constraints(op, &lhs.ty, &rhs.ty, expected, binary.op_span);
        if op.is_equality() && self.term_is_bool(&lhs.ty) && self.term_is_bool(&rhs.ty) {
            return self.lower_bool_equality(op, lhs, rhs, binary.op_span);
        }
        let (local, destination) = self.new_temp(result_ty.clone(), binary.op_span);
        self.builder.emit_concrete(
            binary.op_span,
            OperationKind::Binary {
                op,
                left: lhs.operand,
                right: rhs.operand,
                destination,
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: result_ty,
        }
    }

    fn term_is_bool(&mut self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Resolved(id) => return matches!(self.types.get(id), Some(TypeKind::Bool)),
            TypeTerm::Var(var) if !self.inference.is_numeric_or_array_literal(var) => {}
            _ => return false,
        }
        // The operand may still be an inference variable whose Boolean type is
        // only exposed by solving the current constraint set. Solve a snapshot
        // without disturbing the live inference state, mirroring reference
        // detection above.
        let snapshot = self.inference.solved_snapshot(self.types);
        match snapshot.resolve_term(term) {
            TypeTerm::Resolved(id) => matches!(self.types.get(id), Some(TypeKind::Bool)),
            _ => false,
        }
    }

    /// Lower Boolean equality with the existing branch and negation
    /// operations. The runtime has no dedicated Boolean-equality binary op, so
    /// `a == b` becomes a branch on `a` that selects `b` or `!b`.
    fn lower_bool_equality(
        &mut self,
        op: crate::mir::BinaryOp,
        lhs: Value,
        rhs: Value,
        span: Span,
    ) -> Value {
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        let (result_local, result_place) = self.new_temp(bool_ty.clone(), span);
        let rhs_local = self.value_local(rhs, span);
        let then_block = self.builder.alloc_block(span);
        let else_block = self.builder.alloc_block(span);
        let join_block = self.builder.alloc_block(span);
        self.builder.terminate(
            span,
            TerminatorKind::Branch {
                condition: lhs.operand,
                then_block,
                else_block,
            },
        );

        let rhs_place = self.direct_place(rhs_local);
        let equals = op == crate::mir::BinaryOp::Eq;
        self.builder.start_block(then_block);
        if equals {
            self.builder.emit_concrete(
                span,
                OperationKind::Copy {
                    source: rhs_place,
                    destination: result_place,
                },
            );
        } else {
            self.emit_bool_not(rhs_local, result_place, span);
        }
        self.builder
            .terminate(span, TerminatorKind::Goto(join_block));

        self.builder.start_block(else_block);
        if equals {
            self.emit_bool_not(rhs_local, result_place, span);
        } else {
            self.builder.emit_concrete(
                span,
                OperationKind::Copy {
                    source: rhs_place,
                    destination: result_place,
                },
            );
        }
        self.builder
            .terminate(span, TerminatorKind::Goto(join_block));

        self.builder.start_block(join_block);
        Value {
            operand: Operand::Local(result_local),
            ty: bool_ty,
        }
    }

    fn emit_bool_not(&mut self, source: LocalId, destination: PlaceId, span: Span) {
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        let (negated, negated_place) = self.new_temp(bool_ty, span);
        self.builder.emit_concrete(
            span,
            OperationKind::Unary {
                op: crate::mir::UnaryOp::Not,
                argument: Operand::Local(source),
                destination: negated_place,
            },
        );
        let source = self.direct_place(negated);
        self.builder.emit_concrete(
            span,
            OperationKind::Copy {
                source,
                destination,
            },
        );
    }

    fn apply_binary_constraints(
        &mut self,
        op: crate::mir::BinaryOp,
        lhs: &TypeTerm,
        rhs: &TypeTerm,
        expected: TypeTerm,
        span: Span,
    ) -> TypeTerm {
        if op.is_comparison() {
            if op.is_equality() {
                self.inference.require_scalar_equality(lhs.clone(), span);
                self.inference.require_scalar_equality(rhs.clone(), span);
            } else {
                self.inference.require_numeric(lhs.clone(), span);
                self.inference.require_numeric(rhs.clone(), span);
            }
            self.inference
                .equalize(lhs.clone(), rhs.clone(), span, ExpectedSource::Comparison);
            let bool_ty = TypeTerm::Resolved(self.types.bool());
            self.inference
                .equalize(bool_ty.clone(), expected, span, ExpectedSource::Comparison);
            return bool_ty;
        }
        if op.requires_integers() {
            self.inference.integer_only(lhs.clone(), span);
            self.inference.integer_only(rhs.clone(), span);
        } else {
            self.inference.require_numeric(lhs.clone(), span);
            self.inference.require_numeric(rhs.clone(), span);
        }
        self.inference
            .equalize(lhs.clone(), rhs.clone(), span, ExpectedSource::Operator);
        self.inference
            .equalize(lhs.clone(), expected, span, ExpectedSource::Operator);
        lhs.clone()
    }

    fn lower_short_circuit(&mut self, binary: &ast::BinaryExpr, expected: TypeTerm) -> Value {
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        self.inference.equalize(
            bool_ty.clone(),
            expected,
            binary.op_span,
            ExpectedSource::Operator,
        );
        let result_local = self.new_temp(bool_ty.clone(), binary.op_span).0;
        let result_place = self.direct_place(result_local);

        let lhs = self.lower_condition(&binary.lhs);

        let rhs_block = self.builder.alloc_block(binary.op_span);
        let short_block = self.builder.alloc_block(binary.op_span);
        let join_block = self.builder.alloc_block(binary.op_span);
        let is_and = binary.op == ast::BinOp::And;
        let (then_block, else_block) = if is_and {
            (rhs_block, short_block)
        } else {
            (short_block, rhs_block)
        };
        self.builder
            .branch(binary.op_span, lhs, then_block, else_block);

        self.builder.start_block(rhs_block);
        if let Some(rhs) = self.lower_condition(&binary.rhs) {
            self.builder.emit_concrete(
                binary.op_span,
                OperationKind::Store {
                    destination: result_local,
                    incoming: rhs,
                },
            );
            self.builder
                .terminate(binary.op_span, TerminatorKind::Goto(join_block));
        }

        self.builder.start_block(short_block);
        let short_value = !is_and;
        if let Ok(value) = self.constants.bool(short_value) {
            self.builder.emit_concrete(
                binary.op_span,
                OperationKind::Constant {
                    value,
                    destination: result_place,
                },
            );
        }
        self.builder
            .terminate(binary.op_span, TerminatorKind::Goto(join_block));

        self.builder.start_block(join_block);
        if lhs.is_none() {
            return self.stop_with_never(binary.op_span);
        }
        Value {
            operand: Operand::Local(result_local),
            ty: bool_ty,
        }
    }

    fn lower_cast(&mut self, cast: &ast::CastExpr, expected: TypeTerm) -> Value {
        let Some(primitive) = cast.target else {
            self.unsupported("non-primitive conversions", cast.target_span);
            return self.poisoned(cast.span);
        };
        if !primitive.is_numeric() {
            self.unsupported("non-numeric conversions", cast.target_span);
            return self.poisoned(cast.span);
        }
        let target_id = self.types.primitive(primitive);
        let Some(target_numeric) =
            crate::types::infer::NumericType::from_type(self.types, target_id)
        else {
            self.internal("numeric conversion target is not numeric", cast.target_span);
            return self.dummy(cast.span);
        };
        let operand_expected = self.fresh_var(cast.expr.span, "conversion operand");
        let operand = self.lower_expr(&cast.expr, operand_expected);
        if self.is_never_term(&operand.ty) {
            return self.stop_with_never(cast.span);
        }
        let result_ty = self
            .inference
            .conversion(operand.ty.clone(), target_numeric, cast.span);
        self.inference.equalize(
            result_ty.clone(),
            expected,
            cast.span,
            ExpectedSource::Conversion,
        );
        let (local, destination) = self.new_temp(result_ty.clone(), cast.span);
        self.builder.emit_concrete(
            cast.span,
            OperationKind::Convert {
                argument: operand.operand,
                target: mir_numeric(primitive),
                destination,
            },
        );
        Value {
            operand: Operand::Local(local),
            ty: result_ty,
        }
    }

    fn lower_condition(&mut self, expr: &ast::Expr) -> Option<Operand> {
        self.with_expression(expr.span, |ctx| ctx.lower_condition_inner(expr))
            .flatten()
    }

    fn lower_condition_inner(&mut self, expr: &ast::Expr) -> Option<Operand> {
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        let condition = self.lower_expr_inner(expr, bool_ty.clone());
        self.inference.equalize(
            condition.ty.clone(),
            bool_ty,
            expr.span,
            ExpectedSource::Operator,
        );
        if self.is_never_term(&condition.ty) || self.builder.terminated {
            self.builder.close_unreachable(expr.span);
            None
        } else {
            Some(condition.operand)
        }
    }

    /// Send each Boolean test directly to its two continuations. A skipped
    /// right operand has no effects, just as in a nested conditional.
    /// Return false if the condition itself diverges before either choice.
    fn lower_branch(&mut self, expr: &ast::Expr, yes: BlockId, no: BlockId) -> bool {
        self.with_expression(expr.span, |ctx| ctx.lower_branch_inner(expr, yes, no))
            .unwrap_or(false)
    }

    fn lower_branch_inner(&mut self, expr: &ast::Expr, yes: BlockId, no: BlockId) -> bool {
        match &expr.kind {
            ast::ExprKind::Binary(binary)
                if matches!(binary.op, ast::BinOp::And | ast::BinOp::Or) =>
            {
                let rhs = self.builder.alloc_block(binary.rhs.span);
                let (on_true, on_false) = if binary.op == ast::BinOp::And {
                    (rhs, no)
                } else {
                    (yes, rhs)
                };
                let continues = self.lower_branch(&binary.lhs, on_true, on_false);
                // Even an unreachable operand needs type checking and proof sites.
                self.builder.start_block(rhs);
                self.lower_branch(&binary.rhs, yes, no);
                continues
            }
            ast::ExprKind::Unary(unary) if unary.op == ast::UnaryOp::Not => {
                self.lower_branch(&unary.expr, no, yes)
            }
            ast::ExprKind::Paren(inner) => self.lower_branch(inner, yes, no),
            _ => {
                let value = self.lower_condition_inner(expr);
                self.builder.branch(expr.span, value, yes, no);
                value.is_some()
            }
        }
    }

    fn lower_proof(
        &mut self,
        kind: ast::ProofKind,
        condition: Option<&ast::Expr>,
        span: Span,
        expected: TypeTerm,
    ) -> Value {
        debug_assert_eq!(kind == ast::ProofKind::Marker, condition.is_none());
        let Ok(site) = self.builder.proof_sites.alloc() else {
            self.builder.overflowed = true;
            return self.poisoned(span);
        };
        self.builder
            .emit_concrete(span, OperationKind::ProofStart { site, kind });
        if let Some(expr) = condition {
            let Some(condition) = self.lower_condition(expr) else {
                return self.stop_with_never(span);
            };
            self.builder
                .emit_concrete(span, OperationKind::ProofAssert { site, condition });
        }
        self.lower_unit(span, expected)
    }

    fn lower_if(&mut self, if_expr: &ast::IfExpr, expected: TypeTerm) -> Value {
        let then_block = self.builder.alloc_block(if_expr.then_branch.span);

        if let Some(else_branch) = &if_expr.else_branch {
            let else_block = self.builder.alloc_block(else_branch.span());
            let join_block = self.builder.alloc_block(if_expr.span);
            let continues = self.lower_branch(&if_expr.condition, then_block, else_block);
            let expected = if continues {
                expected
            } else {
                self.fresh_var(if_expr.span, "unreachable branch result")
            };
            let result_local = self.new_temp(expected.clone(), if_expr.span).0;
            let result_place = self.direct_place(result_local);

            self.builder.start_block(then_block);
            let then_ty = self.lower_block_body(
                &if_expr.then_branch,
                Some(result_place),
                expected.clone(),
                CleanupReason::ScopeExit,
                true,
            );
            let then_continues = !self.builder.terminated;
            if then_continues {
                self.builder
                    .terminate(if_expr.then_branch.span, TerminatorKind::Goto(join_block));
            }

            self.builder.start_block(else_block);
            let else_ty = match else_branch {
                ast::ElseBranch::Block(block) => self.lower_block_body(
                    block,
                    Some(result_place),
                    expected.clone(),
                    CleanupReason::ScopeExit,
                    true,
                ),
                ast::ElseBranch::If(nested) => {
                    let value = self.lower_if(nested, expected.clone());
                    self.inference.equalize(
                        value.ty.clone(),
                        expected.clone(),
                        nested.span,
                        ExpectedSource::Branch,
                    );
                    if !self.builder.terminated {
                        let source = self.value_place(&value, nested.span);
                        self.builder.emit_concrete(
                            nested.span,
                            OperationKind::Move {
                                source,
                                destination: result_place,
                            },
                        );
                    }
                    value.ty
                }
            };
            let else_continues = !self.builder.terminated;
            if else_continues {
                self.builder
                    .terminate(else_branch.span(), TerminatorKind::Goto(join_block));
            }

            self.builder.start_block(join_block);
            if !then_continues && !else_continues {
                let never = TypeTerm::Resolved(self.types.never());
                self.builder.locals[result_local].ty = never;
                return self.stop_with_never(if_expr.span);
            }
            let result_ty = if matches!(expected, TypeTerm::Var(_)) && then_ty == else_ty {
                then_ty.clone()
            } else {
                expected.clone()
            };
            self.inference
                .branch_result(vec![then_ty, else_ty], expected, if_expr.span);
            if !continues {
                return self.stop_with_never(if_expr.span);
            }
            Value {
                operand: Operand::Local(result_local),
                ty: result_ty,
            }
        } else {
            let join_block = self.builder.alloc_block(if_expr.span);
            let continues = self.lower_branch(&if_expr.condition, then_block, join_block);
            self.builder.start_block(then_block);
            let void_ty = TypeTerm::Resolved(self.types.void());
            let then_ty = self.lower_block_body(
                &if_expr.then_branch,
                None,
                void_ty,
                CleanupReason::ScopeExit,
                true,
            );
            if !self.builder.terminated {
                self.builder
                    .terminate(if_expr.then_branch.span, TerminatorKind::Goto(join_block));
            }
            self.builder.start_block(join_block);
            if !continues {
                return self.stop_with_never(if_expr.span);
            }
            self.inference
                .if_without_else(then_ty, expected.clone(), if_expr.span);
            self.lower_unit(if_expr.span, expected)
        }
    }

    fn lower_while(&mut self, while_expr: &ast::WhileExpr) {
        let condition_block = self.builder.alloc_block(while_expr.span);
        let body_block = self.builder.alloc_block(while_expr.body.span);
        let exit_block = self.builder.alloc_block(while_expr.span);
        self.builder
            .terminate(while_expr.span, TerminatorKind::Goto(condition_block));

        self.builder.start_block(condition_block);
        let continues = self.lower_branch(&while_expr.condition, body_block, exit_block);

        self.builder.start_block(body_block);
        let base_depth = self.scopes.len();
        self.loops.push(LoopTarget {
            break_block: exit_block,
            continue_block: condition_block,
            base_depth,
        });
        let void_ty = TypeTerm::Resolved(self.types.void());
        self.lower_block_body(
            &while_expr.body,
            None,
            void_ty,
            CleanupReason::ScopeExit,
            true,
        );
        self.loops.pop();
        if !self.builder.terminated {
            self.builder
                .terminate(while_expr.body.span, TerminatorKind::Goto(condition_block));
        }
        self.builder.start_block(exit_block);
        if !continues {
            self.builder.close_unreachable(while_expr.span);
        } else if matches!(
            strip_parens(&while_expr.condition).kind,
            ast::ExprKind::Bool(true)
        ) && !crate::mir::visit::reaches_without(
            &self.builder.blocks,
            body_block,
            exit_block,
            condition_block,
        ) {
            // A break in a detached continuation cannot make this loop exit.
            self.builder.blocks[condition_block].terminator.kind = TerminatorKind::Goto(body_block);
            self.builder
                .terminate(while_expr.span, TerminatorKind::Unreachable);
        }
    }

    /// Lower `for (pattern in source) { body }`.
    ///
    /// Range sources take the half-open integer path. Every other source is
    /// evaluated exactly once in a fresh loop scope, then dispatched by its
    /// resolved shape: an exclusive generator reference, a borrowed slice or
    /// array, or an owned array.
    fn lower_for(&mut self, for_expr: &ast::ForExpr) {
        if !is_irrefutable(&for_expr.pattern, self.definitions) {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "for-loop item pattern must be irrefutable",
                    for_expr.pattern.span,
                )
                .with_note("the pattern must match every possible item"),
            );
            return;
        }
        if let Some((start, end)) = range_bounds(&for_expr.iter) {
            self.lower_range_for(for_expr, start, end);
            return;
        }

        let span = for_expr.iter.span;
        self.push_scope();
        let loop_scope_index = self.scopes.len().saturating_sub(1);
        let source_expectation = self.fresh_var(span, "for loop source");
        let source = self.lower_expr(&for_expr.iter, source_expectation);
        if self.is_never_term(&source.ty) {
            let item = self.fresh_var(for_expr.pattern.span, "unreachable iteration item");
            self.lower_unreachable_for(for_expr, item.clone());
            self.inference
                .bottom_default(item, for_expr.pattern.span, Vec::new());
            self.pop_scope_metadata();
            return;
        }
        if self.exclusive_generator_frame(&source.ty).is_some() {
            self.lower_generator_for(for_expr, source, loop_scope_index);
        } else {
            self.lower_sequence_for(for_expr, source, loop_scope_index);
        }
    }

    /// Lower `for (pattern in start..end) { body }`.
    ///
    /// The source is half-open with step one. Both bounds are evaluated once,
    /// in written order, and must resolve to the same integer type. The index
    /// is an ordinary internal local of that type. The condition `index < end`
    /// runs before every body iteration and before every increment, so the
    /// increment executes only when `index < end`. It therefore cannot overflow:
    /// at `index == end` the condition selects the exit, and when `end` is the
    /// maximum value the last increment reaches `end` without passing it.
    fn lower_range_for(
        &mut self,
        for_expr: &ast::ForExpr,
        start_expr: &ast::Expr,
        end_expr: &ast::Expr,
    ) {
        let condition_block = self.builder.alloc_block(for_expr.span);
        let body_block = self.builder.alloc_block(for_expr.body.span);
        let increment_block = self.builder.alloc_block(for_expr.span);
        let exit_block = self.builder.alloc_block(for_expr.span);

        // The loop scope owns the bounds, index, and step temporaries. `break`
        // jumps to the exit block, whose cleanup frame covers this scope.
        self.push_scope();
        let loop_scope_index = self.scopes.len().saturating_sub(1);

        let bound_ty = self.fresh_var(for_expr.span, "range bound type");
        self.inference.integer_only(bound_ty.clone(), for_expr.span);
        let previous_deferral = self.defer_integer_constants;
        self.defer_integer_constants = true;
        let start = self.lower_expr(start_expr, bound_ty.clone());
        let end = self.lower_expr(end_expr, bound_ty.clone());
        self.defer_integer_constants = previous_deferral;
        if self.is_never_term(&start.ty) || self.is_never_term(&end.ty) {
            if let TypeTerm::Var(id) = &bound_ty {
                self.inference
                    .default_if_unconstrained(*id, self.types.i64(), for_expr.span);
            }
            self.lower_unreachable_for(for_expr, bound_ty);
            self.pop_scope_metadata();
            return;
        }
        self.inference.equalize(
            start.ty.clone(),
            bound_ty.clone(),
            start_expr.span,
            ExpectedSource::Operator,
        );
        self.inference.equalize(
            end.ty.clone(),
            bound_ty.clone(),
            end_expr.span,
            ExpectedSource::Operator,
        );

        let index_local = self.new_temp(bound_ty.clone(), for_expr.span).0;
        self.known_local_ty.insert(index_local, bound_ty.clone());
        self.write_to_local(index_local, start, start_expr.span);
        self.register_scope_local(index_local);

        self.builder
            .terminate(for_expr.span, TerminatorKind::Goto(condition_block));

        self.builder.start_block(condition_block);
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        self.inference.equalize(
            bound_ty.clone(),
            end.ty.clone(),
            for_expr.span,
            ExpectedSource::Comparison,
        );
        self.inference
            .require_scalar_equality(bound_ty.clone(), for_expr.span);
        let (condition_local, condition_place) = self.new_temp(bool_ty.clone(), for_expr.span);
        self.builder.emit_concrete(
            for_expr.span,
            OperationKind::Binary {
                op: crate::mir::BinaryOp::Lt,
                left: Operand::Local(index_local),
                right: end.operand,
                destination: condition_place,
            },
        );
        self.builder.terminate(
            for_expr.span,
            TerminatorKind::Branch {
                condition: Operand::Local(condition_local),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.builder.start_block(body_block);
        self.push_scope();
        let (item_local, item_place) = self.new_temp(bound_ty.clone(), for_expr.pattern.span);
        self.register_scope_local(item_local);
        let index_place = self.direct_place(index_local);
        self.builder.emit_concrete(
            for_expr.pattern.span,
            OperationKind::Copy {
                source: index_place,
                destination: item_place,
            },
        );
        self.lower_for_body(
            for_expr,
            PlaceRef {
                place: item_place,
                ty: bound_ty.clone(),
            },
            exit_block,
            increment_block,
        );
        self.pop_scope_metadata();

        self.builder.start_block(increment_block);
        let (step_local, step_place) = self.new_temp(bound_ty.clone(), for_expr.span);
        self.register_scope_local(step_local);
        self.initialized.insert(step_local);
        self.builder.emit_unresolved(
            for_expr.span,
            UnresolvedOp::RangeStep {
                destination: step_place,
                result_ty: bound_ty.clone(),
            },
        );
        let (next_local, next_place) = self.new_temp(bound_ty.clone(), for_expr.span);
        self.register_scope_local(next_local);
        self.initialized.insert(next_local);
        self.known_local_ty.insert(next_local, bound_ty.clone());
        self.builder.emit_concrete(
            for_expr.span,
            OperationKind::Binary {
                op: crate::mir::BinaryOp::Add,
                left: Operand::Local(index_local),
                right: Operand::Local(step_local),
                destination: next_place,
            },
        );
        self.write_to_local(
            index_local,
            Value {
                operand: Operand::Local(next_local),
                ty: bound_ty.clone(),
            },
            for_expr.span,
        );
        self.builder
            .terminate(for_expr.span, TerminatorKind::Goto(condition_block));

        self.builder.start_block(exit_block);
        self.emit_cleanup_frame(loop_scope_index, CleanupReason::ScopeExit, for_expr.span);
        self.pop_scope_metadata();
    }

    /// Resolve a source term that is an exclusive reference to a generator
    /// frame. Shared references and frame values are not accepted for `for`.
    fn exclusive_generator_frame(
        &mut self,
        term: &TypeTerm,
    ) -> Option<(BodyId, Vec<TypeTerm>, TypeTerm)> {
        let resolved = self.inference.resolve_term(term);
        match resolved {
            TypeTerm::Reference {
                mode: RefMode::Exclusive,
                target,
            } => {
                let (body, arguments) = self.generator_frame_from_term(&target)?;
                Some((body, arguments, (*target).clone()))
            }
            TypeTerm::Resolved(id) => match self.types.get(id) {
                Some(TypeKind::Reference {
                    mode: RefMode::Exclusive,
                    target,
                }) => {
                    let target = TypeTerm::from_type(*target, self.types);
                    let (body, arguments) = self.generator_frame_from_term(&target)?;
                    Some((body, arguments, target))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn lower_generator_for(
        &mut self,
        for_expr: &ast::ForExpr,
        source: Value,
        loop_scope_index: usize,
    ) {
        let span = for_expr.iter.span;
        let Some((generator, arguments, frame_ty)) = self.exclusive_generator_frame(&source.ty)
        else {
            self.internal("generator for-source changed shape during lowering", span);
            self.pop_scope_metadata();
            return;
        };
        let Some(yielded) = self.generator_yielded_term(generator, &arguments) else {
            self.internal(
                format!("generator body {generator} has no declared yielded type"),
                span,
            );
            self.pop_scope_metadata();
            return;
        };
        let Some(option_ty) = self.generator_option_type(yielded.clone(), span) else {
            self.pop_scope_metadata();
            return;
        };
        let source_ty = source.ty.clone();
        let (source_local, _source_place) = self.new_temp(source_ty.clone(), span);
        self.register_scope_local(source_local);
        self.write_to_local(source_local, source, span);
        let source_place = self.direct_place(source_local);

        let resume_block = self.builder.alloc_block(span);
        let some_block = self.builder.alloc_block(span);
        let none_block = self.builder.alloc_block(span);
        let after_resume = self.builder.alloc_block(span);
        let exit_block = self.builder.alloc_block(span);
        self.builder
            .terminate(span, TerminatorKind::Goto(resume_block));

        self.builder.start_block(resume_block);
        self.push_scope();
        let iteration_scope_index = self.scopes.len().saturating_sub(1);

        let (reborrow_local, reborrow_place) = self.new_temp(source_ty.clone(), span);
        self.register_scope_local(reborrow_local);
        let frame_target = self.project_place(source_place, Projection::Dereference);
        self.builder.emit_concrete(
            span,
            OperationKind::Borrow {
                source: frame_target,
                mode: RefMode::Exclusive,
                destination: reborrow_place,
            },
        );
        let (option_local, option_place) = self.new_temp(option_ty.clone(), span);
        self.register_scope_local(option_local);
        // The same Option local is overwritten by the next iteration's resume
        // call, so iteration cleanup must destroy the previous value.
        self.initialized.insert(option_local);
        let site = CallSiteId::from_u32(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        self.builder.terminate(
            span,
            TerminatorKind::Call {
                site,
                target: CallTarget::GeneratorResume {
                    frame: reborrow_place,
                },
                arguments: vec![CallArgument::value(Operand::Local(reborrow_local))],
                destination: option_place,
                continuation: after_resume,
                type_arguments: Vec::new(),
            },
        );

        self.builder.start_block(after_resume);
        let Some(option_definition) = self.definitions.prelude_type_ids().map(|ids| ids.option)
        else {
            self.internal("the prelude has no Option definition", span);
            self.pop_scope_metadata();
            self.pop_scope_metadata();
            return;
        };
        let Some(variants) = self
            .definitions
            .type_def(option_definition)
            .and_then(|definition| definition.variants())
            .map(<[_]>::to_vec)
        else {
            self.internal("the prelude Option definition is not an enum", span);
            self.pop_scope_metadata();
            self.pop_scope_metadata();
            return;
        };
        let Some(some_variant) = variants
            .iter()
            .find(|variant| {
                self.definitions
                    .symbol_name(variant.name)
                    .is_some_and(|name| name == "Some")
            })
            .cloned()
        else {
            self.internal("the prelude Option definition has no Some variant", span);
            self.pop_scope_metadata();
            self.pop_scope_metadata();
            return;
        };
        let Some(none_variant) = variants
            .iter()
            .find(|variant| {
                self.definitions
                    .symbol_name(variant.name)
                    .is_some_and(|name| name == "None")
            })
            .cloned()
        else {
            self.internal("the prelude Option definition has no None variant", span);
            self.pop_scope_metadata();
            self.pop_scope_metadata();
            return;
        };
        self.builder.terminate(
            span,
            TerminatorKind::SwitchTag {
                value: option_place,
                targets: vec![(some_variant.id, some_block), (none_variant.id, none_block)],
            },
        );

        self.builder.start_block(some_block);
        self.push_scope();
        let (item_local, item_place) = self.new_temp(yielded.clone(), span);
        self.register_scope_local(item_local);
        let payload =
            self.project_place(option_place, Projection::VariantPayload(some_variant.id, 0));
        self.builder.emit_concrete(
            span,
            OperationKind::Move {
                source: payload,
                destination: item_place,
            },
        );
        let _ = frame_ty;
        self.bind_for_item(
            &for_expr.pattern,
            PlaceRef {
                place: item_place,
                ty: yielded.clone(),
            },
        );

        self.loops.push(LoopTarget {
            break_block: exit_block,
            continue_block: resume_block,
            base_depth: iteration_scope_index,
        });
        let void_ty = TypeTerm::Resolved(self.types.void());
        self.lower_block_contents(
            &for_expr.body,
            None,
            void_ty,
            CleanupReason::ScopeExit,
            false,
        );
        self.loops.pop();
        if !self.builder.terminated {
            self.emit_cleanup_frame(iteration_scope_index, CleanupReason::ScopeExit, span);
            self.builder
                .terminate(for_expr.body.span, TerminatorKind::Goto(resume_block));
        }
        self.pop_scope_metadata();

        self.builder.start_block(none_block);
        self.emit_cleanup_frame(iteration_scope_index, CleanupReason::ScopeExit, span);
        self.builder
            .terminate(for_expr.span, TerminatorKind::Goto(exit_block));
        self.pop_scope_metadata();

        self.builder.start_block(exit_block);
        self.emit_cleanup_frame(loop_scope_index, CleanupReason::ScopeExit, span);
        self.pop_scope_metadata();
    }

    fn structural_term(&mut self, term: &TypeTerm) -> TypeTerm {
        let resolved = self.inference.resolve_term(term);
        let resolved = if resolved.variables().is_empty() {
            resolved
        } else {
            self.solved_type_id(&resolved)
                .map(|id| TypeTerm::from_type(id, self.types))
                .unwrap_or(resolved)
        };
        match self.inference.resolve_term(&resolved) {
            TypeTerm::Resolved(id) => TypeTerm::from_type(id, self.types),
            other => other,
        }
    }

    fn sequence_element(&self, target: &TypeTerm) -> Option<TypeTerm> {
        match target {
            TypeTerm::Slice { element } | TypeTerm::InlineArray { element, .. } => {
                Some((**element).clone())
            }
            TypeTerm::Nominal {
                definition,
                arguments,
            } => {
                let builtin = self.definitions.type_def(*definition)?.builtin()?;
                (builtin == BuiltinType::Array)
                    .then(|| arguments.first().cloned())
                    .flatten()
            }
            _ => None,
        }
    }

    fn classify_for_sequence(&mut self, ty: &TypeTerm) -> Option<ForSequenceInfo> {
        match self.structural_term(ty) {
            TypeTerm::Reference { mode, target } => {
                let target = self.structural_term(&target);
                let element_ty = self.sequence_element(&target)?;
                let item_ty = TypeTerm::Reference {
                    mode,
                    target: Box::new(element_ty.clone()),
                };
                Some(ForSequenceInfo {
                    kind: ForSequenceKind::Borrowed(mode),
                    element_ty,
                    item_ty,
                    borrowed_target: Some(target),
                })
            }
            source => {
                let element_ty = self.sequence_element(&source)?;
                Some(ForSequenceInfo {
                    kind: ForSequenceKind::Owned,
                    item_ty: element_ty.clone(),
                    element_ty,
                    borrowed_target: None,
                })
            }
        }
    }

    fn invalid_for_source(&mut self, ty: &TypeTerm, span: Span) -> Diagnostic {
        // Programs without interface calls can skip interface elaboration.
        let target = match self.structural_term(ty) {
            TypeTerm::Reference { target, .. } => self.structural_term(&target),
            source => source,
        };
        if matches!(target, TypeTerm::GeneratorFrame { .. }) {
            return crate::frontend::interfaces::frames::invalid_loop_source(span);
        }
        Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "for-loop source is not iterable",
            span,
        )
        .with_note(
            "expected a range, a slice or array reference, an owned array, or a mutable iterator reference (&mut it)",
        )
    }

    fn usize_constant(&mut self, bits: u128, span: Span) -> Value {
        match self.constants.int(self.types.usize(), bits) {
            Ok(value) => Value {
                operand: Operand::Constant(value),
                ty: TypeTerm::Resolved(self.types.usize()),
            },
            Err(error) => {
                self.internal(format!("{error}"), span);
                self.dummy(span)
            }
        }
    }

    fn lower_sequence_length(
        &mut self,
        source_ty: &TypeTerm,
        source_place: PlaceId,
        info: &ForSequenceInfo,
        span: Span,
    ) -> Option<LocalId> {
        let usize_ty = TypeTerm::Resolved(self.types.usize());
        let argument_ty = match info.kind {
            ForSequenceKind::Borrowed(RefMode::Shared) => source_ty.clone(),
            ForSequenceKind::Borrowed(RefMode::Exclusive) => TypeTerm::Reference {
                mode: RefMode::Shared,
                target: Box::new(info.borrowed_target.clone()?),
            },
            ForSequenceKind::Owned => TypeTerm::Reference {
                mode: RefMode::Shared,
                target: Box::new(source_ty.clone()),
            },
        };
        let (argument_local, argument_place) = self.new_temp(argument_ty, span);
        match info.kind {
            ForSequenceKind::Borrowed(RefMode::Shared) => {
                self.builder.emit_concrete(
                    span,
                    OperationKind::Copy {
                        source: source_place,
                        destination: argument_place,
                    },
                );
            }
            ForSequenceKind::Borrowed(RefMode::Exclusive) => {
                let target = self.project_place(source_place, Projection::Dereference);
                self.builder.emit_concrete(
                    span,
                    OperationKind::Borrow {
                        source: target,
                        mode: RefMode::Shared,
                        destination: argument_place,
                    },
                );
            }
            ForSequenceKind::Owned => {
                self.builder.emit_concrete(
                    span,
                    OperationKind::Borrow {
                        source: source_place,
                        mode: RefMode::Shared,
                        destination: argument_place,
                    },
                );
            }
        }
        self.initialized.insert(argument_local);

        let intrinsic = self
            .definitions
            .value("len")
            .and_then(|value| value.intrinsic)?;
        let continuation = self.builder.alloc_block(span);
        let site = CallSiteId::from_u32(self.next_call_site);
        self.next_call_site = self.next_call_site.saturating_add(1);
        let (result_local, result_place) = self.new_temp(usize_ty, span);
        self.builder.terminate(
            span,
            TerminatorKind::Call {
                site,
                target: CallTarget::Intrinsic(intrinsic),
                arguments: vec![CallArgument {
                    operand: Operand::Local(argument_local),
                    convention: ArgumentConvention::Reference(RefMode::Shared),
                }],
                destination: result_place,
                continuation,
                type_arguments: Vec::new(),
            },
        );
        self.builder.start_block(continuation);
        self.initialized.insert(result_local);
        Some(result_local)
    }

    fn lower_sequence_for(
        &mut self,
        for_expr: &ast::ForExpr,
        source: Value,
        loop_scope_index: usize,
    ) {
        let span = for_expr.iter.span;
        let source_ty = source.ty.clone();
        let (source_local, _source_place) = self.new_temp(source_ty.clone(), span);
        self.register_scope_local(source_local);
        self.write_to_local(source_local, source, span);
        let source_place = self.direct_place(source_local);

        let Some(info) = self.classify_for_sequence(&source_ty) else {
            let error = self.invalid_for_source(&source_ty, span);
            self.diagnostics.push(error);
            self.emit_cleanup_frame(loop_scope_index, CleanupReason::ScopeExit, span);
            self.pop_scope_metadata();
            return;
        };
        let _ = self
            .inference
            .iterator(source_ty.clone(), info.item_ty.clone(), span);

        let usize_ty = TypeTerm::Resolved(self.types.usize());
        let Some(length_local) = self.lower_sequence_length(&source_ty, source_place, &info, span)
        else {
            self.internal("the prelude has no len intrinsic", span);
            self.emit_cleanup_frame(loop_scope_index, CleanupReason::ScopeExit, span);
            self.pop_scope_metadata();
            return;
        };

        let (index_local, _index_place) = self.new_temp(usize_ty.clone(), span);
        self.known_local_ty.insert(index_local, usize_ty.clone());
        let zero = self.usize_constant(0, span);
        self.write_to_local(index_local, zero, span);
        self.register_scope_local(index_local);

        self.register_scope_local(length_local);

        let condition_block = self.builder.alloc_block(for_expr.span);
        let body_block = self.builder.alloc_block(for_expr.body.span);
        let increment_block = self.builder.alloc_block(for_expr.span);
        let exit_block = self.builder.alloc_block(for_expr.span);
        self.builder
            .terminate(for_expr.span, TerminatorKind::Goto(condition_block));

        self.builder.start_block(condition_block);
        let bool_ty = TypeTerm::Resolved(self.types.bool());
        let (condition_local, condition_place) = self.new_temp(bool_ty, for_expr.span);
        self.builder.emit_concrete(
            for_expr.span,
            OperationKind::Binary {
                op: crate::mir::BinaryOp::Lt,
                left: Operand::Local(index_local),
                right: Operand::Local(length_local),
                destination: condition_place,
            },
        );
        let base = match info.kind {
            ForSequenceKind::Borrowed(_) => {
                self.project_place(source_place, Projection::Dereference)
            }
            ForSequenceKind::Owned => source_place,
        };
        let element_place = self.project_place(base, Projection::IndexCursor(index_local));
        let guard = Terminator::new(
            SourceRef::new(for_expr.span),
            TerminatorKind::Branch {
                condition: Operand::Local(condition_local),
                then_block: body_block,
                else_block: exit_block,
            },
        );
        self.builder.finish_block(match info.kind {
            ForSequenceKind::Owned => guard.with_owned_cursor(element_place),
            ForSequenceKind::Borrowed(_) => guard,
        });

        self.builder.start_block(body_block);
        self.push_scope();
        let item_source = match info.kind {
            ForSequenceKind::Borrowed(mode) => {
                let (item_local, item_place) = self.new_temp(info.item_ty.clone(), span);
                self.register_scope_local(item_local);
                self.builder.emit_concrete(
                    span,
                    OperationKind::Borrow {
                        source: element_place,
                        mode,
                        destination: item_place,
                    },
                );
                self.initialized.insert(item_local);
                PlaceRef {
                    place: item_place,
                    ty: info.item_ty.clone(),
                }
            }
            ForSequenceKind::Owned => {
                let (item_local, item_place) = self.new_temp(info.element_ty.clone(), span);
                self.register_scope_local(item_local);
                self.builder.emit_concrete(
                    span,
                    OperationKind::Move {
                        source: element_place,
                        destination: item_place,
                    },
                );
                self.initialized.insert(item_local);
                PlaceRef {
                    place: item_place,
                    ty: info.element_ty.clone(),
                }
            }
        };

        self.lower_for_body(for_expr, item_source, exit_block, increment_block);
        self.pop_scope_metadata();

        self.builder.start_block(increment_block);
        let step = self.usize_constant(1, span);
        let (next_local, next_place) = self.new_temp(usize_ty.clone(), span);
        self.builder.emit_concrete(
            span,
            OperationKind::Binary {
                op: crate::mir::BinaryOp::Add,
                left: Operand::Local(index_local),
                right: step.operand,
                destination: next_place,
            },
        );
        self.write_to_local(
            index_local,
            Value {
                operand: Operand::Local(next_local),
                ty: usize_ty,
            },
            span,
        );
        self.builder
            .terminate(span, TerminatorKind::Goto(condition_block));

        self.builder.start_block(exit_block);
        self.emit_cleanup_frame(loop_scope_index, CleanupReason::ScopeExit, span);
        self.pop_scope_metadata();
    }

    // A diverging source never produces an item. Keep an isolated body
    // with the contextual item type so its declarations are still checked.
    fn lower_unreachable_for(&mut self, expr: &ast::ForExpr, ty: TypeTerm) {
        self.builder.close_unreachable(expr.iter.span);
        self.builder.new_block(expr.body.span);
        let exit = self.builder.alloc_block(expr.span);
        self.push_scope();
        let place = self.new_temp(ty.clone(), expr.pattern.span).1;
        self.lower_for_body(expr, PlaceRef { place, ty }, exit, exit);
        self.pop_scope_metadata();
        self.builder.start_block(exit);
        self.builder.close_unreachable(expr.span);
    }

    fn lower_for_body(
        &mut self,
        expr: &ast::ForExpr,
        item: PlaceRef,
        break_block: BlockId,
        continue_block: BlockId,
    ) {
        self.loops.push(LoopTarget {
            break_block,
            continue_block,
            base_depth: self.scopes.len().saturating_sub(1),
        });
        self.bind_for_item(&expr.pattern, item);
        let void_ty = TypeTerm::Resolved(self.types.void());
        self.lower_block_contents(&expr.body, None, void_ty, CleanupReason::ScopeExit, false);
        self.loops.pop();
        if !self.builder.terminated {
            self.builder
                .terminate(expr.body.span, TerminatorKind::Goto(continue_block));
        }
    }

    fn bind_for_item(&mut self, pattern: &ast::Pattern, source: PlaceRef) {
        let (mode, source) = self.pattern_source(pattern, &source);
        if self.validate_binding_pattern_type(pattern, &source.ty) {
            return;
        }
        match self.scope.declare_pattern_bindings_as(
            pattern,
            ResolveMutability::Immutable,
            BindingKind::LoopItem,
        ) {
            Ok(declared) => {
                let bindings = crate::frontend::resolve::pattern_binding_names(pattern)
                    .iter()
                    .zip(declared)
                    .map(|(name, binding)| (name.name.clone(), binding.id))
                    .collect();
                self.lower_pattern(pattern, &source, mode, &bindings, None);
            }
            Err(diagnostic) => self.diagnostics.push(diagnostic),
        }
    }

    fn register_scope_local(&mut self, local: LocalId) {
        if let Some(frame) = self.scopes.last_mut() {
            frame.locals.push(local);
        }
    }

    fn lower_block_value(&mut self, block: &ast::Block, expected: TypeTerm) -> Value {
        if self.depth > self.max_depth {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                "lowering recursion depth exceeded",
                block.span,
            ));
            return self.dummy(block.span);
        }
        self.depth += 1;
        let result_local = self.new_temp(expected.clone(), block.span).0;
        let result_place = self.direct_place(result_local);
        let result_ty = self.lower_block_body(
            block,
            Some(result_place),
            expected,
            CleanupReason::ScopeExit,
            true,
        );
        self.depth -= 1;
        if self.is_never_term(&result_ty) {
            // A diverging block has no value; give its carrier the bottom type
            // instead of leaving the caller's expectation as its local type.
            if let Some(declaration) = self.builder.locals.get_mut(result_local) {
                declaration.ty = result_ty.clone();
            }
        }
        Value {
            operand: Operand::Local(result_local),
            ty: result_ty,
        }
    }

    fn lower_block_body(
        &mut self,
        block: &ast::Block,
        destination: Option<PlaceId>,
        destination_ty: TypeTerm,
        cleanup_reason: CleanupReason,
        use_cleanup_set: bool,
    ) -> TypeTerm {
        self.push_scope();
        let result = self.lower_block_contents(
            block,
            destination,
            destination_ty,
            cleanup_reason,
            use_cleanup_set,
        );
        self.pop_scope_metadata();
        result
    }

    fn lower_block_contents(
        &mut self,
        block: &ast::Block,
        destination: Option<PlaceId>,
        destination_ty: TypeTerm,
        cleanup_reason: CleanupReason,
        use_cleanup_set: bool,
    ) -> TypeTerm {
        let trailing = block.stmts.len().checked_sub(1).filter(|index| {
            matches!(
                block.stmts[*index].kind,
                StmtKind::Expr {
                    semicolon: false,
                    ..
                } | StmtKind::Block(_)
            )
        });

        for (index, statement) in block.stmts.iter().enumerate() {
            if Some(index) == trailing {
                continue;
            }
            self.builder.ensure_open(statement.span);
            self.lower_stmt(statement);
        }

        let mut result_ty = TypeTerm::Resolved(self.types.void());
        if let Some(index) = trailing {
            let statement = &block.stmts[index];
            let span = statement.span;
            let value = match &statement.kind {
                StmtKind::Expr { expr, .. } => {
                    self.builder.ensure_open(expr.span);
                    self.lower_expr(expr, destination_ty.clone())
                }
                StmtKind::Block(block) => self.lower_block_value(block, destination_ty.clone()),
                _ => return result_ty,
            };
            if !self.is_never_term(&value.ty) {
                self.inference.equalize(
                    value.ty.clone(),
                    destination_ty.clone(),
                    span,
                    ExpectedSource::Contextual,
                );
            }
            result_ty = value.ty.clone();
            if let Some(destination) = destination {
                let default_return = self
                    .builder
                    .place(destination)
                    .is_some_and(|place| place.is_direct() && place.base == self.return_local)
                    && self.is_unit_term(&value.ty);
                if !self.builder.terminated && !default_return {
                    let source = self.value_place(&value, span);
                    self.builder.emit_concrete(
                        span,
                        OperationKind::Move {
                            source,
                            destination,
                        },
                    );
                }
            }
        } else if self.builder.terminated {
            // A block whose last statement diverges (`return`, `break`,
            // `continue`, `abort`, or an equivalent tail) has the bottom type,
            // not void. A non-continuing arm must be ignored at value sinks.
            result_ty = TypeTerm::Resolved(self.types.never());
        } else {
            self.inference.equalize(
                destination_ty.clone(),
                TypeTerm::Resolved(self.types.void()),
                block.span,
                ExpectedSource::Branch,
            );
            if let Some(destination) = destination {
                if self
                    .builder
                    .place(destination)
                    .is_some_and(|place| place.base != self.return_local)
                {
                    match self.constants.unit() {
                        Ok(value) => {
                            self.builder.emit_concrete(
                                block.span,
                                OperationKind::Constant { value, destination },
                            );
                        }
                        Err(error) => self.internal(error.to_string(), block.span),
                    }
                }
            }
        }

        if !self.builder.terminated
            && self.is_concrete_never_expectation(&destination_ty)
            && !self.is_never_term(&result_ty)
        {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "a block expected to produce `never` must diverge",
                    block.span,
                )
                .with_note(
                    "a normal completion produces a value; use `abort()`, `return`, or another diverging expression",
                ),
            );
        }

        if !self.builder.terminated {
            if use_cleanup_set {
                self.emit_cleanup_scope(cleanup_reason, block.span);
            } else {
                let index = self.scopes.len().saturating_sub(1);
                self.emit_cleanup_frame(index, cleanup_reason, block.span);
            }
        }
        result_ty
    }

    // ------------------------------------------------------------------
    // Statements
    // ------------------------------------------------------------------

    fn lower_stmt(&mut self, statement: &ast::Stmt) {
        match &statement.kind {
            StmtKind::Let(let_stmt) => self.lower_let(let_stmt),
            StmtKind::Assign(assign) => self.lower_assign(assign),
            StmtKind::Drop(expression) => self.lower_drop(expression),
            StmtKind::Yield(expression) => {
                self.lower_yield(expression.as_ref(), statement.span);
            }
            StmtKind::Return(expression) => self.lower_return(expression.as_ref(), statement.span),
            StmtKind::Break => self.lower_break(statement.span),
            StmtKind::Continue => self.lower_continue(statement.span),
            StmtKind::Expr { expr, .. } => {
                let expected = self.fresh_var(expr.span, "expression statement");
                let value = self.lower_expr(expr, expected);
                self.inference.statement_result(value.ty, expr.span);
            }
            StmtKind::Block(block) => {
                let expected = self.fresh_var(block.span, "block statement");
                let value = self.lower_block_value(block, expected);
                self.inference.statement_result(value.ty, block.span);
            }
            StmtKind::Invalid => {}
        }
    }

    fn lower_let(&mut self, let_stmt: &ast::LetStmt) {
        let annotated = let_stmt.ty.as_ref().map(|ty| self.resolve_annotation(ty));
        let has_initializer = let_stmt.init.is_some();
        let init_ty = annotated
            .clone()
            .unwrap_or_else(|| self.fresh_var(let_stmt.span, "let initializer"));

        let initializer = if let Some(expression) = &let_stmt.init {
            let value = self.lower_expr(expression, init_ty.clone());
            if !self.is_never_term(&value.ty) {
                if let Some(annotated) = &annotated {
                    self.inference.equalize(
                        value.ty.clone(),
                        annotated.clone(),
                        expression.span,
                        ExpectedSource::Annotation,
                    );
                } else {
                    self.inference.equalize(
                        value.ty.clone(),
                        init_ty.clone(),
                        expression.span,
                        ExpectedSource::Annotation,
                    );
                }
            }
            Some(value)
        } else {
            None
        };

        match &let_stmt.pattern.kind {
            PatternKind::Binding {
                name,
                mutable,
                name_span,
            } => {
                if !*mutable && !has_initializer {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "an immutable binding cannot omit its initializer",
                            let_stmt.span,
                        )
                        .with_note(
                            "only a mutable binding with an explicit type can start vacant, as in `let @x: T;`",
                        ),
                    );
                }
                let mutability = let_mutability(*mutable, annotated.is_some(), has_initializer);
                let bindings = match self.scope.declare_let_pattern(
                    &let_stmt.pattern,
                    annotated.is_some(),
                    has_initializer,
                ) {
                    Ok(bindings) => bindings,
                    Err(diagnostic) => {
                        self.diagnostics.push(diagnostic);
                        if let Some(value) = initializer {
                            self.discard_value(value, let_stmt.span);
                        }
                        return;
                    }
                };
                let Some(binding) = bindings.first() else {
                    return;
                };
                let local_ty = annotated.clone().unwrap_or_else(|| {
                    initializer
                        .as_ref()
                        .map(|value| value.ty.clone())
                        .unwrap_or_else(|| init_ty.clone())
                });
                let scope = self.current_scope();
                let local = self.builder.alloc_local(LocalDecl::new(
                    local_ty.clone(),
                    SourceRef::new(*name_span),
                    scope,
                    LocalRole::Binding,
                    mir_mutability(mutability),
                ));
                self.bindings.insert(binding.id, local);
                self.known_local_ty.insert(local, local_ty.clone());
                if let Some(frame) = self.scopes.last_mut() {
                    frame.locals.push(local);
                }
                let _ = name;
                if let Some(value) = initializer {
                    if self.is_never_term(&value.ty) {
                        // The initializer diverges; the binding is unreachable
                        // and must not receive a Store from a never value.
                    } else {
                        self.inference.equalize(
                            value.ty.clone(),
                            local_ty,
                            let_stmt.span,
                            ExpectedSource::Annotation,
                        );
                        let retargeted = match value.operand {
                            Operand::Local(source) => self.retarget_construction(source, local),
                            Operand::Constant(_) => false,
                        };
                        if retargeted {
                            self.initialized.insert(local);
                        } else {
                            self.write_to_local(local, value, let_stmt.span);
                        }
                    }
                } else if annotated.is_none() {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "a let binding without an initializer requires an explicit type",
                        let_stmt.span,
                    ));
                }
            }
            PatternKind::Wildcard => {
                if let Some(value) = initializer {
                    if !self.is_never_term(&value.ty) {
                        self.discard_value(value, let_stmt.span);
                    }
                }
            }
            _ => {
                let Some(value) = initializer else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "a destructuring let binding requires an initializer",
                        let_stmt.span,
                    ));
                    return;
                };
                let source = if self.is_never_term(&value.ty) {
                    // Check the pattern and declare its locals on the unreachable
                    // continuation using the initializer's contextual shape.
                    self.builder.ensure_open(let_stmt.span);
                    PlaceRef {
                        place: self.new_temp(init_ty.clone(), let_stmt.span).1,
                        ty: init_ty,
                    }
                } else {
                    PlaceRef {
                        place: self.value_place(&value, let_stmt.span),
                        ty: value.ty.clone(),
                    }
                };
                let (mode, source) = self.pattern_source(&let_stmt.pattern, &source);
                if matches!(mode, PatternMode::ByRef(_)) {
                    if let Operand::Local(local) = value.operand {
                        if self.builder.local_role(local) == Some(LocalRole::Temporary) {
                            self.register_scope_local(local);
                            self.initialized.insert(local);
                        }
                    }
                }
                if self.validate_binding_pattern_type(&let_stmt.pattern, &source.ty) {
                    self.discard_value(value, let_stmt.span);
                    return;
                }
                if !is_irrefutable(&let_stmt.pattern, self.definitions) {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "let requires an irrefutable pattern that matches every possible value",
                        let_stmt.pattern.span,
                    ));
                    self.discard_value(value, let_stmt.span);
                    return;
                }
                let declared = match self.scope.declare_let_pattern(
                    &let_stmt.pattern,
                    annotated.is_some(),
                    has_initializer,
                ) {
                    Ok(bindings) => bindings,
                    Err(diagnostic) => {
                        self.diagnostics.push(diagnostic);
                        self.discard_value(value, let_stmt.span);
                        return;
                    }
                };
                let names = crate::frontend::resolve::pattern_binding_names(&let_stmt.pattern);
                let mut bindings = BTreeMap::new();
                for (name, binding) in names.iter().zip(declared.iter()) {
                    bindings.insert(name.name.clone(), binding.id);
                }
                self.lower_pattern(&let_stmt.pattern, &source, mode, &bindings, None);
                if self.is_never_term(&value.ty) {
                    self.inference
                        .bottom_default(source.ty, let_stmt.span, Vec::new());
                }
            }
        }
    }

    /// Delegate a compound update to the selected field. Use separate
    /// reborrows so the right-hand side can still access the parent.
    fn compound_field(&mut self, target: &PlaceRef, mode: RefMode, span: Span) -> Option<PlaceRef> {
        let place = self.builder.place(target.place)?;
        let [Projection::Dereference, fields @ ..] = place.projections.as_slice() else {
            return None;
        };
        // A partially moved member must use its original descriptor and
        // field path to prove that the update avoids the vacancy.
        if self.partially_dropped.contains(&place.base) {
            return None;
        }
        if (fields.is_empty() && !self.pending_field_projections.contains_key(&target.place))
            || !fields
                .iter()
                .all(|p| matches!(p, Projection::Field(_) | Projection::TupleField(_)))
            || !self.writes_through_reference(target.place)
            || self.temporary_place_base(target).is_some()
        {
            return None;
        }
        let reference = self.borrow_place(target.clone(), mode, span);
        let place = self.value_place(&reference, span);
        Some(self.deref_reference_place(PlaceRef {
            place,
            ty: reference.ty,
        }))
    }

    fn lower_assign(&mut self, assign: &ast::AssignStmt) {
        let Some(target) = self.lower_place(&assign.target) else {
            if self.builder.terminated {
                self.lower_unreachable_expr(&assign.value);
                return;
            }
            let place_like = matches!(
                &strip_parens(&assign.target).kind,
                ast::ExprKind::Path(_)
                    | ast::ExprKind::Unary(ast::UnaryExpr {
                        op: ast::UnaryOp::Deref,
                        ..
                    })
                    | ast::ExprKind::Field(_)
                    | ast::ExprKind::Index(_)
                    | ast::ExprKind::Slice(_)
            );
            if !place_like {
                self.unsupported("this assignment destination", assign.target.span);
            }
            let expected = self.fresh_var(assign.value.span, "assignment value");
            let _ = self.lower_expr(&assign.value, expected);
            return;
        };

        if self.reject_slice_value(&target, assign.target.span) {
            return;
        }
        if !self.check_mutation_allowed(&target, assign.span, "assign") {
            let expected = self.fresh_var(assign.value.span, "assignment value");
            let _ = self.lower_expr(&assign.value, expected);
            return;
        }
        if let Some(compound) = assign.op {
            let read = self.compound_field(&target, RefMode::Shared, assign.span);
            let current = self.read_place(
                read.as_ref().unwrap_or(&target).clone(),
                assign.span,
                ReadMode::Copy,
            );
            if let Some(field) = read {
                self.drop_temporary_place_base(&field, assign.span);
            }
            let rhs_entry = self.builder.current_terminator_point().block;
            let rhs = self.lower_expr(&assign.value, target.ty.clone());
            if self.is_never_term(&rhs.ty) {
                return;
            }
            self.record_saved_assignment(target.place, assign, rhs_entry);
            let Some(op) = compound_op(compound) else {
                return;
            };
            let result_ty = self.apply_binary_constraints(
                op,
                &current.ty,
                &rhs.ty,
                target.ty.clone(),
                assign.span,
            );
            let (local, destination) = self.new_temp(result_ty.clone(), assign.span);
            self.builder.emit_concrete(
                assign.span,
                OperationKind::Binary {
                    op,
                    left: current.operand,
                    right: rhs.operand,
                    destination,
                },
            );
            self.inference.equalize(
                result_ty,
                target.ty.clone(),
                assign.span,
                ExpectedSource::Operator,
            );
            let value = Value {
                operand: Operand::Local(local),
                ty: target.ty.clone(),
            };
            if let Some(field) = self.compound_field(&target, RefMode::Exclusive, assign.span) {
                self.write_to_place(field.clone(), value, assign.span);
                self.drop_temporary_place_base(&field, assign.span);
            } else {
                self.write_to_place(target.clone(), value, assign.span);
            }
        } else {
            self.check_indexed_place(target.place, assign.target.span);
            let rhs_entry = self.builder.current_terminator_point().block;
            let rhs = self.lower_expr(&assign.value, target.ty.clone());
            if self.is_never_term(&rhs.ty) {
                return;
            }
            self.record_saved_assignment(target.place, assign, rhs_entry);
            self.inference.equalize(
                rhs.ty.clone(),
                target.ty.clone(),
                assign.span,
                ExpectedSource::Annotation,
            );
            self.write_to_place(target.clone(), rhs, assign.span);
        }
        self.drop_temporary_place_base(&target, assign.span);
    }

    fn record_saved_assignment(
        &mut self,
        place: PlaceId,
        assign: &ast::AssignStmt,
        rhs_entry: BlockId,
    ) {
        if self.builder.place(place).is_some_and(|p| !p.is_direct())
            || self.pending_field_projections.contains_key(&place)
        {
            self.saved_assignments
                .push(crate::mir::draft::SavedAssignment {
                    body: self.builder.id,
                    place,
                    lhs: Some(assign.target.span),
                    rhs: assign.value.span,
                    rhs_entry,
                    rhs_exit: self.builder.current_terminator_point().block,
                });
        }
    }

    fn lower_drop(&mut self, expression: &ast::Expr) {
        let Some(place) = self.lower_place(expression) else {
            self.unsupported("this drop destination", expression.span);
            return;
        };
        if self.reject_slice_value(&place, expression.span) {
            return;
        }
        self.builder.emit_concrete(
            expression.span,
            OperationKind::Drop {
                target: place.place,
                reason: CleanupReason::ExplicitDrop,
            },
        );
        self.drop_temporary_place_base(&place, expression.span);
        // A pending named-field projection is inserted by finalization, so the
        // draft place still looks direct here. Do not treat dropping such a
        // field as dropping the whole base local.
        let pending = self
            .pending_field_projections
            .get(&place.place)
            .copied()
            .unwrap_or(0);
        let direct = pending == 0
            && self
                .builder
                .place(place.place)
                .map(Place::is_direct)
                .unwrap_or(false);
        if let Some(base) = self.builder.place(place.place).map(|place| place.base) {
            if direct {
                self.initialized.remove(&base);
            } else {
                self.partially_dropped.insert(base);
            }
        }
    }

    fn return_cleanup_skips(&mut self, value: &Value, _span: Span) -> BTreeSet<LocalId> {
        let mut skips = BTreeSet::new();
        if let TypeTerm::Resolved(ty) = self.inference.resolve_term(&value.ty) {
            if matches!(
                self.types.get(ty),
                Some(
                    TypeKind::Bool
                        | TypeKind::Void
                        | TypeKind::Never
                        | TypeKind::Integer(_)
                        | TypeKind::Float(_)
                )
            ) {
                return skips;
            }
        }
        let Operand::Local(start) = value.operand else {
            return skips;
        };
        let definitions = self.cleanup_sources();
        let mut stack = vec![start];
        let mut visited = BTreeSet::new();
        while let Some(local) = stack.pop() {
            if !visited.insert(local) {
                continue;
            }
            let void = TypeTerm::Resolved(self.types.void());
            let ty = self.binding_type(local).unwrap_or(void);
            let role = self.builder.local_role(local);
            if role == Some(LocalRole::Environment)
                || (role == Some(LocalRole::Parameter) && self.type_is_reference(&ty))
            {
                skips.insert(local);
            }
            if let Some(sources) = definitions.get(&local) {
                stack.extend(sources.iter().map(|(source, _)| *source));
            }
        }
        skips
    }

    fn lower_return(&mut self, expression: Option<&ast::Expr>, span: Span) {
        if self.builder.kind == BodyKind::Generator {
            // Generators complete without a payload. A value after `return`
            // is a source error, but it is still evaluated for recovery.
            if let Some(expression) = expression {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "generator return must be void",
                        expression.span,
                    )
                    .with_note("a generator has no completion payload; use `yield` for values"),
                );
                let expected = self.fresh_var(expression.span, "generator return operand");
                let _ = self.lower_expr(expression, expected);
            } else {
                self.inference
                    .generator_return(self.return_ty.clone(), span);
            }
            self.finish_generator(span);
            return;
        }

        let mut cleanup_skips = BTreeSet::new();
        if let Some(expression) = expression {
            let value = self.lower_expr(expression, self.return_ty.clone());
            if !self.is_never_term(&value.ty) {
                self.inference.return_value(
                    value.ty.clone(),
                    self.return_ty.clone(),
                    expression.span,
                );
                cleanup_skips.extend(self.return_cleanup_skips(&value, expression.span));
            }
            if !self.builder.terminated && !self.is_unit_term(&value.ty) {
                let source = self.value_place(&value, expression.span);
                let destination = self.direct_place(self.return_local);
                self.builder.emit_concrete(
                    expression.span,
                    OperationKind::Move {
                        source,
                        destination,
                    },
                );
            }
            if self.builder.terminated {
                // A `never` return expression already terminated the block.
                return;
            }
        } else {
            self.inference.return_bare(self.return_ty.clone(), span);
        }
        self.emit_cleanup_all_except(CleanupReason::Return, span, &cleanup_skips);
        self.builder.terminate(span, TerminatorKind::Return);
    }

    fn lower_break(&mut self, span: Span) {
        let Some(&target) = self.loops.last() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "`break` is not inside a loop",
                span,
            ));
            return;
        };
        for index in (target.base_depth..self.scopes.len()).rev() {
            self.emit_cleanup_frame(index, CleanupReason::Break, span);
        }
        self.builder
            .terminate(span, TerminatorKind::Goto(target.break_block));
    }

    fn lower_continue(&mut self, span: Span) {
        let Some(target) = self.loops.last().copied() else {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "`continue` is not inside a loop",
                span,
            ));
            return;
        };
        for index in (target.base_depth..self.scopes.len()).rev() {
            self.emit_cleanup_frame(index, CleanupReason::Continue, span);
        }
        self.builder
            .terminate(span, TerminatorKind::Goto(target.continue_block));
    }

    // ------------------------------------------------------------------
    // Types
    // ------------------------------------------------------------------

    fn resolve_annotation(&mut self, ty: &ast::Type) -> TypeTerm {
        match resolve_ast_type(self.types, self.definitions, &self.generic_scope, ty) {
            Ok(id) => {
                if let Some(error) = self.definitions.invalid_value_type(self.types, id, ty.span) {
                    self.diagnostics.push(error);
                }
                TypeTerm::from_type(id, self.types)
            }
            Err(errors) => {
                self.diagnostics.extend(errors);
                TypeTerm::Resolved(self.types.void())
            }
        }
    }

    fn is_unit_term(&mut self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Resolved(id) => {
                return matches!(self.types.get(id), Some(TypeKind::Void | TypeKind::Never))
            }
            TypeTerm::Var(var) if !self.inference.is_numeric_or_array_literal(var) => {}
            _ => return false,
        }
        let Some(id) = self.solved_type_id(term) else {
            return false;
        };
        matches!(
            self.types.get(id),
            Some(TypeKind::Void) | Some(TypeKind::Never)
        )
    }

    fn is_never_term(&mut self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Resolved(id) => return matches!(self.types.get(id), Some(TypeKind::Never)),
            TypeTerm::Var(var) if !self.inference.is_numeric_or_array_literal(var) => {}
            _ => return false,
        }
        let Some(id) = self.solved_type_id(term) else {
            return false;
        };
        matches!(self.types.get(id), Some(TypeKind::Never))
    }

    /// A source-level `never` expectation, before inference defaults fill in
    /// unconstrained variables. A match used as a value sink is not a `never`
    /// sink merely because its unconstrained result later defaults to `never`.
    fn is_concrete_never_expectation(&mut self, term: &TypeTerm) -> bool {
        match self.inference.resolve_term(term) {
            TypeTerm::Resolved(id) => matches!(self.types.get(id), Some(TypeKind::Never)),
            _ => false,
        }
    }

    /// Resolve a still-variable term against a solved snapshot.
    pub(crate) fn solved_type_id(&mut self, term: &TypeTerm) -> Option<crate::ids::TypeId> {
        let snapshot = self.inference.solved_snapshot(self.types);
        match snapshot.resolve_term(term) {
            TypeTerm::Resolved(id) => Some(id),
            _ => snapshot.materialize(term, self.types).ok(),
        }
    }

    pub(crate) fn expected_numeric(&self, term: &TypeTerm) -> Option<MirNumericType> {
        let TypeTerm::Resolved(id) = term else {
            return None;
        };
        match self.types.get(*id)? {
            TypeKind::Integer(kind) => Some(MirNumericType::Integer(*kind)),
            TypeKind::Float(kind) => Some(MirNumericType::Float(*kind)),
            _ => None,
        }
    }

    pub(crate) fn term_type_id(&mut self, term: &TypeTerm) -> Option<crate::ids::TypeId> {
        match term {
            TypeTerm::Resolved(id) => Some(*id),
            TypeTerm::Parameter(parameter) => Some(self.types.parameter(*parameter)),
            TypeTerm::Tuple(elements) => {
                let mut ids = Vec::with_capacity(elements.len());
                for element in elements {
                    ids.push(self.term_type_id(element)?);
                }
                Some(self.types.tuple(ids))
            }
            TypeTerm::InlineArray { element, length } => {
                let element = self.term_type_id(element)?;
                Some(self.types.inline_array(element, *length))
            }
            TypeTerm::Slice { element } => {
                let element = self.term_type_id(element)?;
                Some(self.types.slice(element))
            }
            TypeTerm::Reference { mode, target } => {
                let target = self.term_type_id(target)?;
                Some(self.types.reference(*mode, target))
            }
            TypeTerm::Nominal {
                definition,
                arguments,
            } => {
                let mut ids = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    ids.push(self.term_type_id(argument)?);
                }
                Some(self.types.nominal(*definition, ids))
            }
            TypeTerm::Function {
                parameters,
                vacancies,
                result,
            } => {
                let mut contracts = Vec::with_capacity(parameters.len());
                for (index, parameter) in parameters.iter().enumerate() {
                    let passing_type = self.term_type_id(parameter)?;
                    contracts.push(ParameterContract {
                        passing_type,
                        permits_vacancy_on_error: vacancies.get(index).copied().unwrap_or(false),
                    });
                }
                let result = self.term_type_id(result)?;
                Some(self.types.intern_function_shape(contracts, result))
            }
            TypeTerm::Closure {
                body,
                arguments,
                vacancies,
            } => {
                let mut ids = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    ids.push(self.term_type_id(argument)?);
                }
                Some(self.types.closure(*body, ids, vacancies.clone()))
            }
            TypeTerm::GeneratorFrame { body, arguments } => {
                let mut ids = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    ids.push(self.term_type_id(argument)?);
                }
                Some(self.types.generator_frame(*body, ids))
            }
            TypeTerm::Internal(internal) => Some(self.types.internal(*internal)),
            TypeTerm::Var(_) => None,
        }
    }
}

pub(super) fn substitute_term(
    term: TypeTerm,
    substitution: &BTreeMap<GenericParamId, TypeTerm>,
) -> TypeTerm {
    match term {
        TypeTerm::Parameter(parameter) => substitution
            .get(&parameter)
            .cloned()
            .unwrap_or(TypeTerm::Parameter(parameter)),
        TypeTerm::Var(variable) => TypeTerm::Var(variable),
        TypeTerm::Resolved(ty) => TypeTerm::Resolved(ty),
        TypeTerm::Internal(internal) => TypeTerm::Internal(internal),
        TypeTerm::Tuple(elements) => TypeTerm::Tuple(
            elements
                .into_iter()
                .map(|element| substitute_term(element, substitution))
                .collect(),
        ),
        TypeTerm::InlineArray { element, length } => TypeTerm::InlineArray {
            element: Box::new(substitute_term(*element, substitution)),
            length,
        },
        TypeTerm::Slice { element } => TypeTerm::Slice {
            element: Box::new(substitute_term(*element, substitution)),
        },
        TypeTerm::Reference { mode, target } => TypeTerm::Reference {
            mode,
            target: Box::new(substitute_term(*target, substitution)),
        },
        TypeTerm::Nominal {
            definition,
            arguments,
        } => TypeTerm::Nominal {
            definition,
            arguments: arguments
                .into_iter()
                .map(|argument| substitute_term(argument, substitution))
                .collect(),
        },
        TypeTerm::Function {
            parameters,
            vacancies,
            result,
        } => TypeTerm::Function {
            parameters: parameters
                .into_iter()
                .map(|parameter| substitute_term(parameter, substitution))
                .collect(),
            vacancies,
            result: Box::new(substitute_term(*result, substitution)),
        },
        TypeTerm::Closure {
            body,
            arguments,
            vacancies,
        } => TypeTerm::Closure {
            body,
            arguments: arguments
                .into_iter()
                .map(|argument| substitute_term(argument, substitution))
                .collect(),
            vacancies,
        },
        TypeTerm::GeneratorFrame { body, arguments } => TypeTerm::GeneratorFrame {
            body,
            arguments: arguments
                .into_iter()
                .map(|argument| substitute_term(argument, substitution))
                .collect(),
        },
    }
}

fn borrowed_array_span(expression: &ast::Expr) -> Option<Span> {
    match &strip_parens(expression).kind {
        ast::ExprKind::Unary(u)
            if u.op == ast::UnaryOp::Ref
                && matches!(strip_parens(&u.expr).kind, ast::ExprKind::Array(_)) =>
        {
            Some(u.expr.span)
        }
        _ => None,
    }
}

fn strip_parens(expression: &ast::Expr) -> &ast::Expr {
    match &expression.kind {
        ast::ExprKind::Paren(inner) => strip_parens(inner),
        _ => expression,
    }
}

// ---------------------------------------------------------------------------
// Small conversions
// ---------------------------------------------------------------------------

fn mir_mutability(mutability: ResolveMutability) -> BindingMutability {
    match mutability {
        ResolveMutability::Immutable => BindingMutability::Immutable,
        ResolveMutability::Mutable => BindingMutability::Mutable,
        ResolveMutability::VacantMutable => BindingMutability::VacantMutable,
    }
}

fn term_closure_body(ty: &TypeTerm, types: &TypeInterner) -> Option<crate::ids::BodyId> {
    match ty {
        TypeTerm::Closure { body, .. } => Some(*body),
        TypeTerm::Resolved(id) => match types.get(*id) {
            Some(TypeKind::Closure { body, .. }) => Some(*body),
            _ => None,
        },
        _ => None,
    }
}

fn range_bounds(expression: &ast::Expr) -> Option<(&ast::Expr, &ast::Expr)> {
    match &expression.kind {
        ast::ExprKind::Binary(binary) if binary.op == ast::BinOp::Range => {
            Some((&binary.lhs, &binary.rhs))
        }
        ast::ExprKind::Paren(inner) => range_bounds(inner),
        _ => None,
    }
}

fn binary_op(op: ast::BinOp) -> Option<crate::mir::BinaryOp> {
    match op {
        ast::BinOp::Mul => Some(crate::mir::BinaryOp::Mul),
        ast::BinOp::Div => Some(crate::mir::BinaryOp::Div),
        ast::BinOp::Rem => Some(crate::mir::BinaryOp::Remainder),
        ast::BinOp::Add => Some(crate::mir::BinaryOp::Add),
        ast::BinOp::Sub => Some(crate::mir::BinaryOp::Sub),
        ast::BinOp::Shl => Some(crate::mir::BinaryOp::Shl),
        ast::BinOp::Shr => Some(crate::mir::BinaryOp::Shr),
        ast::BinOp::BitAnd => Some(crate::mir::BinaryOp::BitAnd),
        ast::BinOp::BitXor => Some(crate::mir::BinaryOp::BitXor),
        ast::BinOp::BitOr => Some(crate::mir::BinaryOp::BitOr),
        ast::BinOp::Eq => Some(crate::mir::BinaryOp::Eq),
        ast::BinOp::Ne => Some(crate::mir::BinaryOp::Ne),
        ast::BinOp::Lt => Some(crate::mir::BinaryOp::Lt),
        ast::BinOp::Le => Some(crate::mir::BinaryOp::Le),
        ast::BinOp::Gt => Some(crate::mir::BinaryOp::Gt),
        ast::BinOp::Ge => Some(crate::mir::BinaryOp::Ge),
        ast::BinOp::Range | ast::BinOp::And | ast::BinOp::Or => None,
    }
}

fn compound_op(op: ast::CompoundOp) -> Option<crate::mir::BinaryOp> {
    match op {
        ast::CompoundOp::Add => Some(crate::mir::BinaryOp::Add),
        ast::CompoundOp::Sub => Some(crate::mir::BinaryOp::Sub),
        ast::CompoundOp::Mul => Some(crate::mir::BinaryOp::Mul),
        ast::CompoundOp::Div => Some(crate::mir::BinaryOp::Div),
        ast::CompoundOp::Rem => Some(crate::mir::BinaryOp::Remainder),
        ast::CompoundOp::BitAnd => Some(crate::mir::BinaryOp::BitAnd),
        ast::CompoundOp::BitOr => Some(crate::mir::BinaryOp::BitOr),
        ast::CompoundOp::BitXor => Some(crate::mir::BinaryOp::BitXor),
        ast::CompoundOp::Shl => Some(crate::mir::BinaryOp::Shl),
        ast::CompoundOp::Shr => Some(crate::mir::BinaryOp::Shr),
    }
}

fn mir_numeric(primitive: PrimitiveType) -> MirNumericType {
    match primitive {
        PrimitiveType::I8 => MirNumericType::Integer(IntType::I8),
        PrimitiveType::I16 => MirNumericType::Integer(IntType::I16),
        PrimitiveType::I32 => MirNumericType::Integer(IntType::I32),
        PrimitiveType::I64 => MirNumericType::Integer(IntType::I64),
        PrimitiveType::U8 => MirNumericType::Integer(IntType::U8),
        PrimitiveType::U16 => MirNumericType::Integer(IntType::U16),
        PrimitiveType::U32 => MirNumericType::Integer(IntType::U32),
        PrimitiveType::U64 => MirNumericType::Integer(IntType::U64),
        PrimitiveType::Usize => MirNumericType::Integer(IntType::Usize),
        PrimitiveType::F32 => MirNumericType::Float(FloatType::F32),
        PrimitiveType::F64 => MirNumericType::Float(FloatType::F64),
        PrimitiveType::Bool | PrimitiveType::Void | PrimitiveType::Never => {
            MirNumericType::Integer(IntType::I64)
        }
    }
}

fn integer_bits(kind: IntType, negative: bool, magnitude: u128) -> u128 {
    let width = match kind {
        IntType::I8 | IntType::U8 => 8,
        IntType::I16 | IntType::U16 => 16,
        IntType::I32 | IntType::U32 => 32,
        IntType::I64 | IntType::U64 | IntType::Usize => 64,
    };
    let mask = if width >= 128 {
        u128::MAX
    } else {
        (1_u128 << width) - 1
    };
    let magnitude = magnitude & mask;
    if negative {
        0_u128.wrapping_sub(magnitude) & mask
    } else {
        magnitude
    }
}

fn sanitize_diagnostics(
    diagnostics: &mut [Diagnostic],
    types: &TypeInterner,
    definitions: &Definitions,
) {
    for diagnostic in diagnostics {
        diagnostic.message = sanitize_type_text(&diagnostic.message, types, definitions);
        for note in &mut diagnostic.notes {
            *note = sanitize_type_text(note, types, definitions);
        }
        for related in &mut diagnostic.related {
            related.label = sanitize_type_text(&related.label, types, definitions);
        }
    }
}

fn sanitize_type_text(input: &str, types: &TypeInterner, definitions: &Definitions) -> String {
    let mut output = String::with_capacity(input.len());
    let mut index = 0;
    while index < input.len() {
        let rest = &input[index..];
        if let Some((raw, end)) = parse_id_after(rest, "GenericParamId(") {
            let parameter = crate::ids::GenericParamId::from_u32(raw);
            output.push_str(
                definitions
                    .generic_name(parameter)
                    .unwrap_or("generic type"),
            );
            index += end;
            continue;
        }
        if rest.starts_with("TypeVarId(") {
            if let Some((_, end)) = parse_id_after(rest, "TypeVarId(") {
                output.push('_');
                index += end;
                continue;
            }
        }
        if rest.starts_with("TypeDefId(") {
            if let Some((raw, end)) = parse_id_after(rest, "TypeDefId(") {
                let id = crate::ids::TypeDefId::from_u32(raw);
                let name = definitions.type_name(id).unwrap_or("unknown").to_owned();
                output.push_str(&name);
                index += end;
                if input[index..].starts_with('<') {
                    if let Some((inner, consumed)) = take_angle_group(&input[index..]) {
                        let inner = sanitize_type_text(inner, types, definitions);
                        if !inner.trim().is_empty() {
                            output.push('<');
                            output.push_str(&inner);
                            output.push('>');
                        }
                        index += consumed;
                    }
                }
                continue;
            }
        }
        if rest.starts_with("TypeId(") {
            if let Some((raw, end)) = parse_id_after(rest, "TypeId(") {
                let id = crate::ids::TypeId::from_u32(raw);
                output.push_str(&types.describe(id, definitions, |name| name));
                index += end;
                continue;
            }
        }
        let ch = rest.chars().next().unwrap();
        output.push(ch);
        index += ch.len_utf8();
    }
    output
}

fn parse_id_after(input: &str, prefix: &str) -> Option<(u32, usize)> {
    let digits = input.strip_prefix(prefix)?;
    let close = digits.find(')')?;
    let raw = digits[..close].parse::<u32>().ok()?;
    Some((raw, prefix.len() + close + 1))
}

fn take_angle_group(input: &str) -> Option<(&str, usize)> {
    let bytes = input.as_bytes();
    if bytes.first() != Some(&b'<') {
        return None;
    }
    let mut depth = 0usize;
    for (position, byte) in bytes.iter().enumerate() {
        match byte {
            b'<' => depth += 1,
            b'>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some((&input[1..position], position + 1));
                }
            }
            _ => {}
        }
    }
    None
}
