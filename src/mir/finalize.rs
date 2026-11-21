//! Finalization of draft MIR into typed MIR.
//!
//! Finalization consumes a [`DraftProgram`], materializes every draft type
//! term through the solved inference substitution, and rewrites the compact
//! unresolved requests into concrete [`OperationKind`] values. Lowering never
//! retains an AST, so this phase works only from IDs, spans, and solved types.
//!
//! A request whose result type is still an unbound inference variable is
//! rejected with a diagnostic rather than being given a fabricated type. An
//! implicit read of a non-copyable place is likewise rejected; the source must
//! use `move` explicitly.
//!
//! Finalization also inserts the storage-liveness and void-return
//! initialization operations that typed bodies need before analysis
//! and execution. It clears a reused temporary destination immediately before a
//! write so loop iterations observe vacant storage. These inserted operations
//! are concrete and deterministic.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;

use super::draft::BodyRequests;
use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode, TypeCode};
use crate::ids::{BodyId, LocalId, PlaceId, ProgramPoint, TypeId, TypeVarId};
use crate::types::definitions::Definitions;
use crate::types::infer::{InferenceResult, TypeTerm};
use crate::types::interner::TypeInterner;
use crate::types::{ParameterContract, TypeKind};

use super::body::{
    build_cleanup_sets, AggregateKind, BasicBlock, Body, BodyKind, CleanupSetTable, LocalDecl,
    Operation, OperationKind, SignatureTable, Terminator, TerminatorKind, TypedBody,
};
use super::draft::{DraftBody, DraftOpKind, DraftProgram, UnresolvedOp};
use super::frames::{FrameLayout, FrameLayouts, FrameSlot, FrameState};
use super::place::{Place, Projection};
use super::verify::VerifyContext;
use super::{Constant, ConstantPool};

/// Structural classification for each finalization diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagnosticOrigin {
    /// A real source-level rejection.
    Source,
    /// A placeholder produced while recovering from an unresolved request or
    /// type substitution. These are tracked separately from source errors.
    Recovery,
    /// A synthesized internal invariant report (including verification).
    Internal,
}

/// One unresolved request or synthesized void substitution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoverySite {
    /// Source location of the recovered construct.
    pub span: crate::ids::Span,
    /// Inference variable that remained unbound, when one is involved.
    pub variable: Option<TypeVarId>,
    /// Human-readable structural detail for downstream prioritization.
    pub detail: String,
}

/// Structured record of recovery actions. These are never silently dropped,
/// even when a duplicate source diagnostic is suppressed.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RecoveryReport {
    /// Unresolved requests that could not be rewritten.
    pub unresolved_requests: Vec<RecoverySite>,
    /// Type positions that were replaced with `void` while recovering.
    pub void_substitutions: Vec<RecoverySite>,
}

impl RecoveryReport {
    /// True when no recovered request or synthesized type was recorded.
    pub fn is_empty(&self) -> bool {
        self.unresolved_requests.is_empty() && self.void_substitutions.is_empty()
    }
}

/// Whether structural MIR verification ran for a finalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerificationStatus {
    /// Verification ran and its diagnostics were appended.
    Ran,
    /// Verification was skipped because every diagnostic was explicit recovery.
    SkippedRecoveryOnly,
}

/// The result of finalizing one draft program.
#[derive(Debug, Clone)]
pub struct FinalizeOutput {
    /// Fully typed bodies in source declaration order.
    pub bodies: Vec<TypedBody>,
    /// The signature table owned by the finalized program.
    pub signatures: SignatureTable,
    /// The constant pool, including the unit constants added for void returns.
    pub constants: ConstantPool,
    /// Prepared frame layouts keyed by generator body.
    pub frame_layouts: FrameLayouts,
    /// Explicit cleanup sets derived from scopes and frame states.
    pub cleanup_sets: CleanupSetTable,
    /// Finalization and verification diagnostics. Any entry means rejection.
    pub diagnostics: Vec<Diagnostic>,
    /// One structural origin per diagnostic, in the same order.
    pub diagnostic_origins: Vec<DiagnosticOrigin>,
    /// Unresolved requests and void substitutions recorded during recovery.
    pub recovery: RecoveryReport,
    /// Whether verification ran or was skipped as recovery-only.
    pub verification: VerificationStatus,
}

#[derive(Debug, Clone, Default)]
struct DiagnosticRecorder {
    items: Vec<Diagnostic>,
    origins: Vec<DiagnosticOrigin>,
}

impl Deref for DiagnosticRecorder {
    type Target = Vec<Diagnostic>;

    fn deref(&self) -> &Self::Target {
        &self.items
    }
}

impl DiagnosticRecorder {
    fn push(&mut self, diagnostic: Diagnostic) {
        let origin = match diagnostic.code {
            DiagnosticCode::Internal(_) => DiagnosticOrigin::Internal,
            _ => DiagnosticOrigin::Source,
        };
        self.items.push(diagnostic);
        self.origins.push(origin);
    }

    fn push_recovery(&mut self, diagnostic: Diagnostic) {
        self.items.push(diagnostic);
        self.origins.push(DiagnosticOrigin::Recovery);
    }

    fn extend_internal(&mut self, diagnostics: Vec<Diagnostic>) {
        for diagnostic in diagnostics {
            self.items.push(diagnostic);
            self.origins.push(DiagnosticOrigin::Internal);
        }
    }

    fn all_recovery(&self) -> bool {
        !self.items.is_empty()
            && self
                .origins
                .iter()
                .all(|origin| *origin == DiagnosticOrigin::Recovery)
    }

    fn into_parts(self) -> (Vec<Diagnostic>, Vec<DiagnosticOrigin>) {
        (self.items, self.origins)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MaterializeError {
    Unbound(TypeVarId),
}

/// Consume a draft program and produce typed bodies with no unresolved requests.
pub fn finalize_program(
    draft: DraftProgram,
    types: &mut TypeInterner,
    definitions: &Definitions,
) -> FinalizeOutput {
    let DraftProgram {
        bodies,
        body_of,
        saved_assignments,
        signatures,
        mut constants,
        requests,
        ..
    } = draft;

    let request_map: BTreeMap<_, BodyRequests> = requests
        .into_iter()
        .map(|requests| (requests.body, requests))
        .collect();

    let mut diagnostics = DiagnosticRecorder::default();
    let mut recovery = RecoveryReport::default();
    let mut typed_bodies = Vec::with_capacity(bodies.len());
    let foreign_bodies: BTreeSet<_> = definitions
        .values()
        .filter(|f| f.foreign_symbol.is_some())
        .filter_map(|f| body_of.get(&f.def_id).copied())
        .collect();

    for body in bodies {
        let id = body.id;
        let finalized = finalize_body(
            body,
            request_map.get(&id),
            types,
            definitions,
            &mut constants,
            &mut diagnostics,
            &mut recovery,
        );
        check_ffi_intrinsics(
            &finalized,
            foreign_bodies.contains(&id),
            definitions,
            types,
            &mut diagnostics,
        );
        typed_bodies.push(finalized);
    }

    repair_mismatched_stores(&mut typed_bodies, types, &diagnostics);
    if diagnostics.is_empty() {
        for diagnostic in
            super::saved_place::check(&saved_assignments, &typed_bodies, definitions, types)
        {
            diagnostics.push(diagnostic);
        }
    }

    let frame_layouts = build_frame_layouts(&typed_bodies, &request_map);
    let cleanup_sets = build_cleanup_sets(typed_bodies.iter(), &frame_layouts);

    // Verification asserts internal MIR invariants. It is skipped only when
    // every rejection is an explicit recovery placeholder; a real source error
    // must not hide an invariant violation reported alongside it.
    let verification = if diagnostics.items.is_empty() || !diagnostics.all_recovery() {
        let issues = VerifyContext::new(&signatures)
            .with_types(types)
            .with_definitions(definitions)
            .with_constants(&constants)
            .with_frames(&frame_layouts)
            .with_cleanup_sets(&cleanup_sets)
            .verify_bodies(typed_bodies.iter());
        diagnostics.extend_internal(issues);
        VerificationStatus::Ran
    } else {
        VerificationStatus::SkippedRecoveryOnly
    };

    let (diagnostics, diagnostic_origins) = diagnostics.into_parts();
    FinalizeOutput {
        bodies: typed_bodies,
        signatures,
        constants,
        frame_layouts,
        cleanup_sets,
        diagnostics,
        diagnostic_origins,
        recovery,
        verification,
    }
}

fn check_ffi_intrinsics(
    body: &TypedBody,
    model: bool,
    definitions: &Definitions,
    types: &TypeInterner,
    diagnostics: &mut DiagnosticRecorder,
) {
    use crate::mir::CallTarget;
    use crate::types::ffi::ForeignValue;
    use crate::types::prelude::IntrinsicKind;
    for (_, block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target: CallTarget::Intrinsic(id),
            type_arguments,
            ..
        } = &block.terminator.kind
        else {
            continue;
        };
        let kind = definitions.intrinsic(*id).map(|def| def.intrinsic_kind);
        if !matches!(
            kind,
            Some(IntrinsicKind::ModelUnknown | IntrinsicKind::FfiIsNull)
        ) {
            continue;
        }
        let ty = type_arguments
            .first()
            .and_then(|ty| ForeignValue::from_type(*ty, types, definitions));
        let message = match kind {
            Some(IntrinsicKind::ModelUnknown) if !model => {
                "model_unknown is only available in the model of an extern function"
            }
            Some(IntrinsicKind::ModelUnknown) if ty.is_none() => {
                "model_unknown requires a scalar or an opaque C handle"
            }
            Some(IntrinsicKind::FfiIsNull) if ty != Some(ForeignValue::Handle) => {
                "ffi_is_null requires an opaque C handle"
            }
            _ => continue,
        };
        diagnostics.push(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            message,
            block.terminator.source.primary,
        ));
    }
}

/// Build a frame layout for every generator body from its typed locals and the
/// states recorded during lowering. Every local is a frame slot; no liveness
/// optimization removes a slot.
fn build_frame_layouts(
    bodies: &[TypedBody],
    requests: &BTreeMap<BodyId, BodyRequests>,
) -> FrameLayouts {
    let mut layouts = FrameLayouts::new();
    for body in bodies {
        if body.kind != BodyKind::Generator {
            continue;
        }
        let Some(generator) = requests
            .get(&body.id)
            .and_then(|requests| requests.generator.as_ref())
        else {
            continue;
        };
        let slots = body
            .iter_locals()
            .map(|(local, declaration)| FrameSlot::new(local, declaration.ty))
            .collect();
        let states = generator
            .states
            .iter()
            .map(|state| {
                FrameState::new(
                    state.resume_block,
                    state.active_scopes.clone(),
                    state.cleanup_set,
                )
            })
            .collect();
        layouts.insert(
            body.id,
            FrameLayout {
                generator: body.id,
                slots,
                states,
                constructor_entry: generator.constructor_entry,
                completed_state: generator.completed_state,
            },
        );
    }
    layouts
}

fn finalize_body(
    body: DraftBody,
    requests: Option<&BodyRequests>,
    types: &mut TypeInterner,
    definitions: &Definitions,
    constants: &mut ConstantPool,
    diagnostics: &mut DiagnosticRecorder,
    recovery: &mut RecoveryReport,
) -> TypedBody {
    let Body {
        id,
        signature,
        kind,
        locals,
        mut places,
        blocks,
        scopes,
        entry,
        return_local,
    } = body;

    let inference_failed = requests.is_some_and(|requests| !requests.inference.is_ok());

    let mut typed_locals = match locals.iter().next() {
        Some((first, _)) => {
            crate::support::Arena::with_counter(crate::ids::IdCounter::with_start(first.raw_u64()))
        }
        None => crate::support::Arena::new(),
    };
    for (_local_id, declaration) in locals.iter() {
        let ty = match materialize(
            &declaration.ty,
            requests.map(|requests| requests.inference.as_ref()),
            types,
        ) {
            Ok(ty) => ty,
            Err(MaterializeError::Unbound(variable)) => {
                recovery.void_substitutions.push(RecoverySite {
                    span: declaration.source.primary,
                    variable: Some(variable),
                    detail: "local type substituted with void".to_owned(),
                });
                if !inference_failed {
                    diagnostics.push_recovery(unresolved_type_diagnostic(
                        declaration.source.primary,
                        variable,
                    ));
                }
                types.void()
            }
        };
        let declaration = LocalDecl::new(
            ty,
            declaration.source,
            declaration.scope,
            declaration.role,
            declaration.binding_mutability,
        );
        if let Err(error) = typed_locals.alloc(declaration) {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation),
                error.to_string(),
                crate::ids::Span::synthetic(),
            ));
        }
    }

    let mut typed_blocks = match blocks.iter().next() {
        Some((first, _)) => {
            crate::support::Arena::with_counter(crate::ids::IdCounter::with_start(first.raw_u64()))
        }
        None => crate::support::Arena::new(),
    };
    for (block_id, block) in blocks.iter() {
        let draft_terminator_point = ProgramPoint::terminator(
            block_id,
            u32::try_from(block.operations.len()).unwrap_or(u32::MAX),
        );
        let mut operations = Vec::with_capacity(block.operations.len());
        for (index, operation) in block.operations.iter().enumerate() {
            let operation_index = u32::try_from(index).unwrap_or(u32::MAX);
            let point = ProgramPoint::new(block_id, operation_index);
            match &operation.kind {
                DraftOpKind::Concrete(kind) => {
                    operations.push(Operation::new(operation.source, kind.clone()));
                }
                DraftOpKind::Unresolved(request) => {
                    resolve_request(
                        request,
                        requests,
                        point,
                        operation.source,
                        &mut places,
                        types,
                        definitions,
                        constants,
                        &mut operations,
                        diagnostics,
                        recovery,
                        inference_failed,
                    );
                }
            }
        }

        let operations = insert_overwrite_clears(operations, &places);
        let terminator = finalize_terminator(
            block.terminator.clone(),
            requests,
            draft_terminator_point,
            types,
            definitions,
            diagnostics,
            recovery,
            inference_failed,
        );
        let block = BasicBlock::with_operations(operations, terminator);
        if let Err(error) = typed_blocks.alloc(block) {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation),
                error.to_string(),
                crate::ids::Span::synthetic(),
            ));
        }
    }

    // A lexical binding needs a cleanup root even if no expression reads it.
    let direct: std::collections::BTreeSet<_> = places
        .iter()
        .filter_map(|(_, place)| place.is_direct().then_some(place.base))
        .collect();
    for (local, _) in typed_locals
        .iter()
        .filter(|(local, _)| !direct.contains(local))
    {
        if let Err(error) = places.alloc(Place::direct(local)) {
            diagnostics.push(Diagnostic::new(
                DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation),
                error.to_string(),
                crate::ids::Span::synthetic(),
            ));
        }
    }
    let mut typed = TypedBody {
        id,
        signature,
        kind,
        locals: typed_locals,
        places,
        blocks: typed_blocks,
        scopes,
        entry,
        return_local,
    };

    insert_liveness_and_void_return(&mut typed, types, constants, diagnostics);
    typed
}

#[allow(clippy::too_many_arguments)]
fn resolve_request(
    request: &UnresolvedOp,
    requests: Option<&BodyRequests>,
    point: ProgramPoint,
    source: crate::ids::SourceRef,
    places: &mut crate::support::Arena<PlaceId, Place>,
    types: &mut TypeInterner,
    definitions: &Definitions,
    constants: &mut ConstantPool,
    operations: &mut Vec<Operation>,
    diagnostics: &mut DiagnosticRecorder,
    recovery: &mut RecoveryReport,
    suppress_unresolved: bool,
) {
    let resolved = requests.and_then(|requests| {
        requests
            .request_at(point)
            .and_then(|key| requests.resolved(key))
    });

    match request {
        UnresolvedOp::ReadPlace {
            place,
            destination,
            result_ty,
        } => {
            let (ty, mode) = match resolved {
                Some(crate::types::ResolvedRequest::ReadPlace {
                    place: ty, mode, ..
                }) => (Ok(*ty), *mode),
                _ => (
                    materialize(
                        result_ty,
                        requests.map(|requests| requests.inference.as_ref()),
                        types,
                    ),
                    crate::types::ReadMode::Copy,
                ),
            };

            let ty = match ty {
                Ok(ty) => ty,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };

            let copyable = crate::types::properties::is_copyable_shape(definitions, types, ty);
            if mode == crate::types::ReadMode::Copy && !copyable {
                diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "move required for noncopyable place",
                        source.primary,
                    )
                    .with_note(
                        "an implicit read may only copy a copyable shape; use `move` explicitly",
                    ),
                );
                return;
            }

            let copy = match mode {
                crate::types::ReadMode::Copy => true,
                crate::types::ReadMode::Move => false,
            };
            let kind = if copy {
                OperationKind::Copy {
                    source: *place,
                    destination: *destination,
                }
            } else {
                OperationKind::Move {
                    source: *place,
                    destination: *destination,
                }
            };
            operations.push(Operation::new(source, kind));
        }
        UnresolvedOp::PlaceProjection {
            base,
            index,
            field,
            base_ty,
            ..
        } => {
            let field_id = match resolved {
                Some(crate::types::ResolvedRequest::SelectField { field, .. }) => Some(*field),
                _ => {
                    match materialize(
                        base_ty,
                        requests.map(|requests| requests.inference.as_ref()),
                        types,
                    ) {
                        Ok(ty) => match types.get(ty) {
                            Some(TypeKind::Nominal { definition, .. }) => definitions
                                .type_def(*definition)
                                .and_then(|definition| definition.field_by_symbol(*field))
                                .map(|field| field.id),
                            _ => None,
                        },
                        Err(MaterializeError::Unbound(variable)) => {
                            recovery.unresolved_requests.push(RecoverySite {
                                span: source.primary,
                                variable: Some(variable),
                                detail: "unresolved request".to_owned(),
                            });
                            if !suppress_unresolved {
                                diagnostics.push_recovery(unresolved_type_diagnostic(
                                    source.primary,
                                    variable,
                                ));
                            }
                            return;
                        }
                    }
                }
            };

            let Some(field_id) = field_id else {
                diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        "cannot resolve projected field",
                        source.primary,
                    )
                    .with_note("the base type or field name did not resolve to a record field"),
                );
                return;
            };

            if let Some(place) = places.get_mut(*base) {
                let position = *index as usize;
                if position <= place.projections.len() {
                    place
                        .projections
                        .insert(position, Projection::Field(field_id));
                } else {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Internal(InternalCode::InvariantViolation),
                        "field projection index is outside the base place path",
                        source.primary,
                    ));
                }
            } else {
                diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "field projection base place is not declared",
                    source.primary,
                ));
            }
            // The request itself has no runtime effect; the rewritten place path
            // carries the projection.
        }
        UnresolvedOp::ArrayLiteral {
            element_ty,
            length,
            fields,
            destination,
            result_ty,
        } => {
            let inference = requests.map(|requests| requests.inference.as_ref());
            let ty = match materialize(result_ty, inference, types) {
                Ok(ty) => ty,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };
            let element = match materialize(element_ty, inference, types) {
                Ok(element) => element,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };
            match types.get(ty) {
                Some(TypeKind::InlineArray {
                    element: result_element,
                    length: result_length,
                }) => {
                    if *result_length != *length as u64 {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "array literal length does not match the inline array type",
                            source.primary,
                        ));
                        return;
                    }
                    if *result_element != element {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "array literal element type does not match the inline array type",
                            source.primary,
                        ));
                        return;
                    }
                    operations.push(Operation::new(
                        source,
                        OperationKind::Construct {
                            kind: AggregateKind::InlineArray {
                                element: *result_element,
                                length: *result_length,
                            },
                            fields: fields.clone(),
                            destination: *destination,
                        },
                    ));
                }
                Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }) if definitions
                    .prelude_type_ids()
                    .is_some_and(|ids| ids.array == *definition) =>
                {
                    let Some(result_element) = arguments.first().copied() else {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "owned array literal is missing its element type",
                            source.primary,
                        ));
                        return;
                    };
                    if result_element != element {
                        diagnostics.push(Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "array literal element type does not match the owned array type",
                            source.primary,
                        ));
                        return;
                    }
                    operations.push(Operation::new(
                        source,
                        OperationKind::Construct {
                            kind: AggregateKind::Array {
                                element: result_element,
                            },
                            fields: fields.clone(),
                            destination: *destination,
                        },
                    ));
                }
                _ => diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "array literal result is not an array type",
                    source.primary,
                )),
            }
        }
        UnresolvedOp::TupleConstruct {
            elements,
            fields,
            destination,
            ..
        } => {
            let mut element_types = Vec::with_capacity(elements.len());
            for element in elements {
                match materialize(
                    element,
                    requests.map(|requests| requests.inference.as_ref()),
                    types,
                ) {
                    Ok(ty) => element_types.push(ty),
                    Err(MaterializeError::Unbound(variable)) => {
                        recovery.unresolved_requests.push(RecoverySite {
                            span: source.primary,
                            variable: Some(variable),
                            detail: "unresolved request".to_owned(),
                        });
                        if !suppress_unresolved {
                            diagnostics.push_recovery(unresolved_type_diagnostic(
                                source.primary,
                                variable,
                            ));
                        }
                        return;
                    }
                }
            }
            operations.push(Operation::new(
                source,
                OperationKind::Construct {
                    kind: AggregateKind::Tuple(element_types),
                    fields: fields.clone(),
                    destination: *destination,
                },
            ));
        }
        UnresolvedOp::RangeStep {
            destination,
            result_ty,
        } => {
            let ty = match materialize(
                result_ty,
                requests.map(|requests| requests.inference.as_ref()),
                types,
            ) {
                Ok(ty) => ty,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };
            if !matches!(types.get(ty), Some(TypeKind::Integer(_))) {
                if !suppress_unresolved {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "range loop bounds must have an integer type",
                        source.primary,
                    ));
                }
                return;
            }
            match constants.int(ty, 1) {
                Ok(value) => operations.push(Operation::new(
                    source,
                    OperationKind::Constant {
                        value,
                        destination: *destination,
                    },
                )),
                Err(error) => diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    source.primary,
                )),
            }
        }
        UnresolvedOp::IntegerLiteral {
            negative,
            magnitude,
            destination,
            result_ty,
        } => {
            let ty = match materialize(
                result_ty,
                requests.map(|requests| requests.inference.as_ref()),
                types,
            ) {
                Ok(ty) => ty,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };
            let Some(TypeKind::Integer(kind)) = types.get(ty) else {
                if !suppress_unresolved {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "an integer literal requires an integer type",
                        source.primary,
                    ));
                }
                return;
            };
            let bits = integer_literal_bits(*kind, *negative, *magnitude);
            match constants.int(ty, bits) {
                Ok(value) => operations.push(Operation::new(
                    source,
                    OperationKind::Constant {
                        value,
                        destination: *destination,
                    },
                )),
                Err(error) => diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    source.primary,
                )),
            }
        }
        UnresolvedOp::FloatLiteral {
            value_bits,
            destination,
            result_ty,
        } => {
            let ty = match materialize(
                result_ty,
                requests.map(|requests| requests.inference.as_ref()),
                types,
            ) {
                Ok(ty) => ty,
                Err(MaterializeError::Unbound(variable)) => {
                    recovery.unresolved_requests.push(RecoverySite {
                        span: source.primary,
                        variable: Some(variable),
                        detail: "unresolved request".to_owned(),
                    });
                    if !suppress_unresolved {
                        diagnostics
                            .push_recovery(unresolved_type_diagnostic(source.primary, variable));
                    }
                    return;
                }
            };
            let Some(TypeKind::Float(kind)) = types.get(ty) else {
                if !suppress_unresolved {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "a floating literal requires a floating type",
                        source.primary,
                    ));
                }
                return;
            };
            let constant = match kind {
                crate::types::FloatType::F32 => {
                    Constant::Float32Bits((f64::from_bits(*value_bits) as f32).to_bits())
                }
                crate::types::FloatType::F64 => Constant::Float64Bits(*value_bits),
            };
            match constants.alloc(constant) {
                Ok(value) => operations.push(Operation::new(
                    source,
                    OperationKind::Constant {
                        value,
                        destination: *destination,
                    },
                )),
                Err(error) => diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    format!("{error}"),
                    source.primary,
                )),
            }
        }
    }
}

fn integer_literal_bits(kind: crate::types::IntType, negative: bool, magnitude: u128) -> u128 {
    let width = match kind {
        crate::types::IntType::I8 | crate::types::IntType::U8 => 8,
        crate::types::IntType::I16 | crate::types::IntType::U16 => 16,
        crate::types::IntType::I32 | crate::types::IntType::U32 => 32,
        crate::types::IntType::I64 | crate::types::IntType::U64 | crate::types::IntType::Usize => {
            64
        }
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

fn finalize_terminator(
    mut terminator: Terminator,
    requests: Option<&BodyRequests>,
    draft_point: ProgramPoint,
    types: &mut TypeInterner,
    definitions: &Definitions,
    diagnostics: &mut DiagnosticRecorder,
    recovery: &mut RecoveryReport,
    suppress_unresolved: bool,
) -> Terminator {
    let TerminatorKind::Call { type_arguments, .. } = &mut terminator.kind else {
        return terminator;
    };
    if type_arguments.is_empty() {
        return terminator;
    }

    let inference = requests.map(|requests| requests.inference.as_ref());
    let Some(terms) = requests.and_then(|requests| requests.call_type_args.get(&draft_point))
    else {
        let arity = type_arguments.len();
        diagnostics.push(Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            "call type arguments were not recorded during lowering",
            terminator.source.primary,
        ));
        for _ in 0..arity {
            recovery.void_substitutions.push(RecoverySite {
                span: terminator.source.primary,
                variable: None,
                detail: "call type argument substituted with void".to_owned(),
            });
        }
        *type_arguments = vec![types.void(); arity];
        return terminator;
    };

    let mut resolved = Vec::with_capacity(terms.len());
    for term in terms {
        match materialize(term, inference, types) {
            Ok(ty) => {
                if let Some(error) =
                    definitions.invalid_value_type(types, ty, terminator.source.primary)
                {
                    diagnostics.push(error);
                }
                resolved.push(ty);
            }
            Err(MaterializeError::Unbound(variable)) => {
                recovery.void_substitutions.push(RecoverySite {
                    span: terminator.source.primary,
                    variable: Some(variable),
                    detail: "call type argument substituted with void".to_owned(),
                });
                if !suppress_unresolved {
                    diagnostics.push_recovery(unresolved_type_diagnostic(
                        terminator.source.primary,
                        variable,
                    ));
                }
                resolved.push(types.void());
            }
        }
    }
    *type_arguments = resolved;
    terminator
}

fn materialize(
    term: &TypeTerm,
    inference: Option<&InferenceResult>,
    types: &mut TypeInterner,
) -> Result<TypeId, MaterializeError> {
    match term {
        TypeTerm::Var(variable) => inference
            .and_then(|inference| inference.substitution.get(variable))
            .copied()
            .ok_or(MaterializeError::Unbound(*variable)),
        TypeTerm::Resolved(ty) => Ok(*ty),
        TypeTerm::Parameter(parameter) => Ok(types.parameter(*parameter)),
        TypeTerm::Tuple(elements) => {
            let elements = elements
                .iter()
                .map(|element| materialize(element, inference, types))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(types.tuple(elements))
        }
        TypeTerm::InlineArray { element, length } => {
            let element = materialize(element, inference, types)?;
            Ok(types.inline_array(element, *length))
        }
        TypeTerm::Slice { element } => {
            let element = materialize(element, inference, types)?;
            Ok(types.slice(element))
        }
        TypeTerm::Reference { mode, target } => {
            let target = materialize(target, inference, types)?;
            Ok(types.reference(*mode, target))
        }
        TypeTerm::Nominal {
            definition,
            arguments,
        } => {
            let arguments = arguments
                .iter()
                .map(|argument| materialize(argument, inference, types))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(types.nominal(*definition, arguments))
        }
        TypeTerm::Function {
            parameters,
            vacancies,
            result,
        } => {
            let parameters = parameters
                .iter()
                .enumerate()
                .map(|(index, parameter)| {
                    materialize(parameter, inference, types).map(|passing_type| ParameterContract {
                        passing_type,
                        permits_vacancy_on_error: vacancies.get(index).copied().unwrap_or(false),
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let result = materialize(result, inference, types)?;
            Ok(types.intern_function_shape(parameters, result))
        }
        TypeTerm::Closure {
            body,
            arguments,
            vacancies,
        } => {
            let arguments = arguments
                .iter()
                .map(|argument| materialize(argument, inference, types))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(types.closure(*body, arguments, vacancies.clone()))
        }
        TypeTerm::GeneratorFrame { body, arguments } => {
            let arguments = arguments
                .iter()
                .map(|argument| materialize(argument, inference, types))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(types.generator_frame(*body, arguments))
        }
        TypeTerm::Internal(internal) => Ok(types.internal(*internal)),
    }
}

fn unresolved_type_diagnostic(span: crate::ids::Span, _variable: TypeVarId) -> Diagnostic {
    Diagnostic::new(
        DiagnosticCode::Type(TypeCode::Mismatch),
        "type information is unresolved during finalization",
        span,
    )
    .with_note(
        "the compiler could not determine this expression's type; add an explicit type annotation",
    )
}

/// Replace a concrete `Store` whose local types disagree after an earlier
/// source diagnostic with a type-correct self-store.
///
/// A genuine MIR invariant violation without a source finding must still reach
/// verification and be reported as an internal defect. Once finalization has
/// already rejected the source, however, an incompatible recovery Store (for
/// example from an unsolved generic callable conversion) must not mask that
/// source rejection with an I004.
fn repair_mismatched_stores(
    bodies: &mut [TypedBody],
    types: &TypeInterner,
    diagnostics: &DiagnosticRecorder,
) {
    let has_source_finding = diagnostics
        .origins
        .iter()
        .any(|origin| *origin != DiagnosticOrigin::Recovery);
    if !has_source_finding {
        return;
    }
    for body in bodies {
        let locals = &body.locals;
        for (_, block) in body.blocks.iter_mut() {
            for operation in &mut block.operations {
                let OperationKind::Store {
                    destination,
                    incoming,
                } = &mut operation.kind
                else {
                    continue;
                };
                let crate::mir::Operand::Local(incoming_local) = incoming else {
                    continue;
                };
                let Some(destination_ty) = locals.get(*destination).map(|decl| decl.ty) else {
                    continue;
                };
                let Some(incoming_ty) = locals.get(*incoming_local).map(|decl| decl.ty) else {
                    continue;
                };
                let callable_shape_compatible = matches!(
                    (types.get(destination_ty), types.get(incoming_ty)),
                    (Some(TypeKind::Function(_)), Some(TypeKind::Closure { .. }))
                        | (Some(TypeKind::Closure { .. }), Some(TypeKind::Function(_)))
                );
                if destination_ty != incoming_ty
                    && !matches!(types.get(incoming_ty), Some(TypeKind::Never))
                    && !callable_shape_compatible
                {
                    *incoming = crate::mir::Operand::Local(*destination);
                }
            }
        }
    }
}

fn insert_overwrite_clears(
    operations: Vec<Operation>,
    places: &crate::support::Arena<PlaceId, Place>,
) -> Vec<Operation> {
    let mut result = Vec::with_capacity(operations.len());
    for operation in operations {
        let Some((destination, source)) = written_place(&operation.kind) else {
            result.push(operation);
            continue;
        };
        let same_place = source.is_some_and(|source| {
            places
                .get(source)
                .zip(places.get(destination))
                .is_some_and(|(source, destination)| source == destination)
        });
        if !same_place {
            result.push(Operation::new(
                operation.source,
                OperationKind::Drop {
                    target: destination,
                    reason: super::body::CleanupReason::AssignmentOverwrite,
                },
            ));
        }
        result.push(operation);
    }
    result
}

fn written_place(kind: &OperationKind) -> Option<(PlaceId, Option<PlaceId>)> {
    match kind {
        OperationKind::Constant { destination, .. }
        | OperationKind::Borrow { destination, .. }
        | OperationKind::Construct { destination, .. }
        | OperationKind::Unary { destination, .. }
        | OperationKind::Binary { destination, .. }
        | OperationKind::Convert { destination, .. } => Some((*destination, None)),
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => Some((*destination, Some(*source))),
        OperationKind::StorageLive(_)
        | OperationKind::CheckPlace(_)
        | OperationKind::StorageDead(_)
        | OperationKind::ResolvePlace { .. }
        | OperationKind::Store { .. }
        | OperationKind::Drop { .. }
        | OperationKind::Cleanup { .. } => None,
    }
}

fn insert_liveness_and_void_return(
    body: &mut TypedBody,
    types: &mut TypeInterner,
    constants: &mut ConstantPool,
    diagnostics: &mut DiagnosticRecorder,
) {
    let mut already_live = BTreeSet::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            if let OperationKind::StorageLive(local) = operation.kind {
                already_live.insert(local);
            }
        }
    }

    let mut prefix = Vec::new();
    let declarations: Vec<(LocalId, crate::ids::SourceRef)> = body
        .iter_locals()
        .map(|(local, declaration)| (local, declaration.source))
        .collect();
    for (local, source) in declarations {
        if !already_live.contains(&local) {
            prefix.push(Operation::new(source, OperationKind::StorageLive(local)));
        }
    }

    let Some(return_declaration) = body.local(body.return_local).cloned() else {
        return;
    };
    if matches!(types.get(return_declaration.ty), Some(TypeKind::Void)) {
        let existing = body
            .iter_places()
            .find(|(_, place)| place.base == body.return_local && place.is_direct())
            .map(|(place, _)| place);
        let destination = match existing {
            Some(place) => Some(place),
            None => match body.places.alloc(Place::direct(body.return_local)) {
                Ok(place) => Some(place),
                Err(error) => {
                    diagnostics.push(Diagnostic::new(
                        DiagnosticCode::ResourceLimit(
                            crate::diagnostic::ResourceLimitCode::Preparation,
                        ),
                        error.to_string(),
                        return_declaration.source.primary,
                    ));
                    None
                }
            },
        };
        if let Some(destination) = destination {
            match constants.unit() {
                Ok(value) => prefix.push(Operation::new(
                    return_declaration.source,
                    OperationKind::Constant { value, destination },
                )),
                Err(error) => diagnostics.push(Diagnostic::new(
                    DiagnosticCode::ResourceLimit(
                        crate::diagnostic::ResourceLimitCode::Preparation,
                    ),
                    error.to_string(),
                    return_declaration.source.primary,
                )),
            }
        }
    }

    if prefix.is_empty() {
        return;
    }
    let Some(entry) = body.blocks.get_mut(body.entry) else {
        return;
    };
    let mut operations = prefix;
    operations.append(&mut entry.operations);
    entry.operations = operations;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{
        BodyId, FieldId, ProgramPoint as Point, ScopeId, SignatureId, SourceRef, Span,
    };
    use crate::mir::body::{
        BasicBlock, BindingMutability, BodyKind, LocalRole, ScopeData, Signature, Terminator,
        TerminatorKind,
    };
    use crate::mir::DraftOperation;
    use crate::support::Arena;
    use crate::types::definitions::Definitions;
    use crate::types::infer::{InferenceResult, ResolvedRequest};
    use crate::types::interner::TypeInterner;

    fn source() -> SourceRef {
        SourceRef::new(Span::synthetic())
    }

    fn inference_with(pairs: &[(u32, TypeId)]) -> InferenceResult {
        let substitution = pairs
            .iter()
            .map(|(variable, ty)| (TypeVarId::from_u32(*variable), *ty))
            .collect();
        InferenceResult {
            substitution,
            resolved_count: pairs.len(),
            diagnostics: Vec::new(),
            incomplete: None,
            errors: Vec::new(),
            resolved_requests: BTreeMap::new(),
            copy_decisions: BTreeMap::new(),
            branch_types: BTreeMap::new(),
        }
    }

    fn body_with(
        operations: Vec<DraftOperation>,
        locals: Vec<TypeTerm>,
        places: Arena<PlaceId, Place>,
    ) -> DraftBody {
        let mut local_arena = Arena::new();
        let mut return_local = LocalId::from_u32(0);
        for (index, ty) in locals.into_iter().enumerate() {
            let id = local_arena
                .alloc(LocalDecl::new(
                    ty,
                    source(),
                    ScopeId::from_u32(0),
                    if index == 0 {
                        LocalRole::Return
                    } else {
                        LocalRole::Temporary
                    },
                    BindingMutability::Immutable,
                ))
                .unwrap();
            if index == 0 {
                return_local = id;
            }
        }
        let mut blocks = Arena::new();
        let entry = blocks
            .alloc(BasicBlock::with_operations(
                operations,
                Terminator::new(source(), TerminatorKind::Return),
            ))
            .unwrap();
        let mut scopes = Arena::new();
        scopes.alloc(ScopeData::new(None, None)).unwrap();
        DraftBody {
            id: BodyId::from_u32(0),
            signature: SignatureId::from_u32(0),
            kind: BodyKind::Function,
            locals: local_arena,
            places,
            blocks,
            scopes,
            entry,
            return_local,
        }
    }

    fn program_with(body: DraftBody, requests: Vec<BodyRequests>) -> DraftProgram {
        let mut signatures = SignatureTable::new();
        signatures
            .alloc(Signature::simple(
                Vec::new(),
                TypeId::from_u32(1),
                BodyKind::Function,
            ))
            .unwrap();
        DraftProgram {
            bodies: vec![body],
            saved_assignments: Vec::new(),
            signatures,
            constants: ConstantPool::new(),
            requests,
            signature_of: BTreeMap::new(),
            body_of: BTreeMap::new(),
        }
    }

    #[test]
    fn materialize_follows_the_solved_substitution_and_resolves_rigid_terms() {
        let mut types = TypeInterner::new();
        let i64_ty = types.i64();
        let inference = inference_with(&[(3, i64_ty)]);
        let term = TypeTerm::Tuple(vec![
            TypeTerm::Var(TypeVarId::from_u32(3)),
            TypeTerm::Internal(crate::types::InternalType::PlaceHandle),
        ]);
        let ty = materialize(&term, Some(&inference), &mut types).unwrap();
        let handle = types.internal(crate::types::InternalType::PlaceHandle);
        assert_eq!(types.get(ty), Some(&TypeKind::Tuple(vec![i64_ty, handle])));
        let unbound = materialize(
            &TypeTerm::Var(TypeVarId::from_u32(9)),
            Some(&inference),
            &mut types,
        );
        assert_eq!(
            unbound,
            Err(MaterializeError::Unbound(TypeVarId::from_u32(9)))
        );
    }

    #[test]
    fn read_place_marker_becomes_copy_and_is_removed() {
        let mut types = TypeInterner::new();
        let definitions = Definitions::new();
        let i64_ty = types.i64();
        let return_local = LocalId::from_u32(0);
        let source_local = LocalId::from_u32(1);
        let destination_local = LocalId::from_u32(2);

        let mut places = Arena::new();
        places.alloc(Place::direct(return_local)).unwrap();
        let source_place = places.alloc(Place::direct(source_local)).unwrap();
        let destination_place = places.alloc(Place::direct(destination_local)).unwrap();
        let request = UnresolvedOp::ReadPlace {
            place: source_place,
            destination: destination_place,
            result_ty: TypeTerm::Resolved(i64_ty),
        };
        let body = body_with(
            vec![DraftOperation::unresolved(source(), request)],
            vec![
                TypeTerm::Resolved(types.void()),
                TypeTerm::Resolved(i64_ty),
                TypeTerm::Resolved(i64_ty),
            ],
            places,
        );
        let requests = BodyRequests {
            body: BodyId::from_u32(0),
            inference: inference_with(&[]).into(),
            sites: BTreeMap::new(),
            call_type_args: BTreeMap::new(),
            generator: None,
        };

        let program = program_with(body, vec![requests]);
        let output = finalize_program(program, &mut types, &definitions);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let body = &output.bodies[0];
        let operations: Vec<_> = body
            .iter_blocks()
            .flat_map(|(_, block)| block.operations.iter())
            .map(|operation| &operation.kind)
            .collect();
        // The marker is gone: every operation is concrete, and the source read
        // is represented by exactly one Copy.
        assert_eq!(
            operations
                .iter()
                .filter(|kind| matches!(kind, OperationKind::Copy { .. }))
                .count(),
            1
        );
        assert!(operations
            .iter()
            .all(|kind| !matches!(kind, OperationKind::Move { .. })));
    }

    #[test]
    fn place_projection_marker_rewrites_the_base_place_and_disappears() {
        let mut types = TypeInterner::new();
        let definitions = Definitions::new();
        let i64_ty = types.i64();
        let return_local = LocalId::from_u32(0);
        let base_local = LocalId::from_u32(1);
        let field = FieldId::from_u32(7);

        let mut places = Arena::new();
        places.alloc(Place::direct(return_local)).unwrap();
        let base = places.alloc(Place::direct(base_local)).unwrap();

        let mut inference = inference_with(&[]);
        inference.resolved_requests.insert(
            crate::types::RequestKey::new(0),
            ResolvedRequest::SelectField {
                base: i64_ty,
                field,
                result: i64_ty,
                span: Span::synthetic(),
            },
        );
        let requests = BodyRequests {
            body: BodyId::from_u32(0),
            inference: inference.into(),
            sites: BTreeMap::from([(
                Point::new(crate::ids::BlockId::from_u32(0), 0),
                crate::types::RequestKey::new(0),
            )]),
            call_type_args: BTreeMap::new(),
            generator: None,
        };
        let body = body_with(
            vec![DraftOperation::unresolved(
                source(),
                UnresolvedOp::PlaceProjection {
                    base,
                    index: 0,
                    field: crate::ids::SymbolId::from_u32(0),
                    base_ty: TypeTerm::Resolved(i64_ty),
                    result_ty: TypeTerm::Resolved(i64_ty),
                },
            )],
            vec![TypeTerm::Resolved(types.void()), TypeTerm::Resolved(i64_ty)],
            places,
        );

        let program = program_with(body, vec![requests]);
        let output = finalize_program(program, &mut types, &definitions);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let body = &output.bodies[0];
        assert_eq!(
            body.place(base).map(|place| place.projections.as_slice()),
            Some(&[Projection::Field(field)][..])
        );
        assert!(!body
            .iter_blocks()
            .flat_map(|(_, block)| block.operations.iter())
            .any(|operation| matches!(operation.kind, OperationKind::Construct { .. })));
    }
}
