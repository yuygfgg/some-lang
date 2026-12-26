//! Finite specialization admission and regularity preparation.
//!
//! Lowered typed MIR records the callee generic arguments at every direct call.
//! This pass first checks that nominal layout recursion is regular, then builds
//! a conservative call graph and proves that no call cycle grows a type
//! constructor around one of its arguments. Recursion with unchanged arguments,
//! finite permutations, finite closed substitutions, and nominal data behind an
//! opaque `Box` boundary are admitted. An argument that never repeats because a
//! cycle wraps it again in `Array<...>` (or another visible constructor) is
//! rejected with a structured [`SpecializationError`].
//!
//! The pass is preparation only. It does not clone MIR bodies or monomorphize at
//! runtime; [`SpecializationTable`] records the finite argument states observed
//! for each reached body.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::limits::AnalysisLimits;
use crate::analysis::prepare::resolve_place_value_type;
use crate::ids::{BodyId, CallSiteId, GenericParamId, Span, TypeDefId, TypeId};
use crate::mir::{BodyKind, CallTarget, Signature, SignatureTable, TerminatorKind, TypedBody};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::interner::{CallableSignature, TypeInterner};
use crate::types::{FloatType, IntType, InternalType, RefMode, TypeKind};

/// A bounded, canonical summary of one specialization argument type.
///
/// `Box` is intentionally represented as [`TypeSummary::Opaque`]: its payload
/// is behind an indirection boundary and does not require a new specialization
/// shape. `Array` and other visible constructors keep their arguments so that
/// `f<Array<T>>` can be distinguished from `f<T>`.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum TypeSummary {
    Bool,
    Void,
    Never,
    Integer(IntType),
    Float(FloatType),
    Tuple(Vec<TypeSummary>),
    InlineArray {
        element: Box<TypeSummary>,
        length: u64,
    },
    Slice {
        element: Box<TypeSummary>,
    },
    Reference {
        mode: RefMode,
        target: Box<TypeSummary>,
    },
    Nominal {
        definition: TypeDefId,
        arguments: Vec<TypeSummary>,
    },
    Function,
    Closure {
        body: BodyId,
        arguments: Vec<TypeSummary>,
    },
    GeneratorFrame {
        body: BodyId,
        arguments: Vec<TypeSummary>,
    },
    Parameter(GenericParamId),
    Internal(InternalType),
    Opaque,
}

impl TypeSummary {
    /// Maximum constructor nesting depth of this summary.
    pub fn depth(&self) -> usize {
        1_usize.saturating_add(
            self.children()
                .into_iter()
                .map(|child| child.depth())
                .max()
                .unwrap_or(0),
        )
    }

    /// Number of constructor nodes in this summary.
    pub fn size(&self) -> usize {
        1_usize.saturating_add(
            self.children()
                .into_iter()
                .map(|child| child.size())
                .fold(0, usize::saturating_add),
        )
    }

    fn children(&self) -> Vec<&TypeSummary> {
        match self {
            TypeSummary::Tuple(elements) => elements.iter().collect(),
            TypeSummary::InlineArray { element, .. } | TypeSummary::Slice { element } => {
                vec![element.as_ref()]
            }
            TypeSummary::Reference { target, .. } => vec![target.as_ref()],
            TypeSummary::Nominal { arguments, .. }
            | TypeSummary::Closure { arguments, .. }
            | TypeSummary::GeneratorFrame { arguments, .. } => arguments.iter().collect(),
            TypeSummary::Bool
            | TypeSummary::Void
            | TypeSummary::Never
            | TypeSummary::Integer(_)
            | TypeSummary::Float(_)
            | TypeSummary::Function
            | TypeSummary::Parameter(_)
            | TypeSummary::Internal(_)
            | TypeSummary::Opaque => Vec::new(),
        }
    }
}

/// One observed argument tuple for a prepared body.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SpecializationState {
    /// Canonical argument summaries in callee generic-parameter order.
    pub arguments: Vec<TypeSummary>,
    /// Bounded constructor-depth summary.
    pub depth: usize,
    /// Bounded constructor-size summary.
    pub size: usize,
}

impl SpecializationState {
    /// Build a state, computing its bounded structural summary.
    pub fn new(arguments: Vec<TypeSummary>) -> Self {
        let depth = arguments.iter().map(TypeSummary::depth).max().unwrap_or(0);
        let size = arguments
            .iter()
            .map(TypeSummary::size)
            .fold(0, usize::saturating_add);
        Self {
            arguments,
            depth,
            size,
        }
    }
}

/// The finite set of admitted specialization states.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SpecializationTable {
    states: BTreeMap<BodyId, Vec<SpecializationState>>,
}

impl SpecializationTable {
    /// States admitted for one body, in first-discovery order.
    pub fn states(&self, body: BodyId) -> Option<&[SpecializationState]> {
        self.states.get(&body).map(Vec::as_slice)
    }

    /// Iterate over bodies with at least one reached state.
    pub fn iter(&self) -> impl Iterator<Item = (BodyId, &[SpecializationState])> + '_ {
        self.states
            .iter()
            .map(|(body, states)| (*body, states.as_slice()))
    }

    /// Number of reached bodies.
    pub fn body_count(&self) -> usize {
        self.states.len()
    }

    fn insert(&mut self, body: BodyId, state: SpecializationState) {
        self.states.entry(body).or_default().push(state);
    }
}

/// A finite budget for specialization preparation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SpecializationLimits {
    /// Maximum number of explored states/edges before reporting incompleteness.
    pub max_states: usize,
}

impl SpecializationLimits {
    /// Construct an explicit budget.
    pub const fn new(max_states: usize) -> Self {
        Self { max_states }
    }

    /// Derive the preparation budget from the analysis limit record.
    pub const fn from_analysis(limits: &AnalysisLimits) -> Self {
        Self {
            max_states: limits.max_contexts,
        }
    }
}

impl Default for SpecializationLimits {
    fn default() -> Self {
        Self {
            max_states: 1_000_000,
        }
    }
}

/// A proved expanding specialization cycle or preparation resource failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SpecializationError {
    /// A call cycle wraps a type constructor around an argument without bound.
    ExpandingCycle {
        /// The body containing the call that grows the argument.
        body: BodyId,
        /// The callee reached with the larger argument tuple.
        callee: BodyId,
        /// The call site that introduces the constructor growth.
        call_site: CallSiteId,
        /// Source location of that call.
        span: Span,
    },
    /// The finite preparation budget was exhausted before the table stabilized.
    ResourceLimit {
        /// Observed state or edge count.
        observed: usize,
        /// Configured maximum.
        limit: usize,
        /// Active body, when known.
        body: Option<BodyId>,
        /// Active call site, when known.
        call_site: Option<CallSiteId>,
        /// Source location to attach to the diagnostic.
        span: Span,
    },
}

impl fmt::Display for SpecializationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SpecializationError::ExpandingCycle {
                body,
                callee,
                call_site,
                ..
            } => write!(
                f,
                "expanding specialization cycle: call in {body} to {callee} at call site {call_site} \
                 grows a type constructor around an argument, so the specialization set is not finite"
            ),
            SpecializationError::ResourceLimit {
                observed,
                limit,
                body,
                call_site,
                ..
            } => {
                write!(
                    f,
                    "specialization preparation exceeded its work budget ({observed}/{limit})"
                )?;
                if let Some(body) = body {
                    write!(f, " in {body}")?;
                }
                if let Some(call_site) = call_site {
                    write!(f, " at call site {call_site}")?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for SpecializationError {}

/// A preparation failure before capability iteration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparationError {
    /// A nominal type recursively contains itself in inline layout storage.
    InlineLayoutRecursion {
        /// The nominal definition whose inline storage is not finite.
        definition: TypeDefId,
        /// Readable type name for the diagnostic.
        name: String,
        /// Source location of the definition.
        span: Span,
        /// Definitions on the active inline expansion path.
        path: Vec<TypeDefId>,
        /// True when the cycle changes its argument substitution without repeating.
        expanding: bool,
    },
    /// Call-graph specialization could not be admitted.
    Specialization(SpecializationError),
}

impl fmt::Display for PreparationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PreparationError::InlineLayoutRecursion {
                name, expanding, ..
            } => {
                if *expanding {
                    write!(
                        f,
                        "inline layout expansion is not finite: type `{name}` recursively changes \
                         its inline constructor arguments without indirection"
                    )
                } else {
                    write!(
                        f,
                        "inline layout recursion: type `{name}` contains itself without an indirection"
                    )
                }
            }
            PreparationError::Specialization(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for PreparationError {}

#[derive(Clone, Debug)]
struct CallEdge {
    caller: BodyId,
    callee: BodyId,
    call_site: CallSiteId,
    span: Span,
    type_arguments: Vec<TypeSummary>,
}

#[derive(Clone, Debug, Default)]
struct CallGraph {
    edges: BTreeMap<BodyId, Vec<CallEdge>>,
    generics: BTreeMap<BodyId, Vec<GenericParamId>>,
}

/// Check regularity and build the finite specialization table for `roots`.
pub fn prepare_specializations(
    bodies: &[TypedBody],
    signatures: &SignatureTable,
    types: &TypeInterner,
    definitions: &Definitions,
    roots: &[BodyId],
    limits: SpecializationLimits,
) -> Result<SpecializationTable, PreparationError> {
    prepare_with_destructors(
        bodies,
        signatures,
        types,
        definitions,
        roots,
        limits,
        &BTreeMap::new(),
    )
}

pub(crate) fn prepare_with_destructors(
    bodies: &[TypedBody],
    signatures: &SignatureTable,
    types: &TypeInterner,
    definitions: &Definitions,
    roots: &[BodyId],
    limits: SpecializationLimits,
    destructors: &BTreeMap<TypeDefId, BodyId>,
) -> Result<SpecializationTable, PreparationError> {
    check_inline_layout(definitions, types, limits)?;
    let mut graph = build_call_graph(bodies, signatures, types, definitions);
    if !destructors.is_empty() {
        for body in bodies {
            let edges = graph.edges.entry(body.id).or_default();
            for (local, decl) in body.iter_locals() {
                let Some(TypeKind::Nominal {
                    definition,
                    arguments,
                }) = types.get(decl.ty)
                else {
                    continue;
                };
                if let Some(&callee) = destructors.get(definition) {
                    edges.push(CallEdge {
                        caller: body.id,
                        callee,
                        call_site: CallSiteId::from_u32(local.index() as u32),
                        span: decl.source.primary,
                        type_arguments: arguments
                            .iter()
                            .map(|&ty| summary_from_type(types, definitions, ty))
                            .collect(),
                    });
                }
            }
        }
    }
    let reached = reachable_bodies(&graph, roots);
    detect_expanding_cycles(&graph, &reached, limits)?;
    tabulate_specializations(&graph, roots, limits)
}

/// Reject recursive nominal types whose inline layout never closes.
pub fn check_inline_layout(
    definitions: &Definitions,
    types: &TypeInterner,
    limits: SpecializationLimits,
) -> Result<(), PreparationError> {
    enum Visit {
        Enter(TypeSummary),
        Leave(TypeSummary),
    }

    let mut work = Vec::new();
    for index in (0..definitions.type_count()).rev() {
        let id = TypeDefId::from_u32(index as u32);
        let Some(def) = definitions.type_def(id) else {
            continue;
        };
        if def.builtin().is_none() {
            work.push(Visit::Enter(TypeSummary::Nominal {
                definition: id,
                arguments: def
                    .generics
                    .iter()
                    .map(|param| TypeSummary::Parameter(param.id))
                    .collect(),
            }));
        }
    }
    let mut complete = BTreeSet::new();
    let mut path = Vec::new();
    let mut active: BTreeMap<TypeDefId, Vec<Vec<TypeSummary>>> = BTreeMap::new();
    let mut expansions = 0;
    while let Some(visit) = work.pop() {
        match visit {
            Visit::Leave(summary) => {
                let id = path.pop().expect("layout exit has a matching entry");
                active.get_mut(&id).unwrap().pop();
                complete.insert(summary);
            }
            Visit::Enter(TypeSummary::Tuple(items)) => {
                work.extend(items.into_iter().rev().map(Visit::Enter))
            }
            Visit::Enter(TypeSummary::InlineArray { element, length }) if length > 0 => {
                work.push(Visit::Enter(*element))
            }
            Visit::Enter(summary @ TypeSummary::Nominal { .. }) => {
                if complete.contains(&summary) {
                    continue;
                }
                let TypeSummary::Nominal {
                    definition,
                    arguments,
                } = &summary
                else {
                    unreachable!()
                };
                let Some(def) = definitions.type_def(*definition) else {
                    continue;
                };
                if def.builtin().is_some() {
                    continue;
                }
                let ancestors = active.entry(*definition).or_default();
                let repeated = ancestors.contains(arguments);
                if repeated
                    || ancestors
                        .iter()
                        .any(|previous| arguments_grow(previous, arguments))
                {
                    path.push(*definition);
                    return Err(PreparationError::InlineLayoutRecursion {
                        definition: *definition,
                        name: definitions
                            .type_name(*definition)
                            .unwrap_or("nominal type")
                            .to_owned(),
                        span: def.span,
                        path,
                        expanding: !repeated,
                    });
                }
                expansions += 1;
                if expansions > limits.max_states {
                    return Err(PreparationError::Specialization(
                        SpecializationError::ResourceLimit {
                            observed: expansions,
                            limit: limits.max_states,
                            body: None,
                            call_site: None,
                            span: def.span,
                        },
                    ));
                }
                path.push(*definition);
                ancestors.push(arguments.clone());
                let substitution = def
                    .generics
                    .iter()
                    .map(|param| param.id)
                    .zip(arguments.iter().cloned())
                    .collect();
                work.push(Visit::Leave(summary));
                let child = |ty| {
                    Visit::Enter(summary_with_substitution(
                        types,
                        definitions,
                        ty,
                        &substitution,
                    ))
                };
                match &def.kind {
                    crate::types::TypeDefKind::Struct { fields } => {
                        work.extend(fields.iter().rev().map(|field| child(field.ty)))
                    }
                    crate::types::TypeDefKind::Enum { variants } => work.extend(
                        variants
                            .iter()
                            .rev()
                            .flat_map(|variant| variant.payload.iter().rev())
                            .map(|ty| child(*ty)),
                    ),
                    crate::types::TypeDefKind::Builtin(_)
                    | crate::types::TypeDefKind::ForeignHandle => {}
                }
            }
            Visit::Enter(_) => {}
        }
    }
    Ok(())
}

fn build_call_graph(
    bodies: &[TypedBody],
    signatures: &SignatureTable,
    types: &TypeInterner,
    definitions: &Definitions,
) -> CallGraph {
    let mut graph = CallGraph::default();
    for body in bodies {
        let generic_params = signatures
            .get(body.signature)
            .map(|signature| signature.generic_params.clone())
            .unwrap_or_default();
        graph.generics.insert(body.id, generic_params);
        let mut edges = Vec::new();
        for (_block_id, block) in body.iter_blocks() {
            let TerminatorKind::Call {
                site,
                target,
                type_arguments,
                ..
            } = &block.terminator.kind
            else {
                continue;
            };
            let span = block.terminator.source.primary;
            match target {
                CallTarget::Direct(callee) | CallTarget::GeneratorConstructor(callee) => {
                    if bodies.iter().any(|body| body.id == *callee) {
                        edges.push(CallEdge {
                            caller: body.id,
                            callee: *callee,
                            call_site: *site,
                            span,
                            type_arguments: type_arguments
                                .iter()
                                .map(|ty| summary_from_type(types, definitions, *ty))
                                .collect(),
                        });
                    }
                }
                CallTarget::GeneratorResume { frame } => {
                    if let Some(frame_ty) =
                        resolve_place_value_type(types, definitions, body, &place_of(body, *frame))
                    {
                        if let Some((callee, arguments)) =
                            generator_frame_target(types, definitions, frame_ty)
                        {
                            edges.push(CallEdge {
                                caller: body.id,
                                callee,
                                call_site: *site,
                                span,
                                type_arguments: arguments
                                    .iter()
                                    .map(|ty| summary_from_type(types, definitions, *ty))
                                    .collect(),
                            });
                        }
                    }
                }
                CallTarget::Callable(place) => {
                    edges.extend(callable_edges(
                        body,
                        *place,
                        *site,
                        span,
                        bodies,
                        signatures,
                        types,
                        definitions,
                    ));
                }
                CallTarget::Spawn | CallTarget::SpawnIn => {
                    if let TerminatorKind::Call { arguments, .. } = &block.terminator.kind {
                        if let Some(local) = arguments.last().and_then(|arg| arg.operand.as_local())
                        {
                            if let Some((place, _)) = body
                                .iter_places()
                                .find(|(_, p)| p.base == local && p.is_direct())
                            {
                                edges.extend(callable_edges(
                                    body,
                                    place,
                                    *site,
                                    span,
                                    bodies,
                                    signatures,
                                    types,
                                    definitions,
                                ));
                            }
                        }
                    }
                }
                CallTarget::Join | CallTarget::Intrinsic(_) => {}
            }
        }
        graph.edges.insert(body.id, edges);
    }
    graph
}

fn place_of(body: &TypedBody, place: crate::ids::PlaceId) -> crate::mir::Place {
    body.place(place)
        .cloned()
        .unwrap_or_else(|| crate::mir::Place::direct(body.return_local))
}

#[allow(clippy::too_many_arguments)]
fn callable_edges(
    body: &TypedBody,
    place: crate::ids::PlaceId,
    call_site: CallSiteId,
    span: Span,
    bodies: &[TypedBody],
    signatures: &SignatureTable,
    types: &TypeInterner,
    definitions: &Definitions,
) -> Vec<CallEdge> {
    let Some(place) = body.place(place) else {
        return Vec::new();
    };
    let Some(mut ty) = resolve_place_value_type(types, definitions, body, place) else {
        return Vec::new();
    };
    while let Some(TypeKind::Reference { target, .. }) = types.get(ty) {
        ty = *target;
    }
    match types.get(ty) {
        Some(TypeKind::Closure {
            body: callee,
            arguments,
            ..
        }) => vec![CallEdge {
            caller: body.id,
            callee: *callee,
            call_site,
            span,
            type_arguments: arguments
                .iter()
                .map(|ty| summary_from_type(types, definitions, *ty))
                .collect(),
        }],
        Some(TypeKind::GeneratorFrame {
            body: callee,
            arguments,
        }) => vec![CallEdge {
            caller: body.id,
            callee: *callee,
            call_site,
            span,
            type_arguments: arguments
                .iter()
                .map(|ty| summary_from_type(types, definitions, *ty))
                .collect(),
        }],
        Some(TypeKind::Function(signature_id)) => {
            let Some(callable) = types.callable(*signature_id) else {
                return Vec::new();
            };
            let mut edges = Vec::new();
            for candidate in bodies {
                if candidate.kind != BodyKind::Function {
                    continue;
                }
                let Some(signature) = signatures.get(candidate.signature) else {
                    continue;
                };
                let Some(bindings) = unify_callable(signature, callable, types) else {
                    continue;
                };
                let type_arguments = signature
                    .generic_params
                    .iter()
                    .map(|parameter| {
                        bindings
                            .get(parameter)
                            .map(|ty| summary_from_type(types, definitions, *ty))
                            .unwrap_or(TypeSummary::Opaque)
                    })
                    .collect();
                edges.push(CallEdge {
                    caller: body.id,
                    callee: candidate.id,
                    call_site,
                    span,
                    type_arguments,
                });
            }
            edges
        }
        _ => Vec::new(),
    }
}

fn generator_frame_target(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<(BodyId, Vec<TypeId>)> {
    match types.get(ty)? {
        TypeKind::GeneratorFrame { body, arguments } => Some((*body, arguments.clone())),
        TypeKind::Reference { target, .. } => generator_frame_target(types, definitions, *target),
        TypeKind::Nominal {
            definition,
            arguments,
        } if definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Box) =>
        {
            arguments
                .first()
                .and_then(|argument| generator_frame_target(types, definitions, *argument))
        }
        _ => None,
    }
}

fn unify_callable(
    signature: &Signature,
    callable: &CallableSignature,
    types: &TypeInterner,
) -> Option<BTreeMap<GenericParamId, TypeId>> {
    if signature.parameters.len() != callable.parameters.len() {
        return None;
    }
    let mut bindings = BTreeMap::new();
    for (parameter, actual) in signature.parameters.iter().zip(callable.parameters.iter()) {
        if !unify_types(
            parameter.passing_type,
            actual.passing_type,
            types,
            &mut bindings,
        ) {
            return None;
        }
    }
    if !unify_types(signature.result, callable.result, types, &mut bindings) {
        return None;
    }
    Some(bindings)
}

pub(crate) fn unify_types(
    pattern: TypeId,
    actual: TypeId,
    types: &TypeInterner,
    bindings: &mut BTreeMap<GenericParamId, TypeId>,
) -> bool {
    let Some(pattern_kind) = types.get(pattern) else {
        return false;
    };
    if let TypeKind::Parameter(parameter) = pattern_kind {
        return match bindings.get(parameter) {
            Some(bound) => *bound == actual,
            None => {
                bindings.insert(*parameter, actual);
                true
            }
        };
    }
    let Some(actual_kind) = types.get(actual) else {
        return false;
    };
    match (pattern_kind, actual_kind) {
        (TypeKind::Bool, TypeKind::Bool)
        | (TypeKind::Void, TypeKind::Void)
        | (TypeKind::Never, TypeKind::Never) => true,
        (TypeKind::Integer(left), TypeKind::Integer(right)) => left == right,
        (TypeKind::Float(left), TypeKind::Float(right)) => left == right,
        (TypeKind::Internal(left), TypeKind::Internal(right)) => left == right,
        (TypeKind::Function(left), TypeKind::Function(right)) => left == right,
        (TypeKind::Tuple(left), TypeKind::Tuple(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| unify_types(*left, *right, types, bindings))
        }
        (
            TypeKind::InlineArray {
                element: left,
                length: left_length,
            },
            TypeKind::InlineArray {
                element: right,
                length: right_length,
            },
        ) => left_length == right_length && unify_types(*left, *right, types, bindings),
        (TypeKind::Slice { element: left }, TypeKind::Slice { element: right }) => {
            unify_types(*left, *right, types, bindings)
        }
        (
            TypeKind::Reference {
                mode: left_mode,
                target: left,
            },
            TypeKind::Reference {
                mode: right_mode,
                target: right,
            },
        ) => left_mode == right_mode && unify_types(*left, *right, types, bindings),
        (
            TypeKind::Nominal {
                definition: left_definition,
                arguments: left,
            },
            TypeKind::Nominal {
                definition: right_definition,
                arguments: right,
            },
        ) => {
            left_definition == right_definition
                && left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| unify_types(*left, *right, types, bindings))
        }
        (
            TypeKind::Closure {
                body: left_body,
                arguments: left,
                ..
            },
            TypeKind::Closure {
                body: right_body,
                arguments: right,
                ..
            },
        )
        | (
            TypeKind::GeneratorFrame {
                body: left_body,
                arguments: left,
            },
            TypeKind::GeneratorFrame {
                body: right_body,
                arguments: right,
            },
        ) => {
            left_body == right_body
                && left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| unify_types(*left, *right, types, bindings))
        }
        _ => false,
    }
}

/// Unify `sub` against `sup` while treating `never` as bottom.
///
/// This is the subtype-aware sibling of [`unify_types`]. It is used where the
/// language already enforces callable variance: an actual `never` result may
/// satisfy any expected result, and an expected `never` parameter may accept
/// any actual argument type. Generic parameters may appear on either side and
/// are bound to the other side's type.
pub(crate) fn unify_subtype(
    sub: TypeId,
    sup: TypeId,
    types: &TypeInterner,
    bindings: &mut BTreeMap<GenericParamId, TypeId>,
) -> bool {
    subtype(sub, sup, types, Some(bindings))
}

/// Test whether two types can overlap when choosing storage for an erased callback.
/// A generic wrapper can capture an earlier instantiation of itself. Its two
/// signatures can use the same parameter ID for different concrete types.
pub(crate) fn may_be_subtype(sub: TypeId, sup: TypeId, types: &TypeInterner) -> bool {
    subtype(sub, sup, types, None)
}

fn subtype(
    sub: TypeId,
    sup: TypeId,
    types: &TypeInterner,
    mut bindings: Option<&mut BTreeMap<GenericParamId, TypeId>>,
) -> bool {
    let resolve = |ty| {
        bindings
            .as_deref()
            .map_or(ty, |map| resolve_bound_type(ty, types, map))
    };
    let (sub, sup) = (resolve(sub), resolve(sup));
    let Some(sub_kind) = types.get(sub) else {
        return false;
    };
    let Some(sup_kind) = types.get(sup) else {
        return false;
    };
    if let TypeKind::Parameter(sub_parameter) = sub_kind {
        if let TypeKind::Parameter(sup_parameter) = sup_kind {
            if sub_parameter == sup_parameter {
                return true;
            }
        }
        if let Some(bindings) = bindings {
            bindings.insert(*sub_parameter, sup);
        }
        return true;
    }
    if let TypeKind::Parameter(sup_parameter) = sup_kind {
        if let Some(bindings) = bindings {
            bindings.insert(*sup_parameter, sub);
        }
        return true;
    }
    let mut nested = |left, right| subtype(left, right, types, bindings.as_deref_mut());
    match (sub_kind, sup_kind) {
        (TypeKind::Never, _) => true,
        (_, TypeKind::Never) => false,
        (TypeKind::Bool, TypeKind::Bool)
        | (TypeKind::Void, TypeKind::Void)
        | (TypeKind::Internal(_), TypeKind::Internal(_)) => sub == sup,
        (TypeKind::Integer(left), TypeKind::Integer(right)) => left == right,
        (TypeKind::Float(left), TypeKind::Float(right)) => left == right,
        (TypeKind::Function(left), TypeKind::Function(right)) => {
            if left == right {
                return true;
            }
            let (Some(actual), Some(expected)) = (types.callable(*left), types.callable(*right))
            else {
                return false;
            };
            // Nested callbacks reverse the direction again at each parameter.
            actual.parameters.len() == expected.parameters.len()
                && actual
                    .parameters
                    .iter()
                    .zip(&expected.parameters)
                    .all(|(a, e)| {
                        a.permits_vacancy_on_error == e.permits_vacancy_on_error
                            && nested(e.passing_type, a.passing_type)
                    })
                && nested(actual.result, expected.result)
        }
        (TypeKind::Tuple(left), TypeKind::Tuple(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| nested(*left, *right))
        }
        (
            TypeKind::InlineArray {
                element: left,
                length: left_length,
            },
            TypeKind::InlineArray {
                element: right,
                length: right_length,
            },
        ) => left_length == right_length && nested(*left, *right),
        (TypeKind::Slice { element: left }, TypeKind::Slice { element: right }) => {
            nested(*left, *right)
        }
        (
            TypeKind::Reference {
                mode: left_mode,
                target: left,
            },
            TypeKind::Reference {
                mode: right_mode,
                target: right,
            },
        ) => left_mode == right_mode && nested(*left, *right),
        (
            TypeKind::Nominal {
                definition: left_definition,
                arguments: left,
            },
            TypeKind::Nominal {
                definition: right_definition,
                arguments: right,
            },
        ) => {
            left_definition == right_definition
                && left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| nested(*left, *right))
        }
        (
            TypeKind::Closure {
                body: left_body,
                arguments: left,
                ..
            },
            TypeKind::Closure {
                body: right_body,
                arguments: right,
                ..
            },
        )
        | (
            TypeKind::GeneratorFrame {
                body: left_body,
                arguments: left,
            },
            TypeKind::GeneratorFrame {
                body: right_body,
                arguments: right,
            },
        ) => {
            left_body == right_body
                && left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| nested(*left, *right))
        }
        _ => false,
    }
}

fn resolve_bound_type(
    mut ty: TypeId,
    types: &TypeInterner,
    bindings: &BTreeMap<GenericParamId, TypeId>,
) -> TypeId {
    for _ in 0..=bindings.len() {
        let Some(TypeKind::Parameter(parameter)) = types.get(ty) else {
            break;
        };
        let Some(bound) = bindings.get(parameter).copied() else {
            break;
        };
        if bound == ty {
            break;
        }
        ty = bound;
    }
    ty
}

fn reachable_bodies(graph: &CallGraph, roots: &[BodyId]) -> BTreeSet<BodyId> {
    let mut reached = BTreeSet::new();
    let mut pending: Vec<BodyId> = roots.to_vec();
    while let Some(body) = pending.pop() {
        if !reached.insert(body) {
            continue;
        }
        if let Some(edges) = graph.edges.get(&body) {
            for edge in edges {
                if !reached.contains(&edge.callee) {
                    pending.push(edge.callee);
                }
            }
        }
    }
    reached
}

fn detect_expanding_cycles(
    graph: &CallGraph,
    reached: &BTreeSet<BodyId>,
    limits: SpecializationLimits,
) -> Result<(), PreparationError> {
    // Each edge carries one caller parameter into one callee parameter. A
    // wrapper can grow repeatedly only if that dependency leads back to itself.
    let mut dependencies = BTreeMap::<_, BTreeSet<_>>::new();
    let mut wrapped = Vec::new();
    for caller in reached {
        for edge in graph.edges.get(caller).into_iter().flatten() {
            let outputs = graph.generics.get(&edge.callee).into_iter().flatten();
            for (output, argument) in outputs.zip(&edge.type_arguments) {
                for input in graph.generics.get(caller).into_iter().flatten() {
                    let parameter = TypeSummary::Parameter(*input);
                    let grows = proper_contains(argument, &parameter, false);
                    if argument == &parameter || grows {
                        let source = (*caller, *input);
                        let target = (edge.callee, *output);
                        dependencies.entry(source).or_default().insert(target);
                        if grows {
                            wrapped.push((source, target, edge));
                        }
                    }
                }
            }
        }
    }

    let mut work = 0;
    for (source, target, edge) in wrapped {
        let mut visited = BTreeSet::new();
        let mut pending = vec![target];
        while let Some(node) = pending.pop() {
            if !visited.insert(node) {
                continue;
            }
            work += 1;
            check_specialization_limit(
                work,
                limits,
                Some(edge.caller),
                Some(edge.call_site),
                edge.span,
            )?;
            if node == source {
                return Err(PreparationError::Specialization(
                    SpecializationError::ExpandingCycle {
                        body: edge.caller,
                        callee: edge.callee,
                        call_site: edge.call_site,
                        span: edge.span,
                    },
                ));
            }
            if let Some(next) = dependencies.get(&node) {
                pending.extend(next);
            }
        }
    }
    Ok(())
}

fn tabulate_specializations(
    graph: &CallGraph,
    roots: &[BodyId],
    limits: SpecializationLimits,
) -> Result<SpecializationTable, PreparationError> {
    let mut table = SpecializationTable::default();
    let mut visited: BTreeMap<BodyId, BTreeSet<SpecializationState>> = BTreeMap::new();
    let mut pending: Vec<(BodyId, SpecializationState)> = Vec::new();
    let mut observed = 0_usize;
    for root in roots {
        let arguments = graph
            .generics
            .get(root)
            .into_iter()
            .flatten()
            .map(|_| TypeSummary::Opaque)
            .collect();
        let state = SpecializationState::new(arguments);
        if visited.entry(*root).or_default().insert(state.clone()) {
            observed = observed.saturating_add(1);
            table.insert(*root, state.clone());
            pending.push((*root, state));
        }
    }
    check_specialization_limit(observed, limits, None, None, Span::synthetic())?;
    while let Some((body, state)) = pending.pop() {
        let caller_generics = graph.generics.get(&body).cloned().unwrap_or_default();
        let Some(edges) = graph.edges.get(&body) else {
            continue;
        };
        for edge in edges {
            let next = SpecializationState::new(edge_callee_state(
                edge,
                &caller_generics,
                &state.arguments,
            ));
            let entry = visited.entry(edge.callee).or_default();
            if !entry.insert(next.clone()) {
                continue;
            }
            observed = observed.saturating_add(1);
            table.insert(edge.callee, next.clone());
            pending.push((edge.callee, next));
            check_specialization_limit(
                observed,
                limits,
                Some(edge.caller),
                Some(edge.call_site),
                edge.span,
            )?;
        }
    }
    Ok(table)
}

fn check_specialization_limit(
    observed: usize,
    limits: SpecializationLimits,
    body: Option<BodyId>,
    call_site: Option<CallSiteId>,
    span: Span,
) -> Result<(), PreparationError> {
    if observed > limits.max_states {
        return Err(PreparationError::Specialization(
            SpecializationError::ResourceLimit {
                observed,
                limit: limits.max_states,
                body,
                call_site,
                span,
            },
        ));
    }
    Ok(())
}

fn edge_callee_state(
    edge: &CallEdge,
    caller_generics: &[GenericParamId],
    caller_state: &[TypeSummary],
) -> Vec<TypeSummary> {
    let substitution: BTreeMap<GenericParamId, TypeSummary> = caller_generics
        .iter()
        .copied()
        .zip(caller_state.iter().cloned())
        .collect();
    edge.type_arguments
        .iter()
        .map(|argument| substitute_summary(argument, &substitution))
        .collect()
}

fn substitute_summary(
    summary: &TypeSummary,
    substitution: &BTreeMap<GenericParamId, TypeSummary>,
) -> TypeSummary {
    match summary {
        TypeSummary::Parameter(parameter) => substitution
            .get(parameter)
            .cloned()
            .unwrap_or_else(|| summary.clone()),
        TypeSummary::Tuple(elements) => TypeSummary::Tuple(
            elements
                .iter()
                .map(|element| substitute_summary(element, substitution))
                .collect(),
        ),
        TypeSummary::InlineArray { element, length } => TypeSummary::InlineArray {
            element: Box::new(substitute_summary(element, substitution)),
            length: *length,
        },
        TypeSummary::Slice { element } => TypeSummary::Slice {
            element: Box::new(substitute_summary(element, substitution)),
        },
        TypeSummary::Reference { mode, target } => TypeSummary::Reference {
            mode: *mode,
            target: Box::new(substitute_summary(target, substitution)),
        },
        TypeSummary::Nominal {
            definition,
            arguments,
        } => TypeSummary::Nominal {
            definition: *definition,
            arguments: arguments
                .iter()
                .map(|argument| substitute_summary(argument, substitution))
                .collect(),
        },
        TypeSummary::Closure { body, arguments } => TypeSummary::Closure {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| substitute_summary(argument, substitution))
                .collect(),
        },
        TypeSummary::GeneratorFrame { body, arguments } => TypeSummary::GeneratorFrame {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| substitute_summary(argument, substitution))
                .collect(),
        },
        TypeSummary::Bool
        | TypeSummary::Void
        | TypeSummary::Never
        | TypeSummary::Integer(_)
        | TypeSummary::Float(_)
        | TypeSummary::Function
        | TypeSummary::Internal(_)
        | TypeSummary::Opaque => summary.clone(),
    }
}

pub(crate) fn summary_from_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> TypeSummary {
    summary_with_substitution(types, definitions, ty, &BTreeMap::new())
}

fn summary_with_substitution(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
    substitution: &BTreeMap<GenericParamId, TypeSummary>,
) -> TypeSummary {
    let Some(kind) = types.get(ty) else {
        return TypeSummary::Opaque;
    };
    match kind {
        TypeKind::Bool => TypeSummary::Bool,
        TypeKind::Void => TypeSummary::Void,
        TypeKind::Never => TypeSummary::Never,
        TypeKind::Integer(kind) => TypeSummary::Integer(*kind),
        TypeKind::Float(kind) => TypeSummary::Float(*kind),
        TypeKind::Tuple(elements) => TypeSummary::Tuple(
            elements
                .iter()
                .map(|element| {
                    summary_with_substitution(types, definitions, *element, substitution)
                })
                .collect(),
        ),
        TypeKind::InlineArray { element, length } => TypeSummary::InlineArray {
            element: Box::new(summary_with_substitution(
                types,
                definitions,
                *element,
                substitution,
            )),
            length: *length,
        },
        TypeKind::Slice { element } => TypeSummary::Slice {
            element: Box::new(summary_with_substitution(
                types,
                definitions,
                *element,
                substitution,
            )),
        },
        TypeKind::Reference { mode, target } => TypeSummary::Reference {
            mode: *mode,
            target: Box::new(summary_with_substitution(
                types,
                definitions,
                *target,
                substitution,
            )),
        },
        TypeKind::Nominal {
            definition,
            arguments,
        } => {
            if definitions
                .type_def(*definition)
                .and_then(|definition| definition.builtin())
                == Some(BuiltinType::Box)
            {
                TypeSummary::Opaque
            } else {
                TypeSummary::Nominal {
                    definition: *definition,
                    arguments: arguments
                        .iter()
                        .map(|argument| {
                            summary_with_substitution(types, definitions, *argument, substitution)
                        })
                        .collect(),
                }
            }
        }
        TypeKind::Function(_) => TypeSummary::Function,
        TypeKind::Closure {
            body, arguments, ..
        } => TypeSummary::Closure {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| {
                    summary_with_substitution(types, definitions, *argument, substitution)
                })
                .collect(),
        },
        TypeKind::GeneratorFrame { body, arguments } => TypeSummary::GeneratorFrame {
            body: *body,
            arguments: arguments
                .iter()
                .map(|argument| {
                    summary_with_substitution(types, definitions, *argument, substitution)
                })
                .collect(),
        },
        TypeKind::Parameter(parameter) => substitution
            .get(parameter)
            .cloned()
            .unwrap_or(TypeSummary::Parameter(*parameter)),
        TypeKind::Internal(internal) => TypeSummary::Internal(*internal),
    }
}

fn proper_contains(node: &TypeSummary, target: &TypeSummary, proper: bool) -> bool {
    if node == target {
        return proper;
    }
    match node {
        TypeSummary::Tuple(elements) => elements
            .iter()
            .any(|element| proper_contains(element, target, true)),
        TypeSummary::InlineArray { element, .. } | TypeSummary::Slice { element } => {
            proper_contains(element, target, true)
        }
        TypeSummary::Reference { target: inner, .. } => proper_contains(inner, target, true),
        TypeSummary::Nominal { arguments, .. }
        | TypeSummary::Closure { arguments, .. }
        | TypeSummary::GeneratorFrame { arguments, .. } => arguments
            .iter()
            .any(|argument| proper_contains(argument, target, true)),
        TypeSummary::Bool
        | TypeSummary::Void
        | TypeSummary::Never
        | TypeSummary::Integer(_)
        | TypeSummary::Float(_)
        | TypeSummary::Function
        | TypeSummary::Parameter(_)
        | TypeSummary::Internal(_)
        | TypeSummary::Opaque => false,
    }
}

fn arguments_grow(previous: &[TypeSummary], next: &[TypeSummary]) -> bool {
    if previous.len() != next.len() || permutation_equivalent(previous, next) {
        return false;
    }
    next.iter().any(|argument| {
        previous
            .iter()
            .any(|prior| proper_contains(argument, prior, false))
    })
}

fn permutation_equivalent(left: &[TypeSummary], right: &[TypeSummary]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut left = left.to_vec();
    let mut right = right.to_vec();
    left.sort();
    right.sort();
    left == right
}
