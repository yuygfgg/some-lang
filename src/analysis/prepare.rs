//! Interprocedural preparation of globally unique body shapes.
//!
//! A [`RoleAllocator`] owns disjoint identifier ranges for every prepared body.
//! Each call to [`prepare_body_shape`] reserves one range per role domain, so
//! equal body-local indices from different bodies can never collide. The same
//! prepared shape is shared by every admitted type substitution; [`PreparedBodyShape::instantiate`]
//! only re-interns local types and recomputes copyability and conventions while
//! preserving every prepared role identity.

mod captures;
mod indexed_calls;
pub(super) use indexed_calls::fresh_indexed_call;

pub(crate) use captures::{reachable_closures, ClosureCandidates};
use captures::{EnvironmentLayout, MemberLayout};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::facts::{GroupRoleId, GROUP_MASK_BITS};
use crate::analysis::limits::DEFAULT_MAX_INLINE_ARRAY_ELEMENTS;
use crate::analysis::partitions::ObservationLabel;
use crate::analysis::query::ExitObligation;
use crate::analysis::shape::{
    ArrayBorrow, BorrowRoles, ContextShape, ContextShapeBuilder, FieldStep, GeneratorFrameSchema,
    GeneratorInternalRoles, IndexedReborrow, LoanOriginSite, MatrixGroupRoles, MatrixRoles,
    MemberKind, MemberPaths, MemberStep, OriginMetadata, OwnershipConvention, ResultExit,
    ResumeRoles, SelectionRecord, SplitAtRoles, StorageOriginSite, ViewStart,
};
use crate::ids::{
    AllocationRoleId, BlockId, BodyId, BoundaryPortId, DomainPortId, GenericParamId, Idx,
    LoanOriginId, LoanRoleId, LocalId, PlaceId, ProgramPoint, SelectionId, SignatureId, SlotId,
    StorageOriginId, StorageRoleId, TypeId, VariantId,
};
use crate::mir::{
    build_cleanup_sets, AggregateKind, BodyKind, CallTarget, CleanupSetTable, Constant,
    ConstantPool, FrameLayouts, LocalRole, OperationKind, Place, Projection, TerminatorKind,
    TypedBody,
};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::interner::{TypeInterner, TypeSubstitution};
use crate::types::prelude::IntrinsicKind;
use crate::types::{InternalType, RefMode, TypeKind};

/// Fallback for erased functions without closure metadata and the number
/// of recursive callback positions to reserve for an erased wrapper.
const DEFAULT_ENV_CAPACITY: usize = 64;

/// A structured preparation failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrepareError {
    /// A role domain exhausted its `u32` backing space.
    IdOverflow {
        /// The identifier domain that overflowed.
        kind: &'static str,
    },
    /// The body has no return local.
    MissingReturnLocal {
        /// The malformed body.
        body: BodyId,
    },
    /// A borrow operation names a place that does not belong to the body.
    UnknownPlace {
        /// The malformed body.
        body: BodyId,
        /// The missing place.
        place: PlaceId,
    },
    /// A place names a local that does not belong to the body.
    UnknownLocal {
        /// The malformed body.
        body: BodyId,
        /// The missing local.
        local: LocalId,
    },
    /// The supplied type arguments do not match the signature's generic
    /// parameters.
    GenericArityMismatch {
        /// Declared generic parameter count.
        expected: usize,
        /// Supplied argument count.
        found: usize,
    },
    /// The table does not contain the requested body.
    MissingBody {
        /// The requested body.
        body: BodyId,
    },
    /// An inline array exceeds the preparation resource budget.
    InlineArrayTooLarge {
        /// The declared element count.
        length: u64,
        /// The configured element-count budget.
        limit: usize,
    },
    /// A nested callable layout exceeds the inline storage budget.
    EnvironmentTooLarge,
    /// An instantiation falls outside a narrowed callable layout.
    UnresolvedCapture,
}

impl PrepareError {
    fn overflow(kind: &'static str) -> Self {
        Self::IdOverflow { kind }
    }
}

impl fmt::Display for PrepareError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PrepareError::IdOverflow { kind } => {
                write!(f, "identifier space exhausted for {kind}")
            }
            PrepareError::MissingReturnLocal { body } => {
                write!(f, "body {body} has no return local")
            }
            PrepareError::UnknownPlace { body, place } => {
                write!(f, "body {body} has no place {place}")
            }
            PrepareError::UnknownLocal { body, local } => {
                write!(f, "body {body} has no local {local}")
            }
            PrepareError::GenericArityMismatch { expected, found } => {
                write!(
                    f,
                    "generic instantiation expects {expected} argument(s), found {found}"
                )
            }
            PrepareError::MissingBody { body } => {
                write!(f, "prepared body table has no shape for {body}")
            }
            PrepareError::InlineArrayTooLarge { length, limit } => write!(
                f,
                "inline array length {length} exceeds preparation limit {limit}"
            ),
            PrepareError::UnresolvedCapture => {
                f.write_str("the prepared callback layout does not cover this type argument")
            }
            PrepareError::EnvironmentTooLarge => {
                f.write_str("closure capture fields exceed the inline storage preparation limit")
            }
        }
    }
}

impl std::error::Error for PrepareError {}

#[derive(Copy, Clone, Debug, Default)]
struct RoleCounts {
    slot: u64,
    storage: u64,
    allocation: u64,
    loan: u64,
    loan_origin: u64,
    storage_origin: u64,
    domain_port: u64,
    selection: u64,
}

/// Deterministic allocator shared by every prepared body.
///
/// Each body receives a base offset and a minimum reservation (`stride`) in
/// every role domain. IDs allocated for one body therefore cannot collide with
/// IDs allocated for another body, even when their local indices coincide. A
/// body that needs more than `stride` identifiers simply advances the next base
/// past the used range.
#[derive(Clone, Debug)]
pub struct RoleAllocator {
    next: RoleCounts,
    stride: u32,
    literals: Option<(SlotId, StorageRoleId, AllocationRoleId)>,
}

impl RoleAllocator {
    /// Reserve roles for later field and recursive layouts after the prepared roles.
    fn reserve_shape_fields(&mut self, shape: &ContextShape) {
        for (slot, footprint) in shape.slot_footprints() {
            self.next.slot = self.next.slot.max(slot.raw_u64() + 1);
            for storage in footprint {
                self.next.storage = self.next.storage.max(storage.raw_u64() + 1);
            }
        }
        // Internal and resume loans have origins but no reference mode.
        let modes = shape.loan_modes().keys().next_back();
        let origins = shape.loan_origins().keys().next_back();
        if let Some(loan) = modes.max(origins) {
            self.next.loan = self.next.loan.max(loan.raw_u64() + 1);
        }
        if let Some(frame) = shape.generator_frame_schema() {
            self.next.slot = self.next.slot.max(frame.yielded_slot.raw_u64() + 1);
        }
        if let Some(storage) = shape.storage_origins().keys().next_back() {
            self.next.storage = self.next.storage.max(storage.raw_u64() + 1);
        }
        for allocation in shape.storage_allocations().values() {
            self.next.allocation = self.next.allocation.max(allocation.raw_u64() + 1);
        }
    }

    /// Create an allocator with a one-identifier minimum reservation.
    pub const fn new() -> Self {
        Self::with_stride(1)
    }

    /// Create an allocator with an explicit minimum per-body reservation.
    pub const fn with_stride(stride: u32) -> Self {
        Self {
            next: RoleCounts {
                slot: 0,
                storage: 0,
                allocation: 0,
                loan: 0,
                loan_origin: 0,
                storage_origin: 0,
                domain_port: 0,
                selection: 0,
            },
            stride,
            literals: None,
        }
    }

    /// Begin allocating roles for the next body.
    pub fn begin_body(&mut self) -> BodyRoleAllocator<'_> {
        BodyRoleAllocator {
            allocator: self,
            used: RoleCounts::default(),
        }
    }
}

impl Default for RoleAllocator {
    fn default() -> Self {
        Self::new()
    }
}

/// Per-body role allocation scope.
///
/// The borrow prevents a second body from starting before this one is
/// committed. Call [`BodyRoleAllocator::finish`] to commit the reservation.
pub struct BodyRoleAllocator<'a> {
    allocator: &'a mut RoleAllocator,
    used: RoleCounts,
}

impl BodyRoleAllocator<'_> {
    /// Allocate the next slot ID for this body.
    pub fn alloc_slot(&mut self) -> Result<SlotId, PrepareError> {
        allocate_id(self.allocator.next.slot, &mut self.used.slot)
    }

    /// Allocate the next storage role ID for this body.
    pub fn alloc_storage_role(&mut self) -> Result<StorageRoleId, PrepareError> {
        allocate_id(self.allocator.next.storage, &mut self.used.storage)
    }

    /// Allocate the next allocation role ID for this body.
    pub fn alloc_allocation_role(&mut self) -> Result<AllocationRoleId, PrepareError> {
        allocate_id(self.allocator.next.allocation, &mut self.used.allocation)
    }

    /// Allocate the next loan role ID for this body.
    pub fn alloc_loan_role(&mut self) -> Result<LoanRoleId, PrepareError> {
        allocate_id(self.allocator.next.loan, &mut self.used.loan)
    }

    /// Allocate the next loan origin ID for this body.
    pub fn alloc_loan_origin(&mut self) -> Result<LoanOriginId, PrepareError> {
        allocate_id(self.allocator.next.loan_origin, &mut self.used.loan_origin)
    }

    /// Allocate the next storage origin ID for this body.
    pub fn alloc_storage_origin(&mut self) -> Result<StorageOriginId, PrepareError> {
        allocate_id(
            self.allocator.next.storage_origin,
            &mut self.used.storage_origin,
        )
    }

    /// Allocate the next domain port ID for this body.
    pub fn alloc_domain_port(&mut self) -> Result<DomainPortId, PrepareError> {
        allocate_id(self.allocator.next.domain_port, &mut self.used.domain_port)
    }

    /// Allocate the next fixed selection role for this body.
    pub fn alloc_selection(&mut self) -> Result<SelectionId, PrepareError> {
        allocate_id(self.allocator.next.selection, &mut self.used.selection)
    }

    /// Commit this body's reservation and return to the shared allocator.
    pub fn finish(self) {
        let stride = u64::from(self.allocator.stride);
        let advance = |next: &mut u64, used: u64| {
            *next = next
                .saturating_add(used.max(stride))
                .min(u64::from(u32::MAX) + 1);
        };
        let next = &mut self.allocator.next;
        advance(&mut next.slot, self.used.slot);
        advance(&mut next.storage, self.used.storage);
        advance(&mut next.allocation, self.used.allocation);
        advance(&mut next.loan, self.used.loan);
        advance(&mut next.loan_origin, self.used.loan_origin);
        advance(&mut next.storage_origin, self.used.storage_origin);
        advance(&mut next.domain_port, self.used.domain_port);
        advance(&mut next.selection, self.used.selection);
    }
}

fn allocate_id<I: Idx>(base: u64, used: &mut u64) -> Result<I, PrepareError> {
    let raw = base.saturating_add(*used);
    if raw > u64::from(u32::MAX) {
        return Err(PrepareError::overflow(I::KIND));
    }
    *used += 1;
    Ok(I::from_raw(raw))
}

/// One prepared body shape and its boundary metadata.
///
/// Role IDs in `shape` are globally unique. Instantiation keeps them identical
/// so callers can share a callee body without cloning MIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedBodyShape {
    /// The body this shape describes.
    pub body: BodyId,
    /// The prepared context shape.
    pub shape: ContextShape,
    /// Parameter slots in signature order.
    pub parameter_slots: Vec<SlotId>,
    /// Parameter reference modes in signature order.
    pub parameter_modes: Vec<Option<RefMode>>,
    /// The slot that carries the ordinary result.
    pub return_slot: SlotId,
    /// Generic parameters in declaration order.
    pub generic_params: Vec<GenericParamId>,
    /// Body-local type per slot, used for instantiation.
    pub local_types: BTreeMap<SlotId, TypeId>,
}

pub(super) struct InputLayout {
    pub shape: ContextShape,
    pub grants: Vec<(SlotId, SlotId, BorrowRoles)>,
}

impl PreparedBodyShape {
    /// Resolve the locals of one generator instantiation. A type argument can
    /// occur inside a saved value or only behind a borrowed parameter.
    pub(super) fn frame_local_types<'a>(
        &'a self,
        types: &'a TypeInterner,
        arguments: &[TypeId],
    ) -> impl Iterator<Item = (SlotId, Option<TypeId>)> + 'a {
        let bindings = self
            .generic_params
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect();
        self.shape.direct_locals().values().map(move |&slot| {
            (
                slot,
                concrete_capture_type(types, self.local_types[&slot], &bindings),
            )
        })
    }

    /// Pair the boundary metadata with an instantiated layout. The generic
    /// layout can be much larger than the metadata and stays in the table.
    pub(super) fn with_shape(&self, shape: ContextShape) -> Self {
        Self {
            body: self.body,
            shape,
            parameter_slots: self.parameter_slots.clone(),
            parameter_modes: self.parameter_modes.clone(),
            return_slot: self.return_slot,
            generic_params: self.generic_params.clone(),
            local_types: self.local_types.clone(),
        }
    }

    /// Give a standalone function the initialized referents that an ordinary
    /// call imports from its caller. Referents outlive the entry frame.
    /// An exclusive argument has its own target. The checker can treat
    /// shared inputs independently because they permit no writes.
    pub(super) fn bind_root_inputs(
        &self,
        entry: &mut ContextShape,
        types: &TypeInterner,
        definitions: &Definitions,
        allocator: &mut RoleAllocator,
        schema: &mut std::sync::Arc<ContextShape>,
    ) -> Result<(), PrepareError> {
        if self.parameter_modes.iter().all(Option::is_none) {
            return Ok(());
        }
        let inputs = self.input_layout(types, definitions, allocator)?;
        entry.bind_root_inputs(&inputs.shape, inputs.grants);
        std::sync::Arc::make_mut(schema).merge_foreign_field_schema(&inputs.shape);
        entry.share_foreign_schema(schema.clone());
        Ok(())
    }

    pub(super) fn input_layout(
        &self,
        types: &TypeInterner,
        definitions: &Definitions,
        allocator: &mut RoleAllocator,
    ) -> Result<InputLayout, PrepareError> {
        let inputs = self
            .parameter_slots
            .iter()
            .filter_map(|&slot| Some((slot, *self.local_types.get(&slot)?)));
        self.referent_layout(inputs, types, definitions, allocator)
    }

    /// Give each reference a distinct target and a grant of the declared mode.
    pub(super) fn referent_layout(
        &self,
        references: impl IntoIterator<Item = (SlotId, TypeId)>,
        types: &TypeInterner,
        definitions: &Definitions,
        allocator: &mut RoleAllocator,
    ) -> Result<InputLayout, PrepareError> {
        let mut roles = allocator.begin_body();
        let mut builder = ContextShape::builder();
        builder.shape.closure_candidates = self.shape.closure_candidates.clone();
        let mut loans = Vec::new();
        let mut layout = BTreeMap::new();
        let mut groups = 0;
        for (holder, reference) in references {
            let Some(&TypeKind::Reference { mode, target: ty }) = types.get(reference) else {
                continue;
            };
            let target = roles.alloc_slot()?;
            let storage = roles.alloc_storage_role()?;
            let allocation = roles.alloc_allocation_role()?;
            let loan = roles.alloc_loan_role()?;
            layout.insert(target, ty);
            builder = builder
                .slot_footprint(target, [storage])
                .storage_allocation(storage, allocation);
            builder = InlineFields::new(
                types,
                definitions,
                &mut roles,
                &mut layout,
                &ArrayLayout::default(),
                &mut groups,
            )
            .allocate(builder, target, target, ty, &[])?;
            builder.shape.record_loan_mode(loan, mode);
            let grant = BorrowRoles::new(loan, allocation, vec![storage]);
            loans.push((holder, target, grant));
        }
        roles.finish();
        let mut shape = finish_shape(builder, &layout, self.return_slot, definitions, types);
        shape.field_value_types.extend(layout);
        Ok(InputLayout {
            shape,
            grants: loans,
        })
    }

    /// Blocks that can execute for an arbitrary entry to this body.
    /// Only caller-independent constants and aborts can exclude an edge.
    pub(crate) fn possible_blocks(&self, body: &TypedBody) -> BTreeSet<BlockId> {
        let mut reached = BTreeSet::new();
        let mut pending = vec![body.entry];
        while let Some(id) = pending.pop() {
            if !reached.insert(id) {
                continue;
            }
            let block = &body.blocks[id];
            let point = ProgramPoint::terminator(id, block.operations.len() as u32);
            if self.shape.intrinsic_kind(point) == Some(IntrinsicKind::Abort) {
                continue;
            }
            let term = &block.terminator.kind;
            if let TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } = term
            {
                let known = match condition {
                    crate::mir::Operand::Local(local) => self.shape.branch_constant(*local),
                    crate::mir::Operand::Constant(id) => {
                        self.shape.boolean_literals.get(id).copied()
                    }
                };
                if let Some(value) = known {
                    pending.push(if value { *then_block } else { *else_block });
                    continue;
                }
            }
            pending.extend(crate::mir::successors(term));
        }
        reached
    }

    /// The reserved internal self-loan roles, when this is a generator body.
    pub fn generator_internal_roles(&self) -> Option<&GeneratorInternalRoles> {
        self.shape.generator_internal_roles()
    }

    /// The reserved internal self-loan role of a generator body.
    pub fn generator_internal_loan(&self) -> Option<LoanRoleId> {
        self.shape.generator_internal_loan()
    }

    /// Apply one generic substitution and return a fresh context shape.
    ///
    /// Role IDs are preserved exactly. Copyability and reference conventions
    /// are recomputed from the substituted local types. The arity must match
    /// [`PreparedBodyShape::generic_params`].
    pub fn instantiate(
        &self,
        type_args: &[TypeId],
        types: &mut TypeInterner,
        definitions: &Definitions,
    ) -> Result<ContextShape, PrepareError> {
        let mut fields = RoleAllocator::new();
        fields.reserve_shape_fields(&self.shape);
        self.instantiate_with_fields(type_args, types, definitions, &mut fields)
    }

    pub(super) fn instantiate_with_fields(
        &self,
        type_args: &[TypeId],
        types: &mut TypeInterner,
        definitions: &Definitions,
        fields: &mut RoleAllocator,
    ) -> Result<ContextShape, PrepareError> {
        if type_args.len() != self.generic_params.len() {
            return Err(PrepareError::GenericArityMismatch {
                expected: self.generic_params.len(),
                found: type_args.len(),
            });
        }
        if type_args.is_empty() {
            return Ok(self.shape.clone());
        }

        // A caller can enter through a generic adapter. Check the facts
        // used to exclude incompatible captures before trusting its layout.
        if !self
            .generic_params
            .iter()
            .zip(type_args)
            .all(|(param, ty)| self.shape.closure_candidates.admits(param, ty))
        {
            return Err(PrepareError::UnresolvedCapture);
        }

        // The prepared shape already contains every body-local identity and
        // observation. Only type-dependent facts and the entry state change.
        let mut builder = self.shape.clone().into_builder();
        let substitution = TypeSubstitution::from_pairs(
            self.generic_params
                .iter()
                .copied()
                .zip(type_args.iter().copied()),
        );
        for (&place, &ty) in self.shape.place_value_types() {
            let ty = types.substitute(ty, &substitution);
            let copyable = crate::types::properties::is_copyable_shape(definitions, types, ty);
            builder = builder
                .place_value_type(place, ty)
                .place_copyable(place, copyable);
        }
        for element in builder.shape.element_places.values_mut() {
            element.element_type = types.substitute(element.element_type, &substitution);
        }
        for borrow in builder.shape.array_payload_borrows.values_mut() {
            borrow.container = borrow
                .container
                .map(|ty| types.substitute(ty, &substitution));
        }
        for ty in builder.shape.field_value_types.values_mut() {
            *ty = types.substitute(*ty, &substitution);
        }
        for paths in builder.shape.box_dereferences.values_mut() {
            for ty in paths.values_mut() {
                *ty = types.substitute(*ty, &substitution);
            }
        }
        // A resume matches its frame's constructor by body and concrete
        // type arguments. Substitute the enclosing generics on both sides.
        for resume in builder.shape.resumes.values_mut() {
            for ty in &mut resume.type_arguments {
                *ty = types.substitute(*ty, &substitution);
            }
        }
        let mut layout_types: BTreeMap<_, _> = self
            .local_types
            .iter()
            .map(|(&slot, &ty)| (slot, types.substitute(ty, &substitution)))
            .collect();

        // A generic local can become an enum only after substitution.
        // Give it the same tag observation as an explicitly typed local.
        // Otherwise moving an optional resource through T joins the unit
        // variant with its initialized payload before the caller can match.
        for (&local, &slot) in self.shape.direct_locals() {
            if self.shape.variant_position_for_slot(slot).is_none() {
                if let Some(labels) =
                    variant_labels_for_type(types, definitions, layout_types[&slot])
                {
                    builder = builder.variant_observation(local, slot, labels);
                }
            }
        }
        for (index, slot) in self.parameter_slots.iter().copied().enumerate() {
            let mode = layout_types
                .get(&slot)
                .and_then(|ty| reference_mode(types, *ty))
                .or_else(|| self.parameter_modes.get(index).copied().flatten());
            let convention = builder
                .shape
                .slot_convention(slot)
                .unwrap_or(OwnershipConvention::OrdinaryValue);
            builder = builder.parameter(slot, convention, mode);
            if matches!(mode, Some(RefMode::Exclusive)) {
                let port = BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
                if !self
                    .shape
                    .exit_obligations()
                    .iter()
                    .any(|obligation| obligation.port == port)
                {
                    builder = builder.exit_obligation(ExitObligation::new(port, slot));
                }
            }
        }

        // Generic slots have no concrete inline fields before substitution.
        // Keep the root IDs and allocate the missing layout once per instance.
        let mut roles = fields.begin_body();
        let arrays = ArrayLayout::default();
        let mut next_group = self
            .shape
            .group_roles()
            .values()
            .map(|role| role.raw() + 1)
            .max()
            .unwrap_or(0);
        for (&slot, &ty) in &self.local_types {
            let concrete = layout_types[&slot];
            if concrete == ty {
                continue;
            }
            // A known function signature already has a bounded environment.
            // Substituting its parameters must not restart the layout at each leaf.
            if env_bearing_value_type(types, definitions, concrete)
                && !env_bearing_value_type(types, definitions, ty)
                && !self.shape.env_fields().contains_key(&slot)
            {
                let layout = EnvironmentLayout::for_value(
                    types,
                    definitions,
                    &self.shape.closure_candidates,
                    concrete,
                    None,
                    0,
                )?;
                layout.allocate(slot, &mut roles, &mut builder, &mut layout_types)?;
            }
            if !self.shape.field_children(slot).is_empty() {
                continue;
            }
            let path = self.shape.field_path(slot);
            let base = path.map_or(slot, |p| p.base);
            let prefix = path.map_or(&[][..], |p| p.steps.as_slice());
            builder = InlineFields::new(
                types,
                definitions,
                &mut roles,
                &mut layout_types,
                &arrays,
                &mut next_group,
            )
            .allocate(builder, base, slot, concrete, prefix)?;
        }
        roles.finish();
        Ok(finish_shape(
            builder,
            &layout_types,
            self.return_slot,
            definitions,
            types,
        ))
    }
}

/// References and callbacks travel along structural paths. A box shares
/// its payload's slot. A second collection needs its own selector, and
/// protocol obligations cannot be split across possible members.
pub(super) fn member_kind(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> MemberKind {
    use crate::types::TypeDefKind;
    let mut kind = MemberKind::Independent;
    let mut pending = vec![(ty, true)];
    let mut seen = BTreeSet::new();
    while let Some((ty, structural)) = pending.pop() {
        if !seen.insert((ty, structural)) {
            continue;
        }
        match types.get(ty) {
            Some(TypeKind::Bool | TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Void) => {}
            Some(TypeKind::Reference { .. } | TypeKind::Function(_) | TypeKind::Closure { .. })
                if structural =>
            {
                kind = MemberKind::Projected;
            }
            Some(TypeKind::InlineArray { element, .. }) => pending.push((*element, false)),
            Some(TypeKind::Tuple(fields)) => {
                pending.extend(fields.iter().map(|&t| (t, structural)))
            }
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                let Some(def) = definitions.type_def(*definition) else {
                    return MemberKind::Opaque;
                };
                match &def.kind {
                    TypeDefKind::Builtin(BuiltinType::Box) => {
                        pending.extend(arguments.iter().map(|&t| (t, structural)));
                        continue;
                    }
                    TypeDefKind::Builtin(BuiltinType::Array | BuiltinType::Shared) => {
                        pending.extend(arguments.iter().map(|&t| (t, false)));
                        continue;
                    }
                    TypeDefKind::Struct { .. } | TypeDefKind::Enum { .. } => {}
                    _ => return MemberKind::Opaque,
                }
                for field in stored_field_types(types, def, arguments) {
                    let Some(concrete) = field else {
                        return MemberKind::Opaque;
                    };
                    pending.push((concrete, structural));
                }
            }
            _ => return MemberKind::Opaque,
        }
    }
    kind
}

/// Give a borrowed input the same properties as an ordinary local.
fn slot_properties(
    mut builder: ContextShapeBuilder,
    slot: SlotId,
    ty: TypeId,
    definitions: &Definitions,
    types: &TypeInterner,
) -> ContextShapeBuilder {
    if let Some(element) = sequence_element_type(types, definitions, ty) {
        builder.shape.sequence_elements.insert(slot, element);
    }
    let copyable = crate::types::properties::is_copyable_shape(definitions, types, ty);
    let convention =
        if reference_mode(types, ty).is_some() || builder.shape.env_parameter() == Some(slot) {
            OwnershipConvention::Reference
        } else {
            OwnershipConvention::OrdinaryValue
        };
    builder
        .copyable(slot, copyable)
        .convention(slot, convention)
}

/// Apply the same type properties to locals, structural fields and captures
/// at preparation time and after generic substitution.
fn finish_shape(
    mut builder: ContextShapeBuilder,
    slot_types: &BTreeMap<SlotId, TypeId>,
    return_slot: SlotId,
    definitions: &Definitions,
    types: &TypeInterner,
) -> ContextShape {
    // A projected place can have a narrower type than the array slot
    // that owns its storage. Classify each type after substitution.
    let mut kinds = BTreeMap::new();
    let mut classify = |ty| {
        *kinds
            .entry(ty)
            .or_insert_with(|| member_kind(types, definitions, ty))
    };
    builder.shape.member_kinds = builder
        .shape
        .place_value_types()
        .values()
        .copied()
        .map(|ty| (ty, classify(ty)))
        .collect();
    builder.shape.row_view_types = builder
        .shape
        .member_kinds
        .keys()
        .copied()
        .filter(|&ty| nominal_builtin(types, definitions, ty) == Some(BuiltinType::RowView))
        .collect();
    let mut is_independent = |ty| classify(ty) == MemberKind::Independent;
    builder.shape.independent_result = slot_types
        .get(&return_slot)
        .is_some_and(|&ty| is_independent(ty));
    for projection in builder.shape.indexed_reborrows.values_mut() {
        projection.independent = match slot_types
            .get(&projection.holder)
            .and_then(|&ty| types.get(ty))
        {
            Some(TypeKind::Reference { target, .. }) => is_independent(*target),
            _ => false,
        };
    }
    let mut array_layouts = BTreeMap::new();
    for (&slot, &ty) in slot_types {
        builder = slot_properties(builder, slot, ty, definitions, types);
        if let Some(TypeKind::Reference { target, mode }) = types.get(ty) {
            if *mode == RefMode::Exclusive
                && nominal_builtin(types, definitions, *target) == Some(BuiltinType::Array)
            {
                builder.shape.array_referents.insert(
                    slot,
                    super::shape::ArrayReferent {
                        ty: *target,
                        independent: is_independent(*target),
                    },
                );
            }
            if !matches!(types.get(*target), None | Some(TypeKind::Parameter(_)))
                && !matches!(
                    nominal_builtin(types, definitions, *target),
                    Some(BuiltinType::Array | BuiltinType::Box)
                )
            {
                builder.shape.non_handle_references.insert(slot);
            }
        }
        if let Some(TypeKind::Nominal { definition, .. }) = types.get(ty) {
            if definitions.destructor(*definition).is_some()
                && definitions
                    .type_def(*definition)
                    .is_some_and(|def| def.fields().is_some())
            {
                builder.shape.destructor_records.insert(slot, ty);
            }
        }
        if let Some((element, _)) = array_shape(types, definitions, ty) {
            let (depth, paths) = array_layouts.entry(ty).or_insert_with(|| {
                let mut depth = 0;
                let mut item = ty;
                while let Some((inner, None)) = array_shape(types, definitions, item) {
                    depth += 1;
                    item = inner;
                }
                let paths =
                    MemberLayout::array_paths(types, definitions, element).unwrap_or_else(|| {
                        // A large record need not discard the ordinary
                        // guarantees about consecutive array indices.
                        MemberPaths {
                            arrays: (1..depth)
                                .map(|level| vec![MemberStep::Each; level as usize - 1])
                                .collect(),
                            ..Default::default()
                        }
                    });
                (depth, std::sync::Arc::new(paths))
            });
            if *depth > 0
                || !paths.arrays.is_empty()
                || !paths.callbacks.is_empty()
                || !paths.references.is_empty()
            {
                builder = builder.array_layout(slot, *depth, Some(ty), paths.clone());
            }
        }
        builder = match nominal_builtin(types, definitions, ty) {
            Some(BuiltinType::Claim) => builder.claim_slot(slot),
            Some(BuiltinType::Matrix) => builder.matrix_slot(slot),
            Some(BuiltinType::RowView) => builder.row_view_slot(slot),
            Some(BuiltinType::Box) => {
                builder.box_with_chain(slot, box_chain(types, definitions, ty).collect())
            }
            _ => builder,
        };
    }
    // A nested unit variant, such as None in Result<Option<&T>, E>,
    // has no payload presence facts. Losing its tag at a call boundary
    // would fabricate a Some path before any reference has been returned.
    // Track structural carriers above references and explicitly borrowed
    // enum fields. The latter need the same tags in intermediate aggregates,
    // e.g. a tuple moved into a binding before one field is borrowed.
    let borrowed: BTreeSet<_> = builder
        .shape
        .borrows()
        .values()
        .flat_map(|roles| roles.storage.iter().copied())
        .collect();
    let mut borrowed_types = BTreeSet::new();
    let mut ancestors = BTreeSet::new();
    for (&slot, &ty) in slot_types {
        if builder.shape.is_field_slot(slot)
            && builder
                .shape
                .footprint(slot)
                .iter()
                .any(|s| borrowed.contains(s))
        {
            borrowed_types.insert(ty);
        }
        if reference_mode(types, ty).is_none()
            && !matches!(
                types.get(ty),
                Some(TypeKind::Function(_) | TypeKind::Closure { .. })
            )
            && !matches!(
                nominal_builtin(types, definitions, ty),
                Some(BuiltinType::Task | BuiltinType::TaskGroup | BuiltinType::Claim)
            )
        {
            continue;
        }
        // A length-erased array stores projected reference fields on its
        // member summaries. An enclosing enum still selects the array,
        // including the case where a unit variant owns no array at all.
        let mut current = builder.shape.summary_owner(slot).unwrap_or(slot);
        while let Some(parent) = builder.shape.field_parent(current) {
            if builder
                .shape
                .field_path(current)
                .and_then(|path| path.steps.last())
                .is_some_and(|step| step.variant().is_some())
            {
                builder.shape.resource_payloads.insert(current);
            }
            if !ancestors.insert(parent) {
                break;
            }
            current = parent;
        }
    }
    for (&slot, &ty) in slot_types {
        if builder.shape.field_path(slot).is_some_and(|path| {
            path.steps
                .iter()
                .any(|step| matches!(step, FieldStep::Element(_)))
        }) {
            continue;
        }
        // One position per container, never one per array element. The
        // array label is known only when every member has the same tag.
        let observed = match types.get(ty) {
            Some(TypeKind::InlineArray { element, .. }) => *element,
            Some(TypeKind::Nominal { arguments, .. })
                if matches!(
                    nominal_builtin(types, definitions, ty),
                    Some(BuiltinType::Box | BuiltinType::Array)
                ) =>
            {
                let Some(&element) = arguments.first() else {
                    continue;
                };
                element
            }
            _ if builder.shape.is_field_slot(slot)
                && (ancestors.contains(&slot) || borrowed_types.contains(&ty)) =>
            {
                ty
            }
            _ => continue,
        };
        if observed != ty && !ancestors.contains(&slot) {
            // An erased array has no element slots. Its declared element
            // type can still expose references, including through a generic
            // parameter. Scalar-only instruction arrays need no partition.
            let Some(TypeKind::Nominal {
                definition,
                arguments,
            }) = types.get(observed)
            else {
                continue;
            };
            let Some(variants) = definitions.type_def(*definition).and_then(|d| d.variants())
            else {
                continue;
            };
            if !arguments
                .iter()
                .chain(variants.iter().flat_map(|v| &v.payload))
                .any(|&t| reference_mode(types, t).is_some())
            {
                continue;
            }
        }
        if let Some(labels) = variant_labels_for_type(types, definitions, observed) {
            builder.shape.observe_field_tag(slot, labels);
        }
    }
    let mut shape = builder.build();
    super::thread::prepare(
        &mut shape,
        slot_types.iter().map(|(&slot, &ty)| (slot, ty)),
        definitions,
        types,
    );
    shape
}

fn closure_generic_params(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
) -> Vec<GenericParamId> {
    let mut params = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for (_, declaration) in body.iter_locals() {
        collect_type_generic_params(types, declaration.ty, &mut params, &mut seen);
    }
    // A capture can require a concrete destructor even when the closure
    // body never reads the value and no local mentions its type.
    for index in 0..definitions.closure_capture_count(body.id).unwrap_or(0) {
        if let Some(ty) = definitions.closure_capture_type(body.id, index as u32) {
            collect_type_generic_params(types, ty, &mut params, &mut seen);
        }
    }
    params.into_iter().collect()
}

fn collect_type_generic_params(
    types: &TypeInterner,
    ty: TypeId,
    params: &mut BTreeSet<GenericParamId>,
    seen: &mut BTreeSet<TypeId>,
) {
    if !seen.insert(ty) {
        return;
    }
    match types.get(ty) {
        Some(TypeKind::Parameter(parameter)) => {
            params.insert(*parameter);
        }
        Some(TypeKind::Tuple(elements)) => {
            for element in elements {
                collect_type_generic_params(types, *element, params, seen);
            }
        }
        Some(TypeKind::InlineArray { element, .. }) | Some(TypeKind::Slice { element }) => {
            collect_type_generic_params(types, *element, params, seen);
        }
        Some(TypeKind::Reference { target, .. }) => {
            collect_type_generic_params(types, *target, params, seen);
        }
        Some(TypeKind::Nominal { arguments, .. }) => {
            for argument in arguments {
                collect_type_generic_params(types, *argument, params, seen);
            }
        }
        Some(TypeKind::Function(signature)) => {
            if let Some(signature) = types.callable(*signature) {
                for parameter in &signature.parameters {
                    collect_type_generic_params(types, parameter.passing_type, params, seen);
                }
                collect_type_generic_params(types, signature.result, params, seen);
            }
        }
        Some(TypeKind::Closure { arguments, .. })
        | Some(TypeKind::GeneratorFrame { arguments, .. }) => {
            for argument in arguments {
                collect_type_generic_params(types, *argument, params, seen);
            }
        }
        _ => {}
    }
}

/// The structural child path of a place, or `None` when the place contains a
/// dereference, dynamic index, or subslice that stops the finite inline layout.
fn structural_field_steps(
    place: &crate::mir::Place,
    constant_indices: &BTreeMap<LocalId, u64>,
) -> Option<Vec<FieldStep>> {
    place
        .iter_projections()
        .map(|projection| match projection {
            Projection::Field(field) => Some(FieldStep::Field(*field)),
            Projection::TupleField(index) => Some(FieldStep::Tuple(*index)),
            Projection::VariantPayload(variant, index) => {
                Some(FieldStep::VariantPayload(*variant, *index))
            }
            Projection::Index(local) | Projection::IndexCursor(local) => {
                constant_indices.get(local).copied().map(FieldStep::Element)
            }
            Projection::Dereference | Projection::Subslice { .. } => None,
        })
        .collect()
}

/// Structural field steps before the first dereference, dynamic index, or
/// subslice. A projected field prefix remains the storage container for a
/// following slice/index operation, so `p.b[..]` names the `p.b` field rather
/// than the whole `p` aggregate.
fn structural_prefix_steps(
    place: &crate::mir::Place,
    constant_indices: &BTreeMap<LocalId, u64>,
) -> Option<Vec<FieldStep>> {
    let mut steps = Vec::new();
    for projection in place.iter_projections() {
        match projection {
            Projection::Field(field) => steps.push(FieldStep::Field(*field)),
            Projection::TupleField(index) => steps.push(FieldStep::Tuple(*index)),
            Projection::VariantPayload(variant, index) => {
                steps.push(FieldStep::VariantPayload(*variant, *index));
            }
            Projection::Index(local) | Projection::IndexCursor(local) => {
                match constant_indices.get(local).copied() {
                    Some(index) => steps.push(FieldStep::Element(index)),
                    None => break,
                }
            }
            Projection::Dereference | Projection::Subslice { .. } => break,
        }
    }
    Some(steps)
}

/// An erased index loses its structural suffix. Keep the enclosing array
/// so indexed dispatch can select a member of that array.
fn structural_slot(
    shape: &ContextShape,
    root: SlotId,
    path: &Place,
    constants: &BTreeMap<LocalId, u64>,
) -> SlotId {
    let steps = structural_prefix_steps(path, constants).unwrap_or_default();
    let mut prefix = steps.as_slice();
    loop {
        if let Some(field) = shape.field_slot(root, prefix) {
            return field;
        }
        let Some(index) = prefix.iter().rposition(|step| step.element().is_some()) else {
            return root;
        };
        prefix = &prefix[..index];
    }
}

/// Resolve the array slot and constant index of the terminal indexed element.
fn element_place_details(
    place: &crate::mir::Place,
    root_slot: SlotId,
    shape: &ContextShape,
    constant_indices: &BTreeMap<LocalId, u64>,
) -> (SlotId, Option<u64>) {
    let Some((position, index_local)) = place
        .projections
        .iter()
        .enumerate()
        .filter_map(|(position, projection)| match projection {
            Projection::Index(local) | Projection::IndexCursor(local) => Some((position, *local)),
            _ => None,
        })
        .next_back()
    else {
        return (root_slot, None);
    };
    let index = constant_indices.get(&index_local).copied();
    let prefix = Place::new(place.base, place.projections[..position].to_vec());
    let container = structural_field_steps(&prefix, constant_indices)
        .filter(|steps| !steps.is_empty())
        .and_then(|steps| shape.field_slot(root_slot, &steps))
        .unwrap_or(root_slot);
    (container, index)
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum Scalar {
    Int(u128),
    Bool(bool),
}

impl Scalar {
    fn constant(constants: Option<&ConstantPool>, id: crate::ids::ConstantId) -> Option<Self> {
        match constants?.get(id)? {
            Constant::Bool(value) => Some(Self::Bool(*value)),
            Constant::Int { bits, .. } => Some(Self::Int(*bits)),
            _ => None,
        }
    }
}

#[derive(Copy, Clone, Debug)]
enum LocalWriteSource {
    Constant(Scalar),
    Local(LocalId),
    Equality(crate::mir::Operand, crate::mir::Operand, bool),
    Not(crate::mir::Operand),
    Other,
}

fn direct_local_of_place(body: &TypedBody, place: PlaceId) -> Option<LocalId> {
    let place = body.place(place)?;
    place.is_direct().then_some(place.base)
}

/// Collect every whole-local write and classify its source.
fn local_write_sources(
    body: &TypedBody,
    constants: Option<&ConstantPool>,
) -> BTreeMap<LocalId, Vec<LocalWriteSource>> {
    let mut sources: BTreeMap<LocalId, Vec<LocalWriteSource>> = BTreeMap::new();
    let mut record = |local: LocalId, source: LocalWriteSource| {
        sources.entry(local).or_default().push(source);
    };
    // Parameters and closure environment ports start with an arbitrary caller
    // value. That implicit entry write is unknown and must participate in the
    // fixed point; otherwise a literal written on only one path can masquerade
    // as the local's global constant value.
    for (local, declaration) in body.iter_locals() {
        if matches!(
            declaration.role,
            LocalRole::Parameter | LocalRole::Environment
        ) {
            record(local, LocalWriteSource::Other);
        }
    }
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::Constant { value, destination } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        let source = Scalar::constant(constants, *value)
                            .map(LocalWriteSource::Constant)
                            .unwrap_or(LocalWriteSource::Other);
                        record(local, source);
                    }
                }
                OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        let source = direct_local_of_place(body, *source)
                            .map(LocalWriteSource::Local)
                            .unwrap_or(LocalWriteSource::Other);
                        record(local, source);
                    }
                }
                OperationKind::Store {
                    destination,
                    incoming,
                } => {
                    let source = match incoming {
                        crate::mir::Operand::Constant(value) => Scalar::constant(constants, *value)
                            .map(LocalWriteSource::Constant)
                            .unwrap_or(LocalWriteSource::Other),
                        crate::mir::Operand::Local(local) => LocalWriteSource::Local(*local),
                    };
                    record(*destination, source);
                }
                OperationKind::Borrow {
                    source,
                    mode: RefMode::Exclusive,
                    destination,
                } => {
                    // A mutable borrow lets the callee write the local, so it is
                    // not a provable constant after this point.
                    if let Some(local) = direct_local_of_place(body, *source) {
                        record(local, LocalWriteSource::Other);
                    }
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, LocalWriteSource::Other);
                    }
                }
                OperationKind::Binary {
                    op: op @ (crate::mir::BinaryOp::Eq | crate::mir::BinaryOp::Ne),
                    left,
                    right,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(
                            local,
                            LocalWriteSource::Equality(
                                *left,
                                *right,
                                *op == crate::mir::BinaryOp::Eq,
                            ),
                        );
                    }
                }
                OperationKind::Unary {
                    op: crate::mir::UnaryOp::Not,
                    argument,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, LocalWriteSource::Not(*argument));
                    }
                }
                OperationKind::Borrow { destination, .. }
                | OperationKind::Construct { destination, .. }
                | OperationKind::Unary { destination, .. }
                | OperationKind::Binary { destination, .. }
                | OperationKind::Convert { destination, .. } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, LocalWriteSource::Other);
                    }
                }
                OperationKind::ProofStart { .. }
                | OperationKind::ProofAssert { .. }
                | OperationKind::StorageLive(_)
                | OperationKind::CheckPlace(_)
                | OperationKind::StorageDead(_)
                | OperationKind::Drop { .. }
                | OperationKind::Cleanup { .. } => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
            if let Some(local) = direct_local_of_place(body, *destination) {
                record(local, LocalWriteSource::Other);
            }
        }
    }
    sources
}

/// A constant must agree across every definition, including implicit parameter writes.
fn analyze_local_constants(
    sources: &BTreeMap<LocalId, Vec<LocalWriteSource>>,
    constants: Option<&ConstantPool>,
) -> BTreeMap<LocalId, Scalar> {
    let mut values = BTreeMap::new();
    loop {
        let previous = values.len();
        for (local, writes) in sources {
            if values.contains_key(local) {
                continue;
            }
            let operand = |operand| match operand {
                crate::mir::Operand::Constant(id) => Scalar::constant(constants, id),
                crate::mir::Operand::Local(id) => values.get(&id).copied(),
            };
            let evaluate = |write: &LocalWriteSource| match *write {
                LocalWriteSource::Constant(value) => Some(value),
                LocalWriteSource::Local(id) => values.get(&id).copied(),
                LocalWriteSource::Equality(left, right, equal) => {
                    Some(Scalar::Bool((operand(left)? == operand(right)?) == equal))
                }
                LocalWriteSource::Not(input) => match operand(input)? {
                    Scalar::Bool(value) => Some(Scalar::Bool(!value)),
                    _ => None,
                },
                LocalWriteSource::Other => None,
            };
            let mut candidates = writes.iter().map(evaluate);
            if let Some(Some(first)) = candidates.next() {
                if candidates.all(|value| value == Some(first)) {
                    values.insert(*local, first);
                }
            }
        }
        if values.len() == previous {
            return values;
        }
    }
}

/// Recognize a fresh zero test of `len(&array[..])` or `row_count(&rows)`.
/// The comparison must immediately follow the call, with no alternate entry
/// or mutation. A column count says nothing about the number of rows.
fn empty_count_edges(body: &TypedBody, shape: &ContextShape) -> BTreeMap<BlockId, (SlotId, bool)> {
    use crate::mir::{BinaryOp, CleanupReason, Operand};
    let mut edges = BTreeMap::new();
    for (&point, &kind) in shape.intrinsic_kinds() {
        if !matches!(kind, IntrinsicKind::Len | IntrinsicKind::RowCount) {
            continue;
        }
        let block = &body.blocks[point.block];
        let TerminatorKind::Call {
            destination,
            arguments,
            continuation,
            ..
        } = &block.terminator.kind
        else {
            continue;
        };
        let Some(OperationKind::Borrow {
            source,
            mode: RefMode::Shared,
            destination: view,
        }) = block.operations.last().map(|op| &op.kind)
        else {
            continue;
        };
        let Some(view) = direct_local_of_place(body, *view) else {
            continue;
        };
        let sequence = &body.places[*source];
        let Some(root) = shape.direct_local_slot(sequence.base) else {
            continue;
        };
        let whole = match (kind, sequence.projections.as_slice()) {
            (
                IntrinsicKind::Len,
                [Projection::Subslice {
                    start: None,
                    end: None,
                }],
            ) => shape.is_owned_array_slot(root),
            (IntrinsicKind::RowCount, []) => shape.is_row_view_slot(root),
            _ => false,
        };
        if !whole || arguments.first().and_then(|a| a.operand.as_local()) != Some(view) {
            continue;
        }
        let test = &body.blocks[*continuation];
        let TerminatorKind::Branch {
            condition: Operand::Local(condition),
            ..
        } = test.terminator.kind
        else {
            continue;
        };
        let [drop_zero, zero, drop_result, cmp] = test.operations.as_slice() else {
            continue;
        };
        let OperationKind::Constant {
            destination: literal,
            ..
        } = zero.kind
        else {
            continue;
        };
        let OperationKind::Binary {
            op: op @ (BinaryOp::Eq | BinaryOp::Ne),
            left: Operand::Local(lhs),
            right: Operand::Local(rhs),
            destination: result,
        } = cmp.kind
        else {
            continue;
        };
        let overwrite = |target| OperationKind::Drop {
            target,
            reason: CleanupReason::AssignmentOverwrite,
        };
        if drop_zero.kind == overwrite(literal)
            && drop_result.kind == overwrite(result)
            && direct_local_of_place(body, *destination) == Some(lhs)
            && direct_local_of_place(body, literal) == Some(rhs)
            && direct_local_of_place(body, result) == Some(condition)
            && lhs != rhs
            && shape.constant_local(rhs) == Some(0)
            && *continuation != body.entry
        {
            edges.insert(*continuation, (root, op == BinaryOp::Eq));
        }
    }
    if !edges.is_empty() {
        let mut seen = BTreeSet::new();
        for (_, block) in body.iter_blocks() {
            for target in crate::mir::successors(&block.terminator.kind) {
                if !seen.insert(target) {
                    edges.remove(&target);
                }
            }
        }
    }
    edges
}

/// A write that may determine a statically known owned-array length.
#[derive(Copy, Clone, Debug)]
enum LengthSource {
    Constant(u64),
    Local(LocalId),
    Other,
}

/// The element type and fixed length of an array-shaped local type.
fn array_shape(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<(TypeId, Option<u64>)> {
    match types.get(ty)? {
        TypeKind::InlineArray { element, length } => Some((*element, Some(*length))),
        TypeKind::Nominal {
            definition,
            arguments,
        } if definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Array) =>
        {
            arguments.first().copied().map(|element| (element, None))
        }
        _ => None,
    }
}

/// Resolve the prepared element prefix for array-shaped local slots.
///
/// Inline arrays are fixed by their type. Owned arrays inherit a length from a
/// literal construction, a store/copy/move from another known local, or an
/// empty `array()` intrinsic. Push can extend such a prefix at runtime.
fn analyze_array_lengths(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    local_slots: &BTreeMap<LocalId, SlotId>,
    fixed_lengths: &mut BTreeMap<SlotId, u64>,
    updates: &PathUpdates<'_>,
) -> BTreeMap<SlotId, u64> {
    let mut lengths_by_local: BTreeMap<LocalId, u64> = BTreeMap::new();
    let mut sources: BTreeMap<LocalId, Vec<LengthSource>> = BTreeMap::new();
    let mut resizable = BTreeSet::new();
    for (local, declaration) in body.iter_locals() {
        let Some((_, fixed)) = array_shape(types, definitions, declaration.ty) else {
            continue;
        };
        if let Some(length) = fixed {
            lengths_by_local.insert(local, length);
        }
    }
    let mut record = |local: LocalId, source: LengthSource| {
        sources.entry(local).or_default().push(source);
    };
    for (local, declaration) in body.iter_locals() {
        if matches!(
            declaration.role,
            LocalRole::Parameter | LocalRole::Environment
        ) {
            record(local, LengthSource::Other);
        }
    }
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            // A grant to the handle can change the length. A grant to an
            // element or a slice can change values but cannot resize it.
            if let OperationKind::Borrow {
                source,
                mode: RefMode::Exclusive,
                ..
            } = operation.kind
            {
                if let Some(local) = direct_local_of_place(body, source) {
                    resizable.insert(local);
                }
            }
            match &operation.kind {
                OperationKind::Construct {
                    kind,
                    fields,
                    destination,
                } => {
                    let Some(local) = direct_local_of_place(body, *destination) else {
                        continue;
                    };
                    let source = match kind {
                        AggregateKind::Array { .. } => LengthSource::Constant(fields.len() as u64),
                        AggregateKind::InlineArray { length, .. } => {
                            LengthSource::Constant(*length)
                        }
                        _ => LengthSource::Other,
                    };
                    record(local, source);
                }
                OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                } => {
                    let Some(local) = direct_local_of_place(body, *destination) else {
                        continue;
                    };
                    let source = direct_local_of_place(body, *source)
                        .map(LengthSource::Local)
                        .unwrap_or(LengthSource::Other);
                    record(local, source);
                }
                OperationKind::Store {
                    destination,
                    incoming,
                } => {
                    let source = match incoming {
                        crate::mir::Operand::Local(local) => LengthSource::Local(*local),
                        crate::mir::Operand::Constant(_) => LengthSource::Other,
                    };
                    record(*destination, source);
                }
                OperationKind::Constant { destination, .. }
                | OperationKind::Borrow { destination, .. }
                | OperationKind::Unary { destination, .. }
                | OperationKind::Binary { destination, .. }
                | OperationKind::Convert { destination, .. } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, LengthSource::Other);
                    }
                }
                OperationKind::ProofStart { .. }
                | OperationKind::ProofAssert { .. }
                | OperationKind::CheckPlace(_) => {}
                OperationKind::StorageLive(_)
                | OperationKind::StorageDead(_)
                | OperationKind::Drop { .. }
                | OperationKind::Cleanup { .. } => {}
            }
        }
        if let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            destination,
            ..
        } = &block.terminator.kind
        {
            if let Some(local) = direct_local_of_place(body, *destination) {
                let kind = definitions
                    .intrinsic(*intrinsic)
                    .map(|definition| definition.intrinsic_kind);
                let source = match kind {
                    Some(IntrinsicKind::Array) => LengthSource::Constant(0),
                    _ => LengthSource::Other,
                };
                record(local, source);
            }
        } else if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
            if let Some(local) = direct_local_of_place(body, *destination) {
                record(local, LengthSource::Other);
            }
        }
    }

    // Only a grant to the array handle can resize it. A call through an
    // element or slice can change its contents, but preserves the indices.
    for &local in &resizable {
        if body
            .local_type(local)
            .is_some_and(|&ty| nominal_builtin(types, definitions, ty) == Some(BuiltinType::Array))
        {
            updates.visit(local, &[], |source, _| {
                record(
                    local,
                    source.map_or(LengthSource::Other, LengthSource::Local),
                );
            });
        }
    }
    let handles = updates.roots(Place::is_direct);
    let mut poisoned = mutated_array_roots(body, definitions, &handles, |kind, root| {
        matches!(
            kind,
            None | Some(IntrinsicKind::Push | IntrinsicKind::AppendBytes)
        ) && body
            .local_type(root)
            .and_then(|&ty| array_shape(types, definitions, ty))
            .is_some_and(|(element, _)| {
                MemberLayout::for_type(types, definitions, element)
                    .is_none_or(|paths| !paths.is_empty())
            })
    });
    loop {
        let mut changed = false;
        for (local, events) in &sources {
            let Some(ty) = body.local_type(*local).copied() else {
                continue;
            };
            if array_shape(types, definitions, ty)
                .and_then(|(_, fixed)| fixed)
                .is_some()
            {
                continue;
            }
            if poisoned.contains(local) {
                continue;
            }
            if events
                .iter()
                .any(|event| matches!(event, LengthSource::Other))
            {
                poisoned.insert(*local);
                if lengths_by_local.remove(local).is_some() {
                    changed = true;
                }
                continue;
            }
            let mut found: Option<u64> = None;
            let mut unresolved = false;
            let mut conflict = false;
            for event in events {
                let candidate = match event {
                    LengthSource::Constant(value) => Some(*value),
                    LengthSource::Local(source) => {
                        // A moved handle may have grown beyond its prepared prefix.
                        if resizable.contains(source) {
                            changed |= resizable.insert(*local);
                        }
                        lengths_by_local.get(source).copied()
                    }
                    LengthSource::Other => None,
                };
                match candidate {
                    Some(value) => match found {
                        Some(existing) if existing != value => conflict = true,
                        Some(_) => {}
                        None => found = Some(value),
                    },
                    None => unresolved = true,
                }
            }
            if conflict {
                poisoned.insert(*local);
                if lengths_by_local.remove(local).is_some() {
                    changed = true;
                }
                continue;
            }
            if !unresolved {
                if let Some(value) = found {
                    if lengths_by_local.get(local).copied() != Some(value) {
                        lengths_by_local.insert(*local, value);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Remove and clear invalidate the prepared prefix. Push preserves its
    // indices. Track reference aliases through stores/copies/moves as a
    // monotone set of possible roots: a rebinding can mention several roots,
    // and the propagation must not oscillate between two sequential writes.
    let mutated = mutated_array_roots(body, definitions, &handles, |kind, root| match kind {
        Some(IntrinsicKind::Clear) => true,
        Some(IntrinsicKind::Remove) => {
            let element = body
                .local_type(root)
                .and_then(|ty| array_shape(types, definitions, *ty))
                .and_then(|(element, _)| types.get(element));
            !matches!(
                element,
                Some(TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Bool | TypeKind::Void)
            )
        }
        _ => false,
    });
    for local in mutated {
        lengths_by_local.remove(&local);
    }

    for (&local, &length) in &lengths_by_local {
        if !resizable.contains(&local) {
            fixed_lengths.insert(local_slots[&local], length);
        }
    }

    lengths_by_local
        .into_iter()
        .filter_map(|(local, length)| local_slots.get(&local).map(|slot| (*slot, length)))
        .collect()
}

/// A whole-local write that may determine nested array path lengths.
#[derive(Clone, Debug)]
enum PathWrite {
    Construct(AggregateKind, Vec<crate::mir::Operand>),
    Transfer(LocalId),
    Other,
}

type ArrayPathLengths = BTreeMap<Vec<FieldStep>, u64>;

impl PathWrite {
    fn lengths(
        &self,
        definitions: &Definitions,
        locals: &BTreeMap<LocalId, ArrayPathLengths>,
    ) -> ArrayPathLengths {
        let (kind, fields) = match self {
            Self::Construct(kind, fields) => (kind, fields),
            Self::Transfer(source) => return locals.get(source).cloned().unwrap_or_default(),
            Self::Other => return ArrayPathLengths::new(),
        };
        let mut lengths = ArrayPathLengths::new();
        if matches!(
            kind,
            AggregateKind::Array { .. } | AggregateKind::InlineArray { .. }
        ) {
            lengths.insert(Vec::new(), fields.len() as u64);
        }
        let steps = construct_field_steps(definitions, kind, fields.len()).unwrap_or_default();
        for (step, operand) in steps.into_iter().zip(fields) {
            let Some(paths) = operand.as_local().and_then(|source| locals.get(&source)) else {
                continue;
            };
            for (path, length) in paths {
                if path.len() < MAX_FIELD_DEPTH {
                    let child = std::iter::once(step).chain(path.iter().copied()).collect();
                    lengths.insert(child, *length);
                }
            }
        }
        lengths
    }
}

fn construct_field_steps(
    definitions: &Definitions,
    kind: &AggregateKind,
    arity: usize,
) -> Option<Vec<FieldStep>> {
    match kind {
        AggregateKind::Array { .. } | AggregateKind::InlineArray { .. } => {
            Some((0..arity as u64).map(FieldStep::Element).collect())
        }
        AggregateKind::Tuple(elements) => Some(
            (0..elements.len())
                .map(|index| FieldStep::Tuple(u32::try_from(index).unwrap_or(u32::MAX)))
                .collect(),
        ),
        AggregateKind::Record(definition) => {
            let declaration = definitions.type_def(*definition)?;
            let fields = declaration.fields()?;
            Some(
                fields
                    .iter()
                    .map(|field| FieldStep::Field(field.id))
                    .collect(),
            )
        }
        AggregateKind::Variant(variant, arity) => Some(
            (0..*arity)
                .map(|index| FieldStep::VariantPayload(*variant, index))
                .collect(),
        ),
        _ => None,
    }
}

/// Compute provably known array lengths below local aggregate paths.
///
/// Keep a length at a structural path only if every write agrees on it.
/// Each array element has its own path, so rows can have different lengths.
fn analyze_array_path_lengths(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    local_slots: &BTreeMap<LocalId, SlotId>,
    updates: &PathUpdates<'_>,
) -> BTreeMap<(SlotId, Vec<FieldStep>), u64> {
    let mut writes: BTreeMap<LocalId, Vec<PathWrite>> = BTreeMap::new();
    let mut record = |local: LocalId, write: PathWrite| {
        writes.entry(local).or_default().push(write);
    };
    for (local, declaration) in body.iter_locals() {
        if matches!(
            declaration.role,
            LocalRole::Parameter | LocalRole::Environment
        ) {
            record(local, PathWrite::Other);
        }
    }
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::Construct {
                    kind,
                    fields,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, PathWrite::Construct(kind.clone(), fields.clone()));
                    }
                }
                OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        let write = direct_local_of_place(body, *source)
                            .map(PathWrite::Transfer)
                            .unwrap_or(PathWrite::Other);
                        record(local, write);
                    }
                }
                OperationKind::Store {
                    destination,
                    incoming,
                } => {
                    let write = match incoming {
                        crate::mir::Operand::Local(source) => PathWrite::Transfer(*source),
                        crate::mir::Operand::Constant(_) => PathWrite::Other,
                    };
                    record(*destination, write);
                }
                OperationKind::Constant { destination, .. }
                | OperationKind::Borrow { destination, .. }
                | OperationKind::Unary { destination, .. }
                | OperationKind::Binary { destination, .. }
                | OperationKind::Convert { destination, .. } => {
                    if let Some(local) = direct_local_of_place(body, *destination) {
                        record(local, PathWrite::Other);
                    }
                }
                OperationKind::ProofStart { .. }
                | OperationKind::ProofAssert { .. }
                | OperationKind::CheckPlace(_)
                | OperationKind::StorageLive(_)
                | OperationKind::StorageDead(_)
                | OperationKind::Drop { .. }
                | OperationKind::Cleanup { .. } => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
            if let Some(local) = direct_local_of_place(body, *destination) {
                record(local, PathWrite::Other);
            }
        }
    }

    // An element loan can resize arrays nested inside that element.
    let roots = updates.roots(|_| true);
    let mutated = mutated_array_roots(body, definitions, &roots, |kind, root| match kind {
        Some(
            IntrinsicKind::Push
            | IntrinsicKind::AppendBytes
            | IntrinsicKind::Remove
            | IntrinsicKind::Clear,
        ) => true,
        None => body.local_type(root).is_some_and(|&ty| {
            MemberLayout::for_type(types, definitions, ty)
                .is_none_or(|fields| fields.keys().any(|path| path.contains(&MemberStep::Each)))
        }),
        _ => false,
    });
    let mut maps = BTreeMap::new();
    loop {
        let mut changed = false;
        for (local, local_writes) in &writes {
            if mutated.contains(local) {
                continue;
            }
            let mut candidate = local_writes
                .iter()
                .map(|write| write.lengths(definitions, &maps))
                .reduce(|mut common, next| {
                    common.retain(|path, length| next.get(path) == Some(length));
                    common
                })
                .unwrap_or_default();
            // A field assignment can replace an array independently of the
            // containing value. Keep ancestors and sibling lengths intact.
            candidate.retain(|path, length| {
                let mut agrees = true;
                updates.visit(*local, path, |source, suffix| {
                    agrees &= source.and_then(|src| maps.get(&src)?.get(suffix)) == Some(length);
                });
                agrees
            });
            if !candidate.is_empty() && maps.get(local) != Some(&candidate) {
                maps.insert(*local, candidate);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    maps.into_iter()
        .filter_map(|(local, paths)| {
            local_slots.get(&local).map(|slot| {
                paths
                    .into_iter()
                    .map(move |(path, length)| ((*slot, path), length))
            })
        })
        .flatten()
        .collect()
}

#[derive(Default)]
struct PathUpdates<'a> {
    writes: BTreeMap<LocalId, Vec<(&'a Place, Option<LocalId>)>>,
    aliases: BTreeMap<LocalId, Vec<(&'a Place, LocalId)>>,
}

impl<'a> PathUpdates<'a> {
    fn collect(body: &'a TypedBody) -> Self {
        let mut updates = Self::default();
        for (local, sources) in reference_origins(body, |id, _| Some(id)) {
            for id in sources {
                if let Some(place) = body.place(id) {
                    updates
                        .aliases
                        .entry(place.base)
                        .or_default()
                        .push((place, local));
                }
            }
        }
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                let (OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                }) = op.kind
                else {
                    continue;
                };
                if let Some(place) = body.place(destination).filter(|p| !p.is_direct()) {
                    let source = direct_local_of_place(body, source);
                    updates
                        .writes
                        .entry(place.base)
                        .or_default()
                        .push((place, source));
                }
            }
        }
        updates
    }

    fn roots(&self, include: impl Fn(&Place) -> bool) -> BTreeMap<LocalId, BTreeSet<LocalId>> {
        let mut roots = BTreeMap::<LocalId, BTreeSet<LocalId>>::new();
        for aliases in self.aliases.values() {
            for &(place, reference) in aliases {
                if include(place) {
                    roots.entry(reference).or_default().insert(place.base);
                }
            }
        }
        roots
    }

    /// Follow only borrows covering the requested field or handle. Every
    /// remaining path is a suffix of the original, even after a reborrow.
    fn visit(
        &self,
        root: LocalId,
        path: &[FieldStep],
        mut visit: impl FnMut(Option<LocalId>, &[FieldStep]),
    ) {
        if self.writes.is_empty() {
            return;
        }
        let mut pending = vec![(root, path)];
        let mut seen = BTreeSet::new();
        while let Some((local, path)) = pending.pop() {
            if !seen.insert((local, path.len())) {
                continue;
            }
            for (place, source) in self.writes.get(&local).into_iter().flatten() {
                if let Some(suffix) = replaced_suffix(place, path) {
                    visit(*source, suffix);
                }
            }
            for (place, reference) in self.aliases.get(&local).into_iter().flatten() {
                if let Some(suffix) = replaced_suffix(place, path) {
                    pending.push((*reference, suffix));
                }
            }
        }
    }
}

/// Return the path within the replacement. An unknown index can select
/// any row, but assigning that row cannot change the outer array length.
fn replaced_suffix<'a>(place: &Place, mut path: &'a [FieldStep]) -> Option<&'a [FieldStep]> {
    for projection in place.iter_projections() {
        let step = match projection {
            Projection::Field(field) => FieldStep::Field(*field),
            Projection::TupleField(index) => FieldStep::Tuple(*index),
            Projection::VariantPayload(tag, index) => FieldStep::VariantPayload(*tag, *index),
            Projection::Index(_) | Projection::IndexCursor(_) => {
                FieldStep::Element(path.first()?.element()?)
            }
            Projection::Dereference | Projection::Subslice { .. } => continue,
        };
        path = path.strip_prefix(&[step])?;
    }
    Some(path)
}

/// A whole-local value transfer, in source and destination order.
fn local_transfer(body: &TypedBody, operation: &OperationKind) -> Option<(LocalId, LocalId)> {
    match operation {
        OperationKind::Copy {
            source,
            destination,
        }
        | OperationKind::Move {
            source,
            destination,
        } => Some((
            direct_local_of_place(body, *source)?,
            direct_local_of_place(body, *destination)?,
        )),
        OperationKind::Store {
            destination,
            incoming: crate::mir::Operand::Local(source),
        } => Some((*source, *destination)),
        _ => None,
    }
}

/// Compute the possible storage roots reached by each reference-like local.
///
/// The alias relation is monotone: a rebinding may contribute another root, but
/// an earlier root is never removed. Treating the relation as a single
/// must-root map makes sequential rebindings oscillate forever because each
/// write flips the recorded root.
fn reference_root_aliases(
    body: &TypedBody,
    include: impl Fn(&Place) -> bool,
) -> BTreeMap<LocalId, BTreeSet<LocalId>> {
    reference_origins(body, |_, place| include(place).then_some(place.base))
}

fn reference_origins<T: Copy + Ord>(
    body: &TypedBody,
    origin: impl Fn(PlaceId, &Place) -> Option<T>,
) -> BTreeMap<LocalId, BTreeSet<T>> {
    let mut roots: BTreeMap<LocalId, BTreeSet<T>> = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            if let OperationKind::Borrow {
                source,
                destination,
                ..
            } = &operation.kind
            {
                if let (Some(local), Some(path)) = (
                    direct_local_of_place(body, *destination),
                    body.place(*source),
                ) {
                    if let Some(source) = origin(*source, path) {
                        roots.entry(local).or_default().insert(source);
                    }
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (_, block) in body.iter_blocks() {
            for operation in &block.operations {
                let Some((source, destination)) = local_transfer(body, &operation.kind) else {
                    continue;
                };
                let Some(source_roots) = roots.get(&source).cloned() else {
                    continue;
                };
                let entry = roots.entry(destination).or_default();
                for root in source_roots {
                    if entry.insert(root) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    roots
}

/// Follow exclusive arguments back to their storage roots and initializers.
/// An ordinary call has no intrinsic kind and can change the array in a helper.
fn mutated_array_roots(
    body: &TypedBody,
    definitions: &Definitions,
    reference_roots: &BTreeMap<LocalId, BTreeSet<LocalId>>,
    invalidates: impl Fn(Option<IntrinsicKind>, LocalId) -> bool,
) -> BTreeSet<LocalId> {
    let mut mutated: BTreeSet<LocalId> = BTreeSet::new();
    for (_, block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target, arguments, ..
        } = &block.terminator.kind
        else {
            continue;
        };
        let kind = match target {
            CallTarget::Intrinsic(id) => definitions.intrinsic(*id).map(|i| i.intrinsic_kind),
            _ => None,
        };
        for argument in arguments {
            if argument.convention.reference_mode() != Some(RefMode::Exclusive)
                && !argument.convention.is_vacant()
            {
                continue;
            }
            let Some(local) = argument.operand.as_local() else {
                continue;
            };
            if let Some(roots) = reference_roots.get(&local) {
                mutated.extend(
                    roots
                        .iter()
                        .copied()
                        .filter(|root| invalidates(kind, *root)),
                );
            }
        }
    }
    let mut value_sources: BTreeMap<LocalId, Vec<LocalId>> = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            if let Some((source, destination)) = local_transfer(body, &operation.kind) {
                value_sources.entry(destination).or_default().push(source);
            }
        }
    }
    let mut pending: Vec<_> = mutated.iter().copied().collect();
    while let Some(local) = pending.pop() {
        if let Some(sources) = value_sources.get(&local) {
            pending.extend(
                sources
                    .iter()
                    .copied()
                    .filter(|source| mutated.insert(*source)),
            );
        }
    }
    mutated
}

const MAX_FIELD_DEPTH: usize = 32;

/// Whether a value shape carries an inline callable environment.
///
/// Direct function/closure values have environment fields. A sequence of
/// callable elements also needs those fields on its aggregate base so a dynamic
/// index selection can conservatively expose every element's captures.
pub(super) fn env_bearing_value_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> bool {
    let ty = environment_element_type(types, definitions, ty);
    matches!(
        types.get(ty),
        Some(TypeKind::Function(_) | TypeKind::Closure { .. })
    )
}

/// A captured array of callbacks needs the same environment as a local
/// array. Use the element for layout selection and keep the original type
/// on the capture slot.
fn environment_element_type(types: &TypeInterner, defs: &Definitions, ty: TypeId) -> TypeId {
    let payload = unboxed_type(types, defs, ty);
    sequence_element_type(types, defs, payload).unwrap_or(payload)
}

/// Boxes use the handle slot to represent the separately allocated payload.
pub(super) fn unboxed_type(types: &TypeInterner, definitions: &Definitions, ty: TypeId) -> TypeId {
    box_chain(types, definitions, ty).last().unwrap_or(ty)
}

fn box_chain<'a>(
    types: &'a TypeInterner,
    definitions: &'a Definitions,
    ty: TypeId,
) -> impl Iterator<Item = TypeId> + 'a {
    std::iter::successors(Some(ty), move |&ty| {
        if nominal_builtin(types, definitions, ty) != Some(BuiltinType::Box) {
            return None;
        }
        projected_value_type(types, definitions, ty, &Projection::Dereference)
    })
}

/// A rigid argument is opaque to the callee. The shape keeps the box handle
/// and all fields of its ultimate payload. Adjacent box handles share that
/// slot, even when a recursive call adds another layer of indirection.
pub(super) fn direct_argument_shape(
    types: &mut TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> TypeId {
    let payload = unboxed_type(types, definitions, ty);
    if payload == ty {
        return ty;
    }
    let TypeKind::Nominal { definition, .. } = *types.resolve(ty) else {
        unreachable!()
    };
    types.nominal(definition, vec![payload])
}

#[derive(Default)]
struct ArrayEdits {
    length: u64,
    capacity: u64,
    lengths_before: BTreeMap<ProgramPoint, u64>,
}

impl ArrayEdits {
    fn new(length: u64) -> Self {
        Self {
            length,
            capacity: length,
            lengths_before: BTreeMap::new(),
        }
    }

    fn record(
        &mut self,
        point: ProgramPoint,
        kind: Option<IntrinsicKind>,
        index: Option<u64>,
    ) -> bool {
        let length = match kind {
            Some(IntrinsicKind::Push) if self.length < DEFAULT_MAX_INLINE_ARRAY_ELEMENTS as u64 => {
                self.length + 1
            }
            Some(IntrinsicKind::Remove) if index.is_some_and(|index| index < self.length) => {
                self.length - 1
            }
            Some(IntrinsicKind::Clear) => 0,
            _ => return false,
        };
        self.lengths_before.insert(point, self.length);
        self.capacity = self.capacity.max(length);
        self.length = length;
        true
    }
}

/// Recover exact edit positions for local arrays built in a single sequence.
/// A control-flow join, escaping reference, or unknown write discards the proof.
fn prepare_array_edit_lengths(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    constants: &BTreeMap<LocalId, u64>,
) -> BTreeMap<LocalId, ArrayEdits> {
    let candidates: BTreeSet<_> = body
        .iter_locals()
        .filter_map(|(id, local)| {
            array_shape(types, definitions, local.ty)
                .filter(|(element, fixed)| {
                    fixed.is_none()
                        && (matches!(
                            types.get(*element),
                            Some(
                                TypeKind::Function(_)
                                    | TypeKind::Closure { .. }
                                    | TypeKind::Reference { .. }
                            )
                        ) || matches!(
                            nominal_builtin(types, definitions, *element),
                            Some(
                                BuiltinType::Box
                                    | BuiltinType::Task
                                    | BuiltinType::Claim
                                    | BuiltinType::TaskGroup
                            )
                        ))
                })
                .map(|_| id)
        })
        .collect();
    if candidates.is_empty() {
        return BTreeMap::new();
    }
    let mut initial = BTreeMap::new();
    let mut borrowed = BTreeMap::new();
    let mut escaped = BTreeSet::new();
    let mut history = BTreeMap::new();
    let mut predecessors = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for target in crate::mir::successors(&block.terminator.kind) {
            *predecessors.entry(target).or_insert(0) += 1;
        }
    }
    let mut next = Some(body.entry);
    for (block_id, block) in body.iter_blocks() {
        if next != Some(block_id)
            || predecessors.get(&block_id).copied().unwrap_or(0)
                != usize::from(block_id != body.entry)
        {
            break;
        }
        for op in &block.operations {
            match op.kind {
                OperationKind::Construct {
                    kind: AggregateKind::Array { .. },
                    ref fields,
                    destination,
                } => {
                    if let Some(local) = direct_local_of_place(body, destination) {
                        let length = fields.len() as u64;
                        initial.insert(local, length);
                        if candidates.contains(&local)
                            && history.insert(local, ArrayEdits::new(length)).is_some()
                        {
                            escaped.insert(local);
                        }
                    }
                }
                OperationKind::Store {
                    destination,
                    incoming: crate::mir::Operand::Local(source),
                } if candidates.contains(&destination) && initial.contains_key(&source) => {
                    let length = initial.remove(&source).unwrap();
                    if history
                        .insert(destination, ArrayEdits::new(length))
                        .is_some()
                    {
                        escaped.insert(destination);
                    }
                }
                OperationKind::Borrow {
                    source,
                    destination,
                    mode: RefMode::Exclusive,
                } if direct_local_of_place(body, source)
                    .is_some_and(|id| candidates.contains(&id)) =>
                {
                    if let (Some(base), Some(reference)) = (
                        direct_local_of_place(body, source),
                        direct_local_of_place(body, destination),
                    ) {
                        borrowed.insert(reference, base);
                        initial.remove(&base);
                    }
                }
                OperationKind::Borrow {
                    destination,
                    source,
                    ..
                } if direct_local_of_place(body, destination)
                    .and_then(|local| body.local_type(local))
                    .and_then(|ty| types.get(*ty))
                    == Some(&TypeKind::Internal(InternalType::CallableEnvironment))
                    && body.place(source).is_some_and(|p| {
                        matches!(p.projections.as_slice(),
                            [Projection::Index(i)] if constants.contains_key(i))
                    }) => {}
                OperationKind::CheckPlace(_)
                | OperationKind::Drop { .. }
                | OperationKind::StorageLive(_)
                | OperationKind::StorageDead(_) => {}
                _ => {
                    // A final move preserves the prefix of proven edits on
                    // the old owner. The destination gets its own layout.
                    let consumed = match op.kind {
                        OperationKind::Move { source, .. } => direct_local_of_place(body, source),
                        _ => None,
                    };
                    let mut observe = |id: LocalId| {
                        if let Some(base) = borrowed.get(&id) {
                            escaped.insert(*base);
                        }
                        if Some(id) != consumed && candidates.contains(&id) {
                            escaped.insert(id);
                        }
                    };
                    crate::mir::visit_operands(&op.kind, &mut |operand| {
                        if let Some(local) = operand.as_local() {
                            observe(local);
                        }
                    });
                    crate::mir::visit_places(&op.kind, &mut |id| {
                        if let Some(p) = body.place(id) {
                            if p.is_direct() {
                                observe(p.base);
                            }
                        }
                    });
                    if let OperationKind::Store { destination, .. } = op.kind {
                        observe(destination);
                    }
                }
            }
        }
        next = match &block.terminator.kind {
            TerminatorKind::Call {
                target,
                arguments,
                destination,
                continuation,
                ..
            } => {
                let kind = match target {
                    CallTarget::Intrinsic(id) => {
                        definitions.intrinsic(*id).map(|d| d.intrinsic_kind)
                    }
                    _ => None,
                };
                if kind == Some(IntrinsicKind::Array) {
                    if let Some(id) = direct_local_of_place(body, *destination) {
                        initial.insert(id, 0);
                    }
                }
                let Some(point) = body.terminator_point(block_id) else {
                    return BTreeMap::new();
                };
                let removed = arguments
                    .get(1)
                    .and_then(|a| a.operand.as_local())
                    .and_then(|i| constants.get(&i))
                    .copied();
                for (index, argument) in arguments.iter().enumerate() {
                    let Some(id) = argument.operand.as_local() else {
                        continue;
                    };
                    if candidates.contains(&id) {
                        escaped.insert(id);
                    }
                    let Some(&base) = borrowed.get(&id) else {
                        continue;
                    };
                    let Some(edits) = history.get_mut(&base) else {
                        continue;
                    };
                    if index != 0 || !edits.record(point, kind, removed) {
                        escaped.insert(base);
                    }
                }
                Some(*continuation)
            }
            TerminatorKind::Goto(next) => Some(*next),
            TerminatorKind::Return | TerminatorKind::Abort => None,
            _ => None,
        };
    }
    history.retain(|root, _| !escaped.contains(root));
    history
}

#[derive(Default)]
struct ArrayLayout {
    array_lengths: BTreeMap<SlotId, u64>,
    array_path_lengths: BTreeMap<(SlotId, Vec<FieldStep>), u64>,
    indexed_references: BTreeMap<(SlotId, Vec<FieldStep>), BTreeSet<u64>>,
}

/// Allocate a finite child layout for one aggregate. Each root has its
/// own array budget and recursion path. All roots share the role allocator.
struct InlineFields<'a, 'b> {
    types: &'a TypeInterner,
    definitions: &'a Definitions,
    roles: &'a mut BodyRoleAllocator<'b>,
    local_types: &'a mut BTreeMap<SlotId, TypeId>,
    arrays: &'a ArrayLayout,
    next_group: &'a mut u32,
    ancestors: Vec<TypeId>,
    array_elements: u64,
}

impl<'a, 'b> InlineFields<'a, 'b> {
    fn new(
        types: &'a TypeInterner,
        definitions: &'a Definitions,
        roles: &'a mut BodyRoleAllocator<'b>,
        local_types: &'a mut BTreeMap<SlotId, TypeId>,
        arrays: &'a ArrayLayout,
        next_group: &'a mut u32,
    ) -> Self {
        Self {
            types,
            definitions,
            roles,
            local_types,
            arrays,
            next_group,
            ancestors: Vec::new(),
            array_elements: 0,
        }
    }

    fn allocate(
        &mut self,
        mut builder: ContextShapeBuilder,
        base: SlotId,
        parent: SlotId,
        parent_type: TypeId,
        prefix: &[FieldStep],
    ) -> Result<ContextShapeBuilder, PrepareError> {
        let types = self.types;
        let definitions = self.definitions;
        let index = self.arrays;
        if prefix.len() >= MAX_FIELD_DEPTH {
            return Ok(builder);
        }
        // A box is an indirection whose payload fields are reached through a
        // dereference. Model the payload layout directly on the handle slot so
        // `*box.field` and `*box[index]` resolve to prepared child storage, while
        // the box's own footprint still names the whole payload subtree. Stop
        // unwrapping when the payload type is already being laid out on this path:
        // recursive shapes such as `Box<Expr>` then stay finite instead of
        // expanding the same nominal type without bound.
        let mut layout_type = parent_type;
        while let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = types.get(layout_type)
        {
            if definitions
                .type_def(*definition)
                .and_then(|definition| definition.builtin())
                != Some(BuiltinType::Box)
            {
                break;
            }
            if self.ancestors.contains(&layout_type) {
                break;
            }
            let Some(payload) = arguments.first().copied() else {
                break;
            };
            if self.ancestors.contains(&payload) {
                break;
            }
            layout_type = payload;
        }
        let mut steps: Vec<(FieldStep, TypeId)> = Vec::new();
        match types.get(layout_type) {
            Some(TypeKind::Tuple(elements)) => {
                for (index, element) in elements.iter().copied().enumerate() {
                    steps.push((
                        FieldStep::Tuple(u32::try_from(index).unwrap_or(u32::MAX)),
                        element,
                    ));
                }
            }
            Some(TypeKind::InlineArray { element, length }) => {
                if parent_type == layout_type {
                    builder.shape.fixed_array_lengths.insert(parent, *length);
                }
                self.array_elements = self.array_elements.saturating_add(*length);
                if self.array_elements > DEFAULT_MAX_INLINE_ARRAY_ELEMENTS as u64 {
                    return Err(PrepareError::InlineArrayTooLarge {
                        length: self.array_elements,
                        limit: DEFAULT_MAX_INLINE_ARRAY_ELEMENTS,
                    });
                }
                for index in 0..*length {
                    steps.push((FieldStep::Element(index), *element));
                }
            }
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                let Some(declaration) = definitions.type_def(*definition) else {
                    return Ok(builder);
                };
                if declaration.builtin() == Some(BuiltinType::Array) {
                    let Some(element) = arguments.first().copied() else {
                        return Ok(builder);
                    };
                    let length = index.array_lengths.get(&parent).copied().or_else(|| {
                        index
                            .array_path_lengths
                            .get(&(base, prefix.to_vec()))
                            .copied()
                    });
                    if let Some(length) = length {
                        steps.extend((0..length).map(|index| (FieldStep::Element(index), element)));
                    } else if matches!(
                        types.get(element),
                        Some(TypeKind::Reference { .. } | TypeKind::GeneratorFrame { .. })
                    ) {
                        if let Some(indices) =
                            index.indexed_references.get(&(base, prefix.to_vec()))
                        {
                            steps.extend(
                                indices
                                    .iter()
                                    .map(|index| (FieldStep::Element(*index), element)),
                            );
                        }
                    } else {
                        MemberLayout::allocate(
                            types,
                            definitions,
                            element,
                            parent,
                            self.roles,
                            &mut builder,
                            self.local_types,
                        )?;
                    }
                } else if declaration.builtin() == Some(BuiltinType::Claim) {
                    if let Some(payload) = arguments.first() {
                        steps.push((FieldStep::Tuple(0), *payload));
                    }
                } else if declaration.builtin().is_some() {
                    return Ok(builder);
                }
                if let Some(fields) = declaration.fields() {
                    let substitution = definition_substitution(declaration, arguments);
                    for field in fields {
                        let field_type = substitute_shape_type(types, field.ty, &substitution)
                            .or_else(|| {
                                projected_value_type(
                                    types,
                                    definitions,
                                    parent_type,
                                    &Projection::Field(field.id),
                                )
                            })
                            .unwrap_or(field.ty);
                        steps.push((FieldStep::Field(field.id), field_type));
                    }
                } else if let Some(variants) = declaration.variants() {
                    let substitution = definition_substitution(declaration, arguments);
                    for variant in variants {
                        for (index, payload) in variant.payload.iter().copied().enumerate() {
                            let payload_type = substitute_shape_type(types, payload, &substitution)
                                .or_else(|| {
                                    projected_value_type(
                                        types,
                                        definitions,
                                        parent_type,
                                        &Projection::VariantPayload(
                                            variant.id,
                                            u32::try_from(index).unwrap_or(u32::MAX),
                                        ),
                                    )
                                })
                                .unwrap_or(payload);
                            steps.push((
                                FieldStep::VariantPayload(
                                    variant.id,
                                    u32::try_from(index).unwrap_or(u32::MAX),
                                ),
                                payload_type,
                            ));
                        }
                    }
                }
            }
            _ => return Ok(builder),
        }

        self.ancestors.push(layout_type);
        let mut ordered = (!builder.shape.field_children(parent).is_empty())
            .then(|| Vec::with_capacity(steps.len()));
        for (step, field_type) in steps {
            let mut path = prefix.to_vec();
            path.push(step);
            // An environment can already have reserved the resource fields
            // of this record. Reuse their callback depth and declaration order.
            let reserved = ordered
                .as_ref()
                .and_then(|_| builder.shape.field_slot(base, &path));
            let slot = if let Some(slot) = reserved {
                builder.shape.field_value_types.insert(slot, field_type);
                slot
            } else {
                let slot = self.roles.alloc_slot()?;
                let storage = self.roles.alloc_storage_role()?;
                let allocation = self.roles.alloc_allocation_role()?;
                builder = builder
                    .field(base, path.clone(), slot, Some(field_type))
                    .slot_footprint(slot, [storage])
                    .storage_allocation(storage, allocation);
                slot
            };
            if let Some(children) = &mut ordered {
                children.push(slot);
            }
            self.local_types.insert(slot, field_type);
            if generator_frame_body(types, definitions, field_type).is_some() {
                builder = builder.generator_frame_slot(slot);
            }
            // A structural aggregate position that carries a matrix or row view is
            // its own prepared group. Giving it a group role makes the coverage
            // vocabulary follow argument/return positions instead of only direct
            // local bindings, so coverage can cross aggregate boundaries.
            if matches!(
                nominal_builtin(types, definitions, field_type),
                Some(BuiltinType::Matrix | BuiltinType::RowView)
            ) {
                let role = alloc_group_role(self.next_group)?;
                builder = builder.group_role(slot, role);
            }
            if let FieldStep::Element(index) = step {
                builder = builder.element_slot(parent, index, slot);
            }
            if reserved.is_none() && env_bearing_value_type(types, definitions, field_type) {
                let layout = EnvironmentLayout::for_value(
                    types,
                    definitions,
                    &builder.shape.closure_candidates,
                    field_type,
                    None,
                    DEFAULT_ENV_CAPACITY,
                )?;
                layout.allocate(slot, self.roles, &mut builder, self.local_types)?;
            }
            builder = self.allocate(builder, base, slot, field_type, &path)?;
        }
        if let Some(ordered) = ordered {
            builder = builder.field_children(parent, ordered);
        }
        self.ancestors.pop();
        Ok(builder)
    }
}

fn aggregate_field_index(place: &crate::mir::Place) -> Option<usize> {
    match place.projections.last()? {
        Projection::Field(field) => Some(field.raw_u64() as usize),
        Projection::TupleField(index) | Projection::VariantPayload(_, index) => {
            Some(*index as usize)
        }
        _ => None,
    }
}

fn capture_field_prefix_index(
    place: &crate::mir::Place,
    env_local: Option<LocalId>,
) -> Option<u32> {
    let env = env_local?;
    if place.base != env || place.projections.len() < 2 {
        return None;
    }
    match (&place.projections[0], &place.projections[1]) {
        (Projection::Dereference, Projection::TupleField(index)) => Some(*index),
        _ => None,
    }
}

/// Lowering constructs each callable in a fresh temporary. Named functions
/// have an erased function type but their adapters have no captures. Giving
/// those temporaries a union layout would add vacant fields to arrays that
/// also contain closures with live captures.
fn closure_constructors(body: &TypedBody) -> BTreeMap<LocalId, (BodyId, usize)> {
    let mut constructors = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            if let OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { body: closure },
                fields,
                destination,
                ..
            } = &operation.kind
            {
                if let Some(local) = direct_local_of_place(body, *destination) {
                    constructors.insert(local, (*closure, fields.len()));
                }
            }
        }
    }
    constructors
}

fn capture_place_capacity(body: &TypedBody, env_local: Option<LocalId>) -> usize {
    let mut count = 0_usize;
    for (_, place) in body.iter_places() {
        if let Some(index) = capture_field_prefix_index(place, env_local) {
            count = count.max(index as usize + 1);
        }
    }
    count
}

fn reference_mode(types: &TypeInterner, ty: TypeId) -> Option<RefMode> {
    match types.get(ty) {
        Some(TypeKind::Reference { mode, .. }) => Some(*mode),
        _ => None,
    }
}

/// The fixed variant label set of a carrier type.
///
/// A nominal enum (including `Option` and `Result`) reserves one observation
/// position whose labels are `Inactive` followed by every variant in
/// declaration order. Non-enum and unresolved types have no position.
fn variant_labels_for_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<Vec<ObservationLabel>> {
    let TypeKind::Nominal { definition, .. } = types.get(ty)? else {
        return None;
    };
    let variants = definitions.type_def(*definition)?.variants()?;
    if variants.is_empty() {
        return None;
    }
    let mut labels = Vec::with_capacity(variants.len().saturating_add(1));
    labels.push(ObservationLabel::Inactive);
    labels.extend(
        variants
            .iter()
            .map(|variant| ObservationLabel::Tag(variant.id)),
    );
    Some(labels)
}

/// The canonical `Ok`/`Err` variants of the prelude `Result` type.
///
/// Only the nominal prelude `Result` is recognized. A user-defined enum with
/// similarly named variants never changes the return contract.
fn result_exit_for_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<ResultExit> {
    let TypeKind::Nominal { definition, .. } = types.get(ty)? else {
        return None;
    };
    let result = definitions.prelude_type_ids()?.result;
    if *definition != result {
        return None;
    }
    let variants = definitions.type_def(*definition)?.variants()?;
    let variant_named = |name: &str| -> Option<VariantId> {
        variants
            .iter()
            .find(|variant| definitions.symbol_name(variant.name) == Some(name))
            .map(|variant| variant.id)
    };
    Some(ResultExit::new(variant_named("Ok")?, variant_named("Err")?))
}

/// Allocate one fixed group-role index for the current prepared body.
fn alloc_group_role(next: &mut u32) -> Result<GroupRoleId, PrepareError> {
    let raw = *next;
    if raw >= GROUP_MASK_BITS {
        return Err(PrepareError::overflow("GroupRoleId"));
    }
    *next = raw.saturating_add(1);
    Ok(GroupRoleId::from_u32(raw))
}

/// Resolve the two local slots that receive a `split_rows` tuple result.
fn split_row_result_slots(
    body: &TypedBody,
    destination: PlaceId,
    local_slots: &BTreeMap<LocalId, SlotId>,
) -> (Option<SlotId>, Option<SlotId>) {
    let Some(destination_place) = body.place(destination) else {
        return (None, None);
    };
    let mut first = None;
    let mut second = None;
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            let OperationKind::Move {
                source,
                destination: target,
            } = &operation.kind
            else {
                continue;
            };
            let Some(source_place) = body.place(*source) else {
                continue;
            };
            if source_place.base != destination_place.base {
                continue;
            }
            let [Projection::TupleField(index)] = source_place.projections.as_slice() else {
                continue;
            };
            let Some(target_place) = body.place(*target) else {
                continue;
            };
            let Some(slot) = local_slots.get(&target_place.base).copied() else {
                continue;
            };
            match index {
                0 if first.is_none() => first = Some(slot),
                1 if second.is_none() => second = Some(slot),
                _ => {}
            }
        }
    }
    (first, second)
}

/// Resolve the source slot borrowed by a `take_row` reference argument.
fn take_row_residual_slot(
    operations: &[crate::mir::Operation],
    arguments: &[crate::mir::CallArgument],
    body: &TypedBody,
    local_slots: &BTreeMap<LocalId, SlotId>,
) -> Option<SlotId> {
    let argument = arguments.first()?;
    let local = argument.operand.as_local()?;
    for operation in operations {
        let OperationKind::Borrow {
            source,
            destination,
            ..
        } = &operation.kind
        else {
            continue;
        };
        let destination_place = body.place(*destination)?;
        if destination_place.base != local {
            continue;
        }
        let source_place = body.place(*source)?;
        return local_slots.get(&source_place.base).copied();
    }
    None
}

/// The canonical `None` variant of the prelude `Option` type.
fn option_none_variant(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<VariantId> {
    let TypeKind::Nominal { definition, .. } = types.get(ty)? else {
        return None;
    };
    let option = definitions.prelude_type_ids()?.option;
    if *definition != option {
        return None;
    }
    definitions
        .type_def(*definition)?
        .variants()?
        .iter()
        .find(|variant| definitions.symbol_name(variant.name) == Some("None"))
        .map(|variant| variant.id)
}

/// Whether a declaration parameter carries the explicit vacancy marker.
fn signature_permits_vacancy(
    definitions: &Definitions,
    signature: SignatureId,
    index: usize,
) -> bool {
    definitions
        .signatures()
        .get(signature)
        .and_then(|signature| signature.parameters.get(index))
        .is_some_and(|parameter| parameter.permits_vacancy_on_error)
}

fn nominal_builtin(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<BuiltinType> {
    match types.get(ty)? {
        TypeKind::Nominal { definition, .. } => definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin()),
        _ => None,
    }
}

/// Resolve the value type of a whole place by walking its base local type and
/// projection sequence.
///
/// Resolution is deliberately partial: a shape that cannot be resolved (for
/// example because a declaration is missing) leaves the place without prepared
/// metadata, and the transfer layer falls back to the slot classification.
pub(crate) fn resolve_place_value_type(
    types: &TypeInterner,
    definitions: &Definitions,
    body: &TypedBody,
    place: &crate::mir::Place,
) -> Option<TypeId> {
    walk_place_type(types, definitions, body, place, |_, _| {})
}

/// Visit the type before each projection, including the typed capture
/// payload after the compiler's hidden environment prefix.
fn walk_place_type(
    types: &TypeInterner,
    definitions: &Definitions,
    body: &TypedBody,
    place: &Place,
    mut visit: impl FnMut(usize, TypeId),
) -> Option<TypeId> {
    let (mut ty, projections) = match body.local(place.base) {
        Some(declaration)
            if declaration.role == LocalRole::Environment && place.projections.len() >= 2 =>
        {
            let index = capture_field_prefix_index(place, Some(place.base))?;
            (
                definitions.closure_capture_type(body.id, index)?,
                &place.projections[2..],
            )
        }
        _ => (
            body.local_type(place.base).copied()?,
            &place.projections[..],
        ),
    };
    let start = place.projections.len() - projections.len();
    for (index, projection) in projections.iter().enumerate() {
        visit(start + index, ty);
        ty = projected_value_type(types, definitions, ty, projection)?;
    }
    Some(ty)
}

/// The last reference projection separates the storage being accessed from
/// its owner. For example, moving `*wrapper.ref_field` leaves the wrapper's
/// own field initialized. An owned Box projection does not break that chain.
pub(super) fn prepare_drop_access(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
) -> BTreeMap<PlaceId, super::shape::DropAccess> {
    use super::shape::DropAccess;
    if definitions.destructors().next().is_none() {
        return BTreeMap::new();
    }
    let places: BTreeMap<_, _> = body.iter_places().map(|(id, p)| (p, id)).collect();
    let mut result = BTreeMap::new();
    for (id, place) in body.iter_places() {
        let mut prefix = Place::direct(place.base);
        let mut access = DropAccess::default();
        for projection in &place.projections {
            let ty = resolve_place_value_type(types, definitions, body, &prefix);
            match ty.and_then(|ty| types.get(ty)) {
                Some(TypeKind::Reference { .. }) => {
                    access = DropAccess {
                        holder: places.get(&prefix).copied(),
                        holder_is_base: prefix.is_direct(),
                        indirect: true,
                        interior: *projection != Projection::Dereference,
                        protected_field: false,
                        construction_owner: None,
                    };
                }
                owner => {
                    access.interior = true;
                    if let Some(TypeKind::Nominal { definition, .. }) = owner {
                        if definitions.destructor(*definition).is_some() {
                            access.protected_field = true;
                            access.construction_owner = prefix.is_direct().then_some(prefix.base);
                        }
                    }
                }
            }
            prefix.push_projection(projection.clone());
        }
        if access.indirect || access.protected_field {
            result.insert(id, access);
        }
    }
    result
}

/// Whether a place contains an `Index` projection over an owned array, inline
/// array, or slice.
///
/// This is the family test used by the transfer layer. The indexed value type
/// is resolved from the projection prefix, so an owned `Array<T>`, an inline
/// `[T; N]`, a slice, or a slice reference all select an element family.
/// Constant indices over a known-length array additionally resolve to prepared
/// element children; dynamic indices keep the coarse family.
fn is_sequence_index_place(
    types: &TypeInterner,
    definitions: &Definitions,
    body: &TypedBody,
    place: &Place,
) -> bool {
    let mut prefix = Place::new(place.base, Vec::new());
    for projection in place.iter_projections() {
        if matches!(
            projection,
            Projection::Index(_) | Projection::IndexCursor(_)
        ) {
            if let Some(container) = resolve_place_value_type(types, definitions, body, &prefix) {
                if sequence_element_type(types, definitions, container).is_some() {
                    return true;
                }
            }
        }
        prefix.push_projection(projection.clone());
    }
    false
}

pub(crate) fn projected_value_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
    projection: &Projection,
) -> Option<TypeId> {
    match projection {
        Projection::Field(field) => {
            let TypeKind::Nominal {
                definition,
                arguments,
            } = types.get(ty)?
            else {
                return None;
            };
            let definition = definitions.type_def(*definition)?;
            let field = definition.field(*field)?;
            let substitution = definition_substitution(definition, arguments);
            substitute_shape_type(types, field.ty, &substitution)
        }
        Projection::TupleField(index) => match types.get(ty)? {
            TypeKind::Tuple(elements) => elements.get(*index as usize).copied(),
            _ => None,
        },
        Projection::VariantPayload(variant, index) => {
            let TypeKind::Nominal {
                definition,
                arguments,
            } = types.get(ty)?
            else {
                return None;
            };
            let definition = definitions.type_def(*definition)?;
            let payload = definition
                .variant(*variant)?
                .payload
                .get(*index as usize)
                .copied()?;
            let substitution = definition_substitution(definition, arguments);
            substitute_shape_type(types, payload, &substitution)
        }
        Projection::Dereference => match types.get(ty)? {
            TypeKind::Reference { target, .. } => Some(*target),
            TypeKind::Nominal {
                definition,
                arguments,
            } if definitions
                .type_def(*definition)
                .and_then(|definition| definition.builtin())
                == Some(BuiltinType::Box) =>
            {
                arguments.first().copied()
            }
            _ => None,
        },
        Projection::Index(_) | Projection::IndexCursor(_) | Projection::Subslice { .. } => {
            sequence_element_type(types, definitions, ty)
        }
    }
}

fn sequence_element_type(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<TypeId> {
    match types.get(ty)? {
        TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => Some(*element),
        TypeKind::Reference { target, .. } => sequence_element_type(types, definitions, *target),
        TypeKind::Nominal {
            definition,
            arguments,
        } => {
            let definition = definitions.type_def(*definition)?;
            match definition.builtin()? {
                BuiltinType::Array
                | BuiltinType::Matrix
                | BuiltinType::RowView
                | BuiltinType::Strided
                | BuiltinType::Lanes => arguments.first().copied(),
                BuiltinType::Box => {
                    let payload = arguments.first().copied()?;
                    sequence_element_type(types, definitions, payload)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn definition_substitution(
    definition: &crate::types::TypeDef,
    arguments: &[TypeId],
) -> BTreeMap<GenericParamId, TypeId> {
    definition
        .generics
        .iter()
        .map(|parameter| parameter.id)
        .zip(arguments.iter().copied())
        .collect()
}

/// Instantiate the stored fields of a record or enum in declaration order.
/// A missing type keeps the enclosing layout opaque.
pub(super) fn stored_field_types<'a>(
    types: &'a TypeInterner,
    def: &'a crate::types::TypeDef,
    arguments: &[TypeId],
) -> impl Iterator<Item = Option<TypeId>> + 'a {
    let bindings = definition_substitution(def, arguments);
    let fields = def.fields().into_iter().flatten().map(|field| field.ty);
    let payloads = def
        .variants()
        .into_iter()
        .flatten()
        .flat_map(|v| v.payload.iter().copied());
    fields
        .chain(payloads)
        .map(move |ty| substitute_shape_type(types, ty, &bindings))
}

/// Resolve a captured type without allocating new types during analysis.
/// An erased callable can carry fewer bindings than the enclosing function.
pub(super) fn concrete_capture_type(
    types: &TypeInterner,
    ty: TypeId,
    bindings: &BTreeMap<GenericParamId, TypeId>,
) -> Option<TypeId> {
    let ty = substitute_shape_type(types, ty, bindings)?;
    let mut remaining = BTreeSet::new();
    collect_type_generic_params(types, ty, &mut remaining, &mut BTreeSet::new());
    remaining.is_empty().then_some(ty)
}

/// Apply a substitution without interning any new type.
///
/// Preparation only has an immutable type table, so a substituted shape is
/// accepted only when the result is already interned. Missing results defer the
/// place metadata to instantiation, where the context has a mutable interner.
fn substitute_shape_type(
    types: &TypeInterner,
    ty: TypeId,
    substitution: &BTreeMap<GenericParamId, TypeId>,
) -> Option<TypeId> {
    if substitution.is_empty() {
        return Some(ty);
    }
    let original = types.get(ty)?.clone();
    let substituted = match original.clone() {
        TypeKind::Parameter(parameter) => {
            return Some(substitution.get(&parameter).copied().unwrap_or(ty))
        }
        TypeKind::Tuple(elements) => {
            TypeKind::Tuple(substitute_shape_types(types, &elements, substitution)?)
        }
        TypeKind::InlineArray { element, length } => TypeKind::InlineArray {
            element: substitute_shape_type(types, element, substitution)?,
            length,
        },
        TypeKind::Slice { element } => TypeKind::Slice {
            element: substitute_shape_type(types, element, substitution)?,
        },
        TypeKind::Reference { mode, target } => TypeKind::Reference {
            mode,
            target: substitute_shape_type(types, target, substitution)?,
        },
        TypeKind::Nominal {
            definition,
            arguments,
        } => TypeKind::Nominal {
            definition,
            arguments: substitute_shape_types(types, &arguments, substitution)?,
        },
        TypeKind::Closure {
            body,
            arguments,
            vacancies,
        } => TypeKind::Closure {
            body,
            arguments: substitute_shape_types(types, &arguments, substitution)?,
            vacancies,
        },
        TypeKind::GeneratorFrame { body, arguments } => TypeKind::GeneratorFrame {
            body,
            arguments: substitute_shape_types(types, &arguments, substitution)?,
        },
        TypeKind::Function(signature) => {
            let mut callable = types.callable(signature)?.clone();
            for parameter in &mut callable.parameters {
                parameter.passing_type =
                    substitute_shape_type(types, parameter.passing_type, substitution)?;
            }
            callable.result = substitute_shape_type(types, callable.result, substitution)?;
            TypeKind::Function(types.callable_id(&callable)?)
        }
        _ => return Some(ty),
    };
    if substituted == original {
        Some(ty)
    } else {
        types.id_of(&substituted)
    }
}

fn substitute_shape_types(
    types: &TypeInterner,
    elements: &[TypeId],
    substitution: &BTreeMap<GenericParamId, TypeId>,
) -> Option<Vec<TypeId>> {
    elements
        .iter()
        .map(|element| substitute_shape_type(types, *element, substitution))
        .collect()
}

/// Materialize the fields of generic values before the immutable layout
/// pass. A caller can own a wrapper without ever naming its private fields.
/// Follow new instantiations only and stop at recursive declarations.
pub(crate) fn intern_field_types(types: &mut TypeInterner, definitions: &Definitions) {
    fn expand(
        types: &mut TypeInterner,
        definitions: &Definitions,
        ty: TypeId,
        path: &mut BTreeSet<crate::ids::TypeDefId>,
    ) {
        let Some(TypeKind::Nominal {
            definition,
            arguments,
        }) = types.get(ty)
        else {
            return;
        };
        let id = *definition;
        let Some(record) = definitions.type_def(id) else {
            return;
        };
        if arguments.is_empty()
            || record.builtin().is_some()
            || path.len() == MAX_FIELD_DEPTH
            || !path.insert(id)
        {
            return;
        }

        let substitution = TypeSubstitution::from_pairs(
            record
                .generics
                .iter()
                .map(|p| p.id)
                .zip(arguments.iter().copied()),
        );
        let start = types.len();
        let fields = record
            .fields()
            .unwrap_or_default()
            .iter()
            .map(|field| field.ty);
        let payloads = record
            .variants()
            .unwrap_or_default()
            .iter()
            .flat_map(|v| v.payload.iter().copied());
        for field in fields.chain(payloads) {
            types.substitute(field, &substitution);
        }
        for raw in start..types.len() {
            expand(types, definitions, TypeId::from_raw(raw as u64), path);
        }
        path.remove(&id);
    }
    let mut path = BTreeSet::new();
    for raw in 0..types.len() {
        expand(types, definitions, TypeId::from_raw(raw as u64), &mut path);
    }
}

fn generator_frame_body(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<BodyId> {
    // A reference to a generator frame is a borrow, not an owned frame value.
    // Marking it as a frame would make cleanup destroy the borrowed frame's
    // inline body cells. Boxed frames remain owned values behind their handle.
    match types.get(ty) {
        Some(TypeKind::GeneratorFrame { body, .. }) => Some(*body),
        Some(TypeKind::Nominal {
            definition,
            arguments,
        }) if definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Box) =>
        {
            arguments
                .first()
                .and_then(|argument| generator_frame_body(types, definitions, *argument))
        }
        _ => None,
    }
}

/// Resolve the generator body and its frame type arguments through references
/// and boxes.
fn generator_frame_signature(
    types: &TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> Option<(BodyId, Vec<TypeId>)> {
    match types.get(ty) {
        Some(TypeKind::GeneratorFrame { body, arguments }) => Some((*body, arguments.clone())),
        Some(TypeKind::Reference { target, .. }) => {
            generator_frame_signature(types, definitions, *target)
        }
        Some(TypeKind::Nominal {
            definition,
            arguments,
        }) if definitions
            .type_def(*definition)
            .and_then(|definition| definition.builtin())
            == Some(BuiltinType::Box) =>
        {
            arguments
                .first()
                .and_then(|argument| generator_frame_signature(types, definitions, *argument))
        }
        _ => None,
    }
}

/// Build the deterministic storage-origin, loan-origin, and selection tables.
///
/// Storage roles are visited in role order so the allocated origin IDs are
/// stable regardless of hash iteration. Existing borrow, resume, and generator
/// origins are reused; only loans that had no origin (slice split and matrix
/// role reservations) allocate a new one. Selections are reserved in field,
/// dynamic-element, and matrix-point order.
fn build_origin_metadata(
    body: BodyId,
    shape: &ContextShape,
    borrow_origins: &BTreeMap<ProgramPoint, LoanOriginId>,
    roles: &mut BodyRoleAllocator<'_>,
) -> Result<OriginMetadata, PrepareError> {
    let mut storage_sites: BTreeMap<StorageRoleId, StorageOriginSite> = BTreeMap::new();

    for (local, slot) in shape.direct_locals() {
        for storage in shape.footprint(*slot) {
            storage_sites
                .entry(*storage)
                .or_insert(StorageOriginSite::Local { local: *local });
        }
    }
    for (slot, path) in shape.field_paths() {
        for storage in shape.footprint(*slot) {
            let site = match path.steps.last() {
                Some(FieldStep::Element(index)) => StorageOriginSite::Element {
                    base: path.base,
                    index: *index,
                },
                _ => StorageOriginSite::Field {
                    base: path.base,
                    steps: path.steps.clone(),
                },
            };
            storage_sites.entry(*storage).or_insert(site);
        }
    }
    for (&base, fields) in shape.env_fields() {
        for (index, &field) in fields.iter().enumerate() {
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            for &storage in shape.footprint(field) {
                storage_sites
                    .entry(storage)
                    .or_insert(StorageOriginSite::EnvironmentField { base, index });
            }
        }
    }
    if let Some(internal) = shape.generator_internal_roles() {
        storage_sites
            .entry(internal.storage)
            .or_insert(StorageOriginSite::GeneratorInternal { body });
    }
    if let Some(frame) = shape.generator_frame_schema() {
        for storage in &frame.yielded_storage {
            storage_sites
                .entry(*storage)
                .or_insert(StorageOriginSite::GeneratorYielded { body: frame.body });
        }
    }
    for (point, roles) in shape.matrix_roles_map() {
        for (index, storage) in roles.storage.iter().enumerate() {
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            storage_sites
                .entry(*storage)
                .or_insert(StorageOriginSite::MatrixStorage {
                    point: *point,
                    index,
                });
        }
    }

    let mut storage_roles: BTreeSet<StorageRoleId> = storage_sites.keys().copied().collect();
    storage_roles.extend(shape.storage_allocations().keys().copied());
    let mut metadata = OriginMetadata::default();
    for storage in storage_roles {
        let origin = roles.alloc_storage_origin()?;
        metadata.storage_origins.insert(storage, origin);
        if let Some(site) = storage_sites.remove(&storage) {
            metadata.storage_origin_sites.insert(origin, site);
        }
    }

    let mut loan_sites: BTreeMap<LoanRoleId, LoanOriginSite> = BTreeMap::new();
    for (point, roles) in shape.borrows() {
        let Some(origin) = borrow_origins.get(point).copied() else {
            continue;
        };
        metadata.loan_origins.insert(roles.loan, origin);
        loan_sites
            .entry(roles.loan)
            .or_insert(LoanOriginSite::Borrow(*point));
    }
    for (point, roles) in shape.resume_loans() {
        metadata.loan_origins.insert(roles.loan, roles.origin);
        loan_sites
            .entry(roles.loan)
            .or_insert(LoanOriginSite::Resume(*point));
    }
    if let Some(internal) = shape.generator_internal_roles() {
        metadata.loan_origins.insert(internal.loan, internal.origin);
        loan_sites
            .entry(internal.loan)
            .or_insert(LoanOriginSite::GeneratorInternal(body));
    }
    for (point, roles) in shape.split_at_roles_map() {
        loan_sites
            .entry(roles.prefix_loan)
            .or_insert(LoanOriginSite::SplitAtPrefix(*point));
        loan_sites
            .entry(roles.suffix_loan)
            .or_insert(LoanOriginSite::SplitAtSuffix(*point));
    }
    for (point, roles) in shape.matrix_roles_map() {
        for (index, loan) in roles
            .domain_loans
            .iter()
            .chain(roles.element_loans.iter())
            .enumerate()
        {
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            loan_sites
                .entry(*loan)
                .or_insert(LoanOriginSite::MatrixRole {
                    point: *point,
                    index,
                });
        }
    }
    for (loan, site) in loan_sites {
        let origin = match metadata.loan_origins.get(&loan) {
            Some(origin) => *origin,
            None => {
                let origin = roles.alloc_loan_origin()?;
                metadata.loan_origins.insert(loan, origin);
                origin
            }
        };
        metadata.loan_origin_sites.entry(origin).or_insert(site);
    }

    for (slot, path) in shape.field_paths() {
        let id = roles.alloc_selection()?;
        let selection = match path.steps.last() {
            Some(FieldStep::Element(index)) => {
                SelectionRecord::element(id, Some(*slot), path.base, Some(*index))
            }
            _ => SelectionRecord::field(id, *slot, path.base, path.steps.clone()),
        };
        metadata.selections.insert(id, selection);
    }
    for (base, fields) in shape.env_fields() {
        for (index, slot) in fields.iter().enumerate() {
            let id = roles.alloc_selection()?;
            metadata.selections.insert(
                id,
                SelectionRecord {
                    id,
                    kind: crate::analysis::shape::SelectionKind::Field,
                    slot: Some(*slot),
                    base: Some(*base),
                    index: Some(u64::try_from(index).unwrap_or(u64::MAX)),
                    steps: Vec::new(),
                    point: None,
                    group: None,
                },
            );
        }
    }
    for element in shape.element_places().values() {
        if element.index.is_none() {
            let id = roles.alloc_selection()?;
            metadata
                .selections
                .insert(id, SelectionRecord::element(id, None, element.base, None));
        }
    }
    for (point, matrix_roles) in shape.matrix_roles_map() {
        let id = roles.alloc_selection()?;
        metadata.selections.insert(
            id,
            SelectionRecord::row(id, *point, matrix_roles.groups.take_selected),
        );
    }

    Ok(metadata)
}

/// Which exclusive-reference parameters can have their child contents cleared
/// by a length-changing intrinsic without leaving per-child facts behind.
fn parameter_clears_children(
    body: &TypedBody,
    definitions: &Definitions,
    parameter_slots: &[SlotId],
) -> Vec<bool> {
    let parameter_locals: Vec<LocalId> = body
        .iter_locals()
        .filter(|(_, declaration)| declaration.role == LocalRole::Parameter)
        .map(|(local, _)| local)
        .collect();
    let mut result = vec![false; parameter_slots.len()];
    if parameter_locals.len() != parameter_slots.len() {
        return result;
    }
    let roots = reference_root_aliases(body, |_| true);
    for (_, block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            arguments,
            ..
        } = &block.terminator.kind
        else {
            continue;
        };
        let kind = definitions
            .intrinsic(*intrinsic)
            .map(|definition| definition.intrinsic_kind);
        if kind != Some(IntrinsicKind::Clear) {
            continue;
        }
        for argument in arguments {
            let Some(local) = argument.operand.as_local() else {
                continue;
            };
            let mut candidates: BTreeSet<LocalId> = roots.get(&local).cloned().unwrap_or_default();
            candidates.insert(local);
            for (index, parameter) in parameter_locals.iter().enumerate() {
                if candidates.contains(parameter) {
                    result[index] = true;
                }
            }
        }
    }
    result
}

/// Restrict path-specific constants to evaluated indices. A binding can
/// have different values at two uses, even in a single basic block.
fn index_candidates(
    body: &TypedBody,
    definitions: &Definitions,
    known: &BTreeMap<LocalId, u64>,
) -> BTreeSet<LocalId> {
    let mut candidates = BTreeSet::new();
    let mut consider = |local| {
        if body.locals[local].role == LocalRole::Temporary && !known.contains_key(&local) {
            candidates.insert(local);
        }
    };
    for (_, place) in body.iter_places() {
        for step in &place.projections {
            match *step {
                Projection::Index(i) => consider(i),
                Projection::Subslice { start, end } => {
                    start.into_iter().chain(end).for_each(&mut consider);
                }
                _ => {}
            }
        }
    }
    for (_, block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target: CallTarget::Intrinsic(id),
            arguments,
            ..
        } = &block.terminator.kind
        else {
            continue;
        };
        if matches!(
            definitions.intrinsic(*id).map(|d| d.intrinsic_kind),
            Some(IntrinsicKind::Remove | IntrinsicKind::SplitAt)
        ) {
            if let Some(index) = arguments.get(1).and_then(|arg| arg.operand.as_local()) {
                consider(index);
            }
        }
    }
    candidates
}

/// A slice starts at the lower bound in its source sequence. A reborrow
/// must add the offset of the source view before its holder can end.
fn view_start(
    path: &Place,
    indices: &BTreeMap<LocalId, u64>,
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
) -> ViewStart {
    let (prefix, lower) = match path.projections.split_last() {
        Some((Projection::Subslice { start, .. }, prefix)) => (prefix, *start),
        _ => (path.projections.as_slice(), None),
    };
    let known = lower.map_or(Some(0), |local| indices.get(&local).copied());
    let absolute = known.map_or(ViewStart::Unknown, ViewStart::Absolute);
    if !matches!(prefix.last(), Some(Projection::Dereference)) {
        return absolute;
    }
    let sequence = Place::new(path.base, prefix.to_vec());
    match resolve_place_value_type(types, definitions, body, &sequence).and_then(|ty| types.get(ty))
    {
        Some(TypeKind::Slice { .. }) => match (known, lower) {
            (Some(start), _) => ViewStart::Relative(start),
            (_, Some(local)) => ViewStart::RelativeIndex(local),
            _ => ViewStart::Unknown,
        },
        Some(_) => absolute,
        None => ViewStart::Unknown,
    }
}

/// Specialize reads through shared views and indices forwarded to helpers.
/// Writes use the prepared member vocabulary on both sides of a call.
fn index_parameters(
    body: &TypedBody,
    types: &TypeInterner,
    writes: &BTreeMap<LocalId, Vec<LocalWriteSource>>,
) -> BTreeMap<LocalId, usize> {
    let mut result = BTreeMap::new();
    let mut uses = BTreeSet::new();
    for (_, place) in body.iter_places() {
        if !matches!(
            types.get(body.locals[place.base].ty),
            Some(TypeKind::Reference {
                mode: RefMode::Shared,
                ..
            })
        ) {
            continue;
        }
        for step in &place.projections {
            if let Projection::Index(i) | Projection::Subslice { start: Some(i), .. } = step {
                uses.insert(*i);
            }
        }
    }
    if uses.is_empty() {
        return result;
    }
    for (_, block) in body.iter_blocks() {
        if let TerminatorKind::Call {
            target: CallTarget::Direct(_),
            arguments,
            ..
        } = &block.terminator.kind
        {
            uses.extend(arguments.iter().filter_map(|arg| arg.operand.as_local()));
        }
    }
    // Reassignment and exclusive borrowing add possible writes. Only
    // single-definition copies are equal to their incoming argument.
    for (index, (id, decl)) in body
        .iter_locals()
        .filter(|(_, d)| d.role == LocalRole::Parameter)
        .enumerate()
    {
        if matches!(
            types.get(decl.ty),
            Some(TypeKind::Integer(crate::types::IntType::Usize))
        ) && writes[&id].len() == 1
        {
            result.insert(id, index);
        }
    }
    while !result.is_empty() {
        let before = result.len();
        for (&local, sources) in writes {
            if let [LocalWriteSource::Local(from)] = sources.as_slice() {
                if let Some(&index) = result.get(from) {
                    result.insert(local, index);
                }
            }
        }
        if result.len() == before {
            break;
        }
    }
    result.retain(|local, _| {
        uses.contains(local) && body.locals[*local].role == LocalRole::Temporary
    });
    result
}

/// Prepare one body shape using a globally shared role allocator.
///
/// Every local receives a fresh slot, storage role, and allocation role. Every
/// place maps to its base local's slot. Every `Borrow` point reserves a loan
/// role and origin. The returned shape is deterministic for a given body and
/// allocator state.
pub fn prepare_body_shape(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    allocator: &mut RoleAllocator,
) -> Result<PreparedBodyShape, PrepareError> {
    prepare_body_shape_with_constants(body, types, definitions, None, allocator)
}

/// Prepare one body shape while resolving constant index values.
///
/// The constant pool lets preparation prove that an index local always holds
/// the same integer constant. Callers without a pool retain the coarse element
/// family behavior.
pub fn prepare_body_shape_with_constants(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    constants: Option<&ConstantPool>,
    allocator: &mut RoleAllocator,
) -> Result<PreparedBodyShape, PrepareError> {
    let session = crate::mir::symbolic::ProofSession::default();
    let layout = prepare_body_layout(
        body,
        types,
        definitions,
        constants,
        allocator,
        Some(&session),
        std::sync::Arc::new(ClosureCandidates::all(definitions)),
    )?;
    if let Some(pool) = constants {
        layout.shape.prepare_proofs(&session, body, types, pool);
    }
    Ok(layout)
}

/// Reuse the solver across body layouts. A callback can reach a body that
/// has no direct edge from a specialization root.
pub(crate) fn prepare_body_layout(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    constants: Option<&ConstantPool>,
    allocator: &mut RoleAllocator,
    session: Option<&crate::mir::symbolic::ProofSession>,
    closures: std::sync::Arc<ClosureCandidates>,
) -> Result<PreparedBodyShape, PrepareError> {
    // The constant pool lives for the entire program. A returned literal
    // from a different body and a locally created one can meet at a join.
    // Share their immutable storage, keeping loan identities body-local.
    if allocator.literals.is_none() && constants.is_some_and(ConstantPool::has_byte_strings) {
        let mut roles = allocator.begin_body();
        let pool = (
            roles.alloc_slot()?,
            roles.alloc_storage_role()?,
            roles.alloc_allocation_role()?,
        );
        roles.finish();
        allocator.literals = Some(pool);
    }
    let literals = allocator.literals;
    let mut roles = allocator.begin_body();
    let mut builder = ContextShape::builder();
    builder.shape.closure_candidates = closures;
    builder.shape.literal_pool = literals;
    builder.shape.view_scope = Some(body.id);
    let mut next_group_role = 0_u32;
    let mut local_slots: BTreeMap<LocalId, SlotId> = BTreeMap::new();
    let mut local_types: BTreeMap<SlotId, TypeId> = BTreeMap::new();
    let mut parameter_slots = Vec::new();
    let mut parameter_modes = Vec::new();
    let mut return_slot = None;
    let mut parameter_index = 0_u32;

    let env_local = body.iter_locals().find_map(|(local, declaration)| {
        matches!(declaration.role, LocalRole::Environment).then_some(local)
    });
    let constructors = closure_constructors(body);
    for (local, declaration) in body.iter_locals() {
        let slot = roles.alloc_slot()?;
        let storage = roles.alloc_storage_role()?;
        let allocation = roles.alloc_allocation_role()?;
        local_slots.insert(local, slot);
        local_types.insert(slot, declaration.ty);
        if types.get(declaration.ty) == Some(&TypeKind::Bool) {
            builder.shape.boolean_slots.insert(slot);
        }
        if matches!(types.get(declaration.ty), Some(TypeKind::Function(_))) {
            builder.shape.callable_locals.insert(slot, local);
        }

        let mode = reference_mode(types, declaration.ty);
        let is_env_parameter = body.kind == BodyKind::Closure && Some(local) == env_local;
        let convention = if mode.is_some() || is_env_parameter {
            OwnershipConvention::Reference
        } else {
            OwnershipConvention::OrdinaryValue
        };
        let writable = declaration.binding_mutability.is_mutable()
            || declaration.binding_mutability == crate::mir::BindingMutability::Reborrowable
            || matches!(declaration.role, LocalRole::Temporary);

        builder = builder
            .direct_local(local, slot)
            .slot_footprint(slot, [storage])
            .storage_allocation(storage, allocation);
        if generator_frame_body(types, definitions, declaration.ty).is_some() {
            builder = builder.generator_frame_slot(slot);
        }
        if let Some(labels) = variant_labels_for_type(types, definitions, declaration.ty) {
            builder = builder.variant_observation(local, slot, labels);
        }
        if matches!(
            nominal_builtin(types, definitions, declaration.ty),
            Some(BuiltinType::Matrix | BuiltinType::RowView)
        ) {
            builder = builder.group_role(slot, alloc_group_role(&mut next_group_role)?);
        }
        if writable {
            builder = builder.writable(slot);
        }
        if matches!(declaration.role, LocalRole::Temporary) {
            builder = builder.temporary(slot);
        }
        if matches!(
            types.get(declaration.ty),
            Some(TypeKind::Internal(InternalType::CallableEnvironment))
        ) {
            builder = builder.callable_environment_slot(slot);
        }

        let env_bearing = env_bearing_value_type(types, definitions, declaration.ty)
            || (body.kind == BodyKind::Closure && Some(local) == env_local);
        if env_bearing {
            let (environment, fallback) = if is_env_parameter {
                (Some(body.id), capture_place_capacity(body, env_local))
            } else if let (LocalRole::Temporary, Some(&(closure, count))) =
                (declaration.role, constructors.get(&local))
            {
                (Some(closure), count)
            } else {
                (None, DEFAULT_ENV_CAPACITY)
            };
            let layout = EnvironmentLayout::for_value(
                types,
                definitions,
                &builder.shape.closure_candidates,
                declaration.ty,
                environment,
                fallback,
            )?;
            layout.allocate(slot, &mut roles, &mut builder, &mut local_types)?;
        }

        if matches!(declaration.role, LocalRole::Parameter) {
            builder = builder.parameter(slot, convention, mode);
            if matches!(mode, Some(RefMode::Exclusive)) {
                let port = BoundaryPortId::from_u32(parameter_index);
                let index = parameter_index as usize;
                let obligation = if signature_permits_vacancy(definitions, body.signature, index) {
                    ExitObligation::vacant(port, slot)
                } else {
                    ExitObligation::new(port, slot)
                };
                builder = builder.exit_obligation(obligation);
            }
            parameter_slots.push(slot);
            parameter_modes.push(mode);
            parameter_index = parameter_index.saturating_add(1);
        }
        if local == body.return_local {
            return_slot = Some(slot);
        }
    }

    // Allocate the finite inline field layout for every local whose value is a
    // nominal struct, tuple, or enum. The recursion is deterministic (local
    // order, then declaration order) and stops at indirection or a generic
    // parameter.
    let updates = PathUpdates::collect(body);
    let mut array_lengths = analyze_array_lengths(
        body,
        types,
        definitions,
        &local_slots,
        &mut builder.shape.fixed_array_lengths,
        &updates,
    );
    let array_path_lengths =
        analyze_array_path_lengths(body, types, definitions, &local_slots, &updates);
    if let Some(constants) = constants {
        builder.shape.boolean_literals = constants
            .iter()
            .filter_map(|(id, value)| match value {
                Constant::Bool(value) => Some((id, *value)),
                _ => None,
            })
            .collect();
    }
    let mut constant_indices = BTreeMap::new();
    let writes = local_write_sources(body, constants);
    builder.shape.index_parameters = index_parameters(body, types, &writes);
    builder.shape.stable_views = body
        .iter_locals()
        .filter_map(|(id, decl)| {
            (decl.binding_mutability.is_mutable()
                && matches!(types.get(decl.ty), Some(TypeKind::Reference { .. }))
                && writes.get(&id).is_some_and(|sources| sources.len() == 1))
            .then_some(id)
        })
        .collect();
    for (local, value) in analyze_local_constants(&writes, constants) {
        match value {
            Scalar::Int(bits) => {
                if let Ok(index) = u64::try_from(bits) {
                    constant_indices.insert(local, index);
                    builder = builder.constant_local(local, index);
                }
            }
            Scalar::Bool(value) => builder = builder.branch_constant(local, value),
        }
    }
    let cleanups = build_cleanup_sets(std::iter::once(body), &FrameLayouts::new());
    if let (Some(pool), Some(session)) = (constants, session) {
        let indices = crate::mir::symbolic::constant_indices(
            session,
            body,
            types,
            pool,
            &cleanups,
            index_candidates(body, definitions, &constant_indices),
        );
        for (local, index) in indices {
            constant_indices.insert(local, index);
            builder = builder.constant_local(local, index);
        }
    }
    let mut indexed_references = BTreeMap::<_, BTreeSet<_>>::new();
    let edits = prepare_array_edit_lengths(body, types, definitions, &constant_indices);
    let mut lengths_before = BTreeMap::new();
    for (root, edits) in edits {
        array_lengths.insert(local_slots[&root], edits.capacity);
        lengths_before.extend(edits.lengths_before);
    }
    builder = builder.array_edit_lengths(lengths_before);
    for (_, place) in body.iter_places() {
        let Some(root) = local_slots.get(&place.base) else {
            continue;
        };
        let mut path = Vec::new();
        for step in structural_prefix_steps(place, &constant_indices).unwrap_or_default() {
            if let FieldStep::Element(index) = step {
                indexed_references
                    .entry((*root, path.clone()))
                    .or_default()
                    .insert(index);
            }
            path.push(step);
        }
    }
    // A moved array can pass through several compiler temporaries. Prepare
    // the same selected element paths on each local that carries the value.
    if !indexed_references.is_empty() {
        let mut links: BTreeMap<SlotId, Vec<SlotId>> = BTreeMap::new();
        for (destination, sources) in writes {
            for source in sources {
                if let LocalWriteSource::Local(source) = source {
                    let left = local_slots[&source];
                    let right = local_slots[&destination];
                    links.entry(left).or_default().push(right);
                    links.entry(right).or_default().push(left);
                }
            }
        }
        let mut queued: Vec<_> = indexed_references.keys().cloned().collect();
        while let Some((slot, path)) = queued.pop() {
            let indices = indexed_references[&(slot, path.clone())].clone();
            for next in links.get(&slot).into_iter().flatten() {
                let key = (*next, path.clone());
                let selected = indexed_references.entry(key.clone()).or_default();
                if !indices.is_subset(selected) {
                    selected.extend(&indices);
                    queued.push(key);
                }
            }
        }
    }
    let arrays = ArrayLayout {
        array_lengths,
        array_path_lengths,
        indexed_references,
    };
    for (slot, ty) in local_types.clone() {
        if builder.shape.is_field_slot(slot) {
            continue;
        }
        builder = InlineFields::new(
            types,
            definitions,
            &mut roles,
            &mut local_types,
            &arrays,
            &mut next_group_role,
        )
        .allocate(builder, slot, slot, ty, &[])?;
    }

    let return_slot = return_slot.ok_or(PrepareError::MissingReturnLocal { body: body.id })?;
    if let Some(result_exit) = local_types
        .get(&return_slot)
        .and_then(|ty| result_exit_for_type(types, definitions, *ty))
    {
        builder = builder.result_exit(result_exit);
    }

    if body.kind == BodyKind::Generator {
        let internal = GeneratorInternalRoles::new(
            roles.alloc_loan_role()?,
            roles.alloc_loan_origin()?,
            roles.alloc_storage_role()?,
        );
        builder = builder.generator_internal(internal);
        let yielded_slot = roles.alloc_slot()?;
        let yielded_storage = roles.alloc_storage_role()?;
        builder = builder.generator_frame(GeneratorFrameSchema::new(
            body.id,
            local_slots.clone(),
            internal,
            yielded_slot,
            vec![yielded_storage],
        ));
    }

    let is_scalar = |ty| {
        matches!(
            types.get(ty),
            Some(TypeKind::Bool | TypeKind::Void | TypeKind::Integer(_) | TypeKind::Float(_))
        )
    };
    for (place, path) in body.iter_places() {
        let Some(slot) = local_slots.get(&path.base).copied() else {
            return Err(PrepareError::UnknownLocal {
                body: body.id,
                local: path.base,
            });
        };
        let value_type = walk_place_type(types, definitions, body, path, |index, ty| {
            if path.projections[index] == Projection::Dereference
                && nominal_builtin(types, definitions, ty) == Some(BuiltinType::Box)
            {
                builder
                    .shape
                    .box_dereferences
                    .entry(path.base)
                    .or_default()
                    .insert(path.projections[..index].to_vec(), ty);
            }
        });
        // A capture starts at its own slot after the hidden environment prefix.
        let capture = capture_field_prefix_index(path, env_local);
        let projections = if capture.is_some() {
            &path.projections[2..]
        } else {
            path.projections.as_slice()
        };
        if projections.contains(&Projection::Dereference) && value_type.is_some_and(is_scalar) {
            builder.shape.scalar_projections.insert(place);
        }
        // A projection inside a captured record can borrow a single field.
        if let Some(index) = capture {
            if let Some(field_slot) = builder.shape.env_field_slot(slot, index) {
                let payload = Place::new(path.base, projections.to_vec());
                let projected =
                    structural_slot(&builder.shape, field_slot, &payload, &constant_indices);
                builder = builder.capture_field(place, slot, index, projected);
                if let Some(value_type) = value_type {
                    let copyable =
                        crate::types::properties::is_copyable_shape(definitions, types, value_type);
                    builder = builder
                        .place_value_type(place, value_type)
                        .place_copyable(place, copyable);
                    if is_sequence_index_place(types, definitions, body, path) {
                        let (array, _) = element_place_details(
                            &payload,
                            field_slot,
                            &builder.shape,
                            &constant_indices,
                        );
                        builder = builder.element_place(place, array, value_type);
                    }
                }
                continue;
            }
        }
        let exact_slot = structural_slot(&builder.shape, slot, path, &constant_indices);
        builder = builder.place(place, exact_slot);
        if let Some(value_type) = value_type {
            if matches!(
                path.projections.as_slice(),
                [
                    Projection::Dereference,
                    Projection::Index(_) | Projection::Subslice { .. }
                ]
            ) {
                if let Some(TypeKind::Reference { target, .. }) =
                    types.get(body.locals[path.base].ty)
                {
                    if let Some(TypeKind::Slice { element }) = types.get(*target) {
                        if matches!(
                            types.get(*element),
                            Some(TypeKind::Bool | TypeKind::Integer(_) | TypeKind::Float(_))
                        ) {
                            builder
                                .shape
                                .scalar_slice_selections
                                .insert(place, *element);
                        }
                    }
                }
            }
            if matches!(
                path.projections.as_slice(),
                [
                    Projection::Dereference,
                    Projection::Index(_) | Projection::IndexCursor(_) | Projection::Subslice { .. }
                ]
            ) && is_scalar(value_type)
                && body
                    .local_type(path.base)
                    .and_then(|ty| reference_mode(types, *ty))
                    == Some(RefMode::Shared)
            {
                builder.shape.shared_scalar_projections.insert(place);
            }
            let copyable =
                crate::types::properties::is_copyable_shape(definitions, types, value_type);
            builder = builder
                .place_value_type(place, value_type)
                .place_copyable(place, copyable);
            if is_sequence_index_place(types, definitions, body, path) {
                let (element_base, index) =
                    element_place_details(path, slot, &builder.shape, &constant_indices);
                builder = match index {
                    Some(index) => {
                        builder.element_place_index(place, element_base, value_type, index)
                    }
                    None => builder.element_place(place, element_base, value_type),
                };
            }
        }
    }

    // Reserve a member layout for both rows[i].field and (*row).field
    // when row can hold a reference to rows[i]. The transfer checks the
    // live grant before it uses a layout reached through a local.
    let indexed = |path: &Place| {
        matches!(
            path.projections
                .iter()
                .rev()
                .find(|step| !matches!(step, Projection::Field(_) | Projection::TupleField(_))),
            Some(Projection::Index(_) | Projection::IndexCursor(_))
        )
    };
    let member_refs = updates.roots(indexed);
    let mut borrow_origins = BTreeMap::new();
    // All literal slices in a body are immutable and live for the whole
    // program. As with copies of one shared reference, track their holders
    // separately but give them one target and loan. A call with a different
    // literal need not specialize the entire callee graph again.
    let mut literal_loan = None;
    for (block, basic_block) in body.iter_blocks() {
        for (index, operation) in basic_block.operations.iter().enumerate() {
            let point = ProgramPoint::new(block, u32::try_from(index).unwrap_or(u32::MAX));
            if let OperationKind::Constant { value, .. } = operation.kind {
                if constants.and_then(|pool| pool.bytes(value)).is_some() {
                    let (slot, storage, allocation) = literals.expect("prepared byte string pool");
                    let (loan, origin) = match literal_loan {
                        Some(loan) => loan,
                        None => *literal_loan
                            .insert((roles.alloc_loan_role()?, roles.alloc_loan_origin()?)),
                    };
                    let mut literal = BorrowRoles::new(loan, allocation, vec![storage]);
                    literal.static_target = Some(slot);
                    builder = builder
                        .slot_footprint(slot, [storage])
                        .storage_allocation(storage, allocation)
                        .copyable(slot, true)
                        .borrow(point, literal, RefMode::Shared);
                    borrow_origins.insert(point, origin);
                }
                continue;
            }
            let OperationKind::Borrow {
                source,
                mode,
                destination,
            } = &operation.kind
            else {
                continue;
            };
            let Some(path) = body.place(*source) else {
                return Err(PrepareError::UnknownPlace {
                    body: body.id,
                    place: *source,
                });
            };
            let shape = &builder.shape;
            let missing = || PrepareError::UnknownLocal {
                body: body.id,
                local: path.base,
            };
            // A slice or dynamic index still pins its precise enclosing
            // sequence field. Use the same structural prefix as access
            // checking, including when the sequence is in a capture.
            let target = shape.place_slot(*source).ok_or_else(missing)?;
            let lender = if shape.is_element_slot(target) {
                shape.field_parent(target).ok_or_else(missing)?
            } else {
                target
            };
            let storage = *shape.footprint(target).first().ok_or_else(missing)?;
            let allocation = shape
                .footprint(lender)
                .first()
                .and_then(|role| shape.storage_allocation(*role))
                .ok_or_else(missing)?;
            let loan = roles.alloc_loan_role()?;
            let origin = roles.alloc_loan_origin()?;
            let mut borrow_roles = BorrowRoles::new(loan, allocation, vec![storage]);
            if let Some(field) = aggregate_field_index(path) {
                borrow_roles = borrow_roles.with_field(field);
            }
            let through_member = member_refs.contains_key(&path.base)
                && matches!(path.projections.as_slice(),
                    [Projection::Dereference, tail @ ..] if !tail.is_empty() &&
                        tail.iter().all(|p| matches!(p, Projection::Field(_) | Projection::TupleField(_))));
            if *mode == RefMode::Exclusive && (indexed(path) || through_member) {
                let member = roles.alloc_slot()?;
                let holder = shape.place_slot(*destination).ok_or_else(missing)?;
                let ty = shape.place_value_type(*source);
                builder = builder.slot_footprint(member, []);
                if let Some(ty) =
                    ty.filter(|&ty| member_kind(types, definitions, ty) == MemberKind::Independent)
                {
                    // A disjoint grant gives the callee a complete member.
                    // Its root type distinguishes moving that value from
                    // extracting one of its nested arrays.
                    local_types.insert(member, ty);
                    builder = InlineFields::new(
                        types,
                        definitions,
                        &mut roles,
                        &mut local_types,
                        &ArrayLayout::default(),
                        &mut next_group_role,
                    )
                    .allocate(builder, member, member, ty, &[])?;
                }
                // A resolved prefix already names its own field slot.
                // Only selectors after the first remaining index belong
                // to this family. A dereference starts a new path.
                let resolved = builder
                    .shape
                    .place_slot(*source)
                    .and_then(|slot| builder.shape.field_path(slot))
                    .filter(|field| Some(field.base) == builder.shape.direct_local_slot(path.base))
                    .map_or(0, |field| field.steps.len());
                let suffix = path.projections[resolved..]
                    .rsplit(|step| {
                        matches!(step, Projection::Dereference | Projection::Subslice { .. })
                    })
                    .next()
                    .unwrap_or_default();
                let mut tail = suffix.iter();
                if !through_member {
                    tail.find(|step| {
                        matches!(step, Projection::Index(_) | Projection::IndexCursor(_))
                    });
                }
                let path = tail
                    .map(MemberStep::from_projection)
                    .collect::<Option<_>>()
                    .ok_or_else(missing)?;
                builder.shape.indexed_reborrows.insert(
                    loan,
                    IndexedReborrow {
                        member,
                        holder,
                        through_member,
                        path,
                        independent: false,
                    },
                );
            }
            let start = view_start(path, &constant_indices, body, types, definitions);
            if let (
                RefMode::Shared,
                ViewStart::Absolute(lower),
                [Projection::Subslice { end, .. }],
            ) = (*mode, start, path.projections.as_slice())
            {
                // A dynamic upper bound can expose any remaining element.
                let limit = end
                    .and_then(|local| constant_indices.get(&local).copied())
                    .unwrap_or(u64::MAX);
                builder
                    .shape
                    .direct_slices
                    .insert(loan, (target, lower, limit));
            }
            builder.shape.view_starts.insert(loan, start);
            builder = builder.borrow(point, borrow_roles, *mode);
            borrow_origins.insert(point, origin);
        }
    }

    // Record every intrinsic call site's analysis kind from the explicit
    // registry. The transfer layer dispatches on this prepared fact rather
    // than recovering a kind from the numeric `IntrinsicId`.
    for (block, basic_block) in body.iter_blocks() {
        if let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            ..
        } = &basic_block.terminator.kind
        {
            if let Some(kind) = definitions
                .intrinsic(*intrinsic)
                .map(|definition| definition.intrinsic_kind)
            {
                let point = ProgramPoint::new(
                    block,
                    u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
                );
                builder = builder.intrinsic_kind(point, kind);
            }
        }
    }

    // Reserve a finite matrix role vocabulary per matrix intrinsic call site.
    // The transfer rules use these identities and never allocate roles.
    let mut selected_row_loans = BTreeSet::new();
    for (block, basic_block) in body.iter_blocks() {
        let TerminatorKind::Call {
            target: CallTarget::Intrinsic(intrinsic),
            destination,
            arguments,
            ..
        } = &basic_block.terminator.kind
        else {
            continue;
        };
        let kind = definitions
            .intrinsic(*intrinsic)
            .map(|definition| definition.intrinsic_kind);
        let point = ProgramPoint::new(
            block,
            u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
        );
        if matches!(
            kind,
            Some(IntrinsicKind::SplitAt | IntrinsicKind::SplitStrided | IntrinsicKind::SplitLane)
        ) {
            let roles = SplitAtRoles::new(
                roles.alloc_loan_role()?,
                roles.alloc_loan_role()?,
                roles.alloc_allocation_role()?,
            );
            // Only a contiguous split expresses its boundary in physical elements.
            // Strided halves and lanes still have the same disjoint loan roles.
            if kind == Some(IntrinsicKind::SplitAt) {
                let boundary = arguments
                    .get(1)
                    .and_then(|arg| arg.operand.as_local())
                    .and_then(|local| constant_indices.get(&local))
                    .map_or(ViewStart::Unknown, |&n| ViewStart::Relative(n));
                builder
                    .shape
                    .view_starts
                    .insert(roles.prefix_loan, ViewStart::Relative(0));
                builder
                    .shape
                    .view_starts
                    .insert(roles.suffix_loan, boundary);
            }
            builder = builder.split_at_roles(point, roles);
            if let Some(slot) = body
                .place(*destination)
                .and_then(|place| local_slots.get(&place.base))
                .copied()
            {
                builder = builder.split_at_result(slot);
            }
            continue;
        }
        if !matches!(
            kind,
            Some(
                IntrinsicKind::MatrixFromValues
                    | IntrinsicKind::MatrixRows
                    | IntrinsicKind::SplitRows
                    | IntrinsicKind::TakeRow
                    | IntrinsicKind::AppendRows
                    | IntrinsicKind::TryRowLayout
                    | IntrinsicKind::ElementMut
                    | IntrinsicKind::RecombineRows
            )
        ) {
            continue;
        }
        let groups = MatrixGroupRoles {
            full: alloc_group_role(&mut next_group_role)?,
            split_prefix: alloc_group_role(&mut next_group_role)?,
            split_suffix: alloc_group_role(&mut next_group_role)?,
            take_selected: alloc_group_role(&mut next_group_role)?,
            take_residual: alloc_group_role(&mut next_group_role)?,
            append_destination: alloc_group_role(&mut next_group_role)?,
            recombine: alloc_group_role(&mut next_group_role)?,
            element_family: alloc_group_role(&mut next_group_role)?,
        };
        let roles = MatrixRoles::new(
            roles.alloc_domain_port()?,
            groups,
            vec![roles.alloc_loan_role()?, roles.alloc_loan_role()?],
            vec![roles.alloc_loan_role()?],
            vec![roles.alloc_storage_role()?, roles.alloc_storage_role()?],
            roles.alloc_allocation_role()?,
        );
        if let Some(slot) = body
            .place(*destination)
            .and_then(|place| local_slots.get(&place.base))
            .copied()
        {
            match kind {
                Some(
                    IntrinsicKind::MatrixFromValues
                    | IntrinsicKind::MatrixRows
                    | IntrinsicKind::TakeRow
                    | IntrinsicKind::RecombineRows,
                ) => {
                    let role = match kind {
                        Some(IntrinsicKind::TakeRow) => groups.take_selected,
                        Some(IntrinsicKind::RecombineRows) => groups.recombine,
                        _ => groups.full,
                    };
                    builder = builder.group_role(slot, role);
                }
                Some(IntrinsicKind::SplitRows) => {
                    let (head, tail) = split_row_result_slots(body, *destination, &local_slots);
                    for (index, binding, role) in [
                        (0, head, groups.split_prefix),
                        (1, tail, groups.split_suffix),
                    ] {
                        if let Some(field) =
                            builder.shape.field_slot(slot, &[FieldStep::Tuple(index)])
                        {
                            builder = builder.group_role(field, role);
                        }
                        if let Some(binding) = binding {
                            builder = builder.group_role(binding, role);
                        }
                    }
                }
                _ => {}
            }
            if matches!(kind, Some(IntrinsicKind::TakeRow)) {
                selected_row_loans.insert(roles.domain_loans[0]);
                if let Some(place) = body.place(*destination) {
                    if let Some(ty) = resolve_place_value_type(types, definitions, body, place) {
                        if let Some(none_variant) = option_none_variant(types, definitions, ty) {
                            builder = builder.take_none_variant(slot, none_variant);
                        }
                    }
                }
                if let Some(residual) =
                    take_row_residual_slot(&basic_block.operations, arguments, body, &local_slots)
                {
                    builder = builder.take_residual_slot(slot, residual);
                }
            }
        }
        builder = builder.matrix_roles(point, roles);
    }

    // Reserve one yielded-child loan role for every generator resume site. The
    // frame place's prepared type identifies the resumed generator body when it
    // is a direct frame or an exclusive/shared reference to one.
    for (block, basic_block) in body.iter_blocks() {
        if let TerminatorKind::Call {
            target: CallTarget::GeneratorResume { frame },
            ..
        } = &basic_block.terminator.kind
        {
            let point = ProgramPoint::new(
                block,
                u32::try_from(basic_block.operations.len()).unwrap_or(u32::MAX),
            );
            let signature = body
                .place(*frame)
                .and_then(|place| resolve_place_value_type(types, definitions, body, place))
                .and_then(|ty| generator_frame_signature(types, definitions, ty));
            let (generator, type_arguments) = match signature {
                Some((generator, arguments)) => (Some(generator), arguments),
                None => (None, Vec::new()),
            };
            let roles = ResumeRoles::new(
                roles.alloc_loan_role()?,
                roles.alloc_loan_origin()?,
                generator,
                type_arguments,
            );
            builder = builder.resume(point, roles);
        }
    }

    // Closure signatures live in the program signature table rather than the
    // declaration table. A closure body inherits its enclosing generic scope,
    // but its signature id can collide with an unrelated declaration entry, so
    // it must not be read through `Definitions`. Recover the parameters
    // from the local and capture types.
    let generic_params = if body.kind == BodyKind::Closure {
        closure_generic_params(body, types, definitions)
    } else {
        definitions
            .signatures()
            .get(body.signature)
            .map(|signature| signature.generics.clone())
            .unwrap_or_default()
    };
    if let Some(env) = env_local {
        if body.kind == BodyKind::Closure {
            if let Some(slot) = local_slots.get(&env).copied() {
                builder = builder.env_parameter(slot);
            }
        }
    }
    let parameter_clears_children = parameter_clears_children(body, definitions, &parameter_slots);
    let (moves, yield_sequence) = constants
        .map(|constants| super::guarded_moves::prove(body, constants, &cleanups, &constant_indices))
        .unwrap_or_default();
    builder.shape.guarded_moves = moves;
    if body.kind == BodyKind::Function {
        builder.shape.plain_locals = body
            .iter_locals()
            .filter_map(|(id, local)| {
                let ty = local.ty;
                (is_scalar(ty)
                    || (crate::types::markers::plain_data(definitions, types, ty)
                        && !crate::types::type_requires_cleanup(definitions, types, ty)))
                .then_some(id)
            })
            .collect();
    }
    builder.shape.drop_access = prepare_drop_access(body, types, definitions);
    builder = builder
        .parameter_clears_children(parameter_clears_children)
        .cleanup_sets(cleanups);
    let mut shape = finish_shape(builder, &local_types, return_slot, definitions, types);
    shape.empty_edges = empty_count_edges(body, &shape);
    shape.selected_row_loans = selected_row_loans;
    shape.array_payload_borrows = shape
        .borrows()
        .iter()
        .filter_map(|(point, roles)| {
            let OperationKind::Borrow { source, .. } = body.operation_at(*point)?.kind else {
                return None;
            };
            let place = body.place(source)?;
            let mut ty = *body.local_type(place.base)?;
            for step in &place.projections {
                if matches!(
                    step,
                    Projection::Index(_) | Projection::IndexCursor(_) | Projection::Subslice { .. }
                ) && nominal_builtin(types, definitions, ty) == Some(BuiltinType::Array)
                {
                    let index = match step {
                        Projection::Index(local) => constant_indices.get(local).copied(),
                        _ => None,
                    };
                    return Some((
                        roles.loan,
                        ArrayBorrow {
                            container: Some(ty),
                            index,
                        },
                    ));
                }
                ty = projected_value_type(types, definitions, ty, step)?;
            }
            None
        })
        .chain(
            shape
                .split_at_roles_map()
                .values()
                .flat_map(|roles| [roles.prefix_loan, roles.suffix_loan])
                .map(|loan| (loan, ArrayBorrow::default())),
        )
        .collect();
    shape.yield_sequence = yield_sequence;
    shape.origins = build_origin_metadata(body.id, &shape, &borrow_origins, &mut roles)?.into();

    roles.finish();

    Ok(PreparedBodyShape {
        body: body.id,
        shape,
        parameter_slots,
        parameter_modes,
        return_slot,
        generic_params,
        local_types,
    })
}

/// Additional layouts use the same template for every type substitution.
pub(crate) type ActivationLayouts = BTreeMap<BodyId, Vec<PreparedBodyShape>>;

/// Immutable prepared-shape table keyed by body, with a substitution cache.
#[derive(Clone, Debug, Default)]
pub struct PreparedBodyShapeTable {
    pub(crate) field_allocator: RoleAllocator,
    pub(crate) activations: ActivationLayouts,
    pub(crate) foreign_callbacks: BTreeSet<BodyId>,
    pub(crate) opaque_may_park: BTreeSet<BodyId>,
    pub(crate) destructors: BTreeMap<crate::ids::TypeDefId, (BodyId, LoanRoleId)>,
    entries: BTreeMap<BodyId, PreparedBodyShape>,
    instantiated: BTreeMap<(BodyId, Vec<TypeId>), ContextShape>,
    cleanup_sets: CleanupSetTable,
}

impl PreparedBodyShapeTable {
    /// Create an empty table.
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert or replace a prepared body shape.
    pub fn insert(&mut self, prepared: PreparedBodyShape) -> Option<PreparedBodyShape> {
        self.field_allocator.reserve_shape_fields(&prepared.shape);
        self.instantiated
            .retain(|(body, _), _| *body != prepared.body);
        self.entries.insert(prepared.body, prepared)
    }

    /// Resolve a prepared body shape.
    pub fn get(&self, body: BodyId) -> Option<&PreparedBodyShape> {
        self.entries.get(&body)
    }

    /// Index zero is the original layout. A reentrant activation can borrow
    /// from a suspended local in that layout and needs distinct roles.
    pub(crate) fn activation(&self, body: BodyId, index: usize) -> Option<&PreparedBodyShape> {
        if index == 0 {
            self.get(body)
        } else {
            self.activations.get(&body)?.get(index - 1)
        }
    }

    /// Iterate prepared bodies in body order.
    pub fn iter(&self) -> impl Iterator<Item = (BodyId, &PreparedBodyShape)> {
        self.entries.iter().map(|(body, shape)| (*body, shape))
    }

    /// Replace the program-wide explicit cleanup table.
    pub fn set_cleanup_sets(&mut self, cleanup_sets: CleanupSetTable) {
        self.cleanup_sets = cleanup_sets;
    }

    /// The program-wide explicit cleanup table.
    pub fn cleanup_sets(&self) -> &CleanupSetTable {
        &self.cleanup_sets
    }

    /// Resolve one prepared cleanup set.
    pub fn cleanup_set(&self, id: crate::ids::CleanupSetId) -> Option<&crate::mir::CleanupSet> {
        self.cleanup_sets.get(id)
    }

    /// Number of prepared bodies.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no body has been prepared.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The reserved internal self-loan role for one generator body.
    pub fn generator_internal_loan(&self, body: BodyId) -> Option<LoanRoleId> {
        self.entries
            .get(&body)
            .and_then(PreparedBodyShape::generator_internal_loan)
    }

    /// The reserved internal self-loan roles for one generator body.
    pub fn generator_internal_roles(&self, body: BodyId) -> Option<&GeneratorInternalRoles> {
        self.entries
            .get(&body)
            .and_then(PreparedBodyShape::generator_internal_roles)
    }

    /// Instantiate and cache a context shape for one body/type-argument pair.
    pub fn instantiate(
        &mut self,
        body: BodyId,
        type_args: &[TypeId],
        types: &mut TypeInterner,
        definitions: &Definitions,
    ) -> Result<&ContextShape, PrepareError> {
        let key = (body, type_args.to_vec());
        let entry = self.instantiated.entry(key);
        Ok(match entry {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let prepared = self
                    .entries
                    .get(&body)
                    .ok_or(PrepareError::MissingBody { body })?;
                let shape = prepared.instantiate_with_fields(
                    type_args,
                    types,
                    definitions,
                    &mut self.field_allocator,
                )?;
                entry.insert(shape)
            }
        })
    }
}
