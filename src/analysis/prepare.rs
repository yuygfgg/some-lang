//! Interprocedural preparation of globally unique body shapes.
//!
//! A [`RoleAllocator`] owns disjoint identifier ranges for every prepared body.
//! Each call to [`prepare_body_shape`] reserves one range per role domain, so
//! equal body-local indices from different bodies can never collide. The same
//! prepared shape is shared by every admitted type substitution; [`PreparedBodyShape::instantiate`]
//! only re-interns local types and recomputes copyability and conventions while
//! preserving every prepared role identity.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::facts::{GroupRoleId, GROUP_MASK_BITS};
use crate::analysis::limits::DEFAULT_MAX_INLINE_ARRAY_ELEMENTS;
use crate::analysis::partitions::ObservationLabel;
use crate::analysis::query::{ExitObligation, ExitObligationKind};
use crate::analysis::shape::{
    BorrowRoles, ContextShape, ContextShapeBuilder, FieldStep, GeneratorFrameSchema,
    GeneratorInternalRoles, LoanOriginSite, MatrixGroupRoles, MatrixRoles, OwnershipConvention,
    ResultExit, ResumeRoles, SelectionRecord, SplitAtRoles, StorageOriginSite,
};
use crate::ids::{
    AllocationRoleId, BodyId, BoundaryPortId, DomainPortId, GenericParamId, Idx, LoanOriginId,
    LoanRoleId, LocalId, PlaceId, ProgramPoint, SelectionId, SignatureId, SlotId, StorageOriginId,
    StorageRoleId, TypeId, VariantId,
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

/// Minimum capture-field capacity reserved for a closure or function slot.
///
/// The program-wide finite capture count is recovered from the prepared table
/// and trims this reservation at instantiation time. The minimum keeps a
/// closure passed into an already-prepared non-generic function shape large
/// enough to accept the caller's environment fields.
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
            PrepareError::EnvironmentTooLarge => {
                f.write_str("closure capture fields exceed the inline storage preparation limit")
            }
        }
    }
}

impl std::error::Error for PrepareError {}

#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
struct DomainBases {
    slot: u64,
    storage: u64,
    allocation: u64,
    loan: u64,
    loan_origin: u64,
    storage_origin: u64,
    domain_port: u64,
    selection: u64,
}

#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
struct DomainUsed {
    slot: u64,
    storage: u64,
    allocation: u64,
    loan: u64,
    loan_origin: u64,
    storage_origin: u64,
    domain_port: u64,
    selection: u64,
}

impl DomainUsed {
    fn bump(counter: &mut u64) -> u64 {
        let current = *counter;
        *counter = counter.saturating_add(1);
        current
    }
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
    next: DomainBases,
    stride: u32,
    bodies: u32,
}

impl RoleAllocator {
    /// Reserve new layout roles beyond every prepared slot and its storage.
    fn reserve_shape_fields(&mut self, shape: &ContextShape) {
        for (slot, footprint) in shape.slot_footprints() {
            self.next.slot = self.next.slot.max(slot.raw_u64() + 1);
            for storage in footprint {
                self.next.storage = self.next.storage.max(storage.raw_u64() + 1);
            }
        }
        for allocation in shape.storage_allocations().values() {
            self.next.allocation = self.next.allocation.max(allocation.raw_u64() + 1);
        }
    }

    /// Create an allocator with a one-identifier minimum reservation.
    pub const fn new() -> Self {
        Self {
            next: DomainBases {
                slot: 0,
                storage: 0,
                allocation: 0,
                loan: 0,
                loan_origin: 0,
                storage_origin: 0,
                domain_port: 0,
                selection: 0,
            },
            stride: 1,
            bodies: 0,
        }
    }

    /// Create an allocator with an explicit minimum per-body reservation.
    pub const fn with_stride(stride: u32) -> Self {
        Self {
            next: DomainBases {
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
            bodies: 0,
        }
    }

    /// Number of bodies that have completed preparation.
    pub const fn body_count(&self) -> u32 {
        self.bodies
    }

    /// Begin allocating roles for the next body.
    pub fn begin_body(&mut self) -> BodyRoleAllocator<'_> {
        let base = self.next;
        BodyRoleAllocator {
            allocator: self,
            base,
            used: DomainUsed::default(),
        }
    }

    /// The raw base offsets that the next body will receive.
    pub const fn next_bases(&self) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
        (
            self.next.slot,
            self.next.storage,
            self.next.allocation,
            self.next.loan,
            self.next.loan_origin,
            self.next.storage_origin,
            self.next.domain_port,
            self.next.selection,
        )
    }

    fn commit(&mut self, base: DomainBases, used: DomainUsed) {
        let stride = u64::from(self.stride);
        let max = u64::from(u32::MAX) + 1;
        let advance = |current: &mut u64, base: u64, used: u64| {
            let step = used.max(stride);
            *current = base.saturating_add(step).min(max);
        };
        advance(&mut self.next.slot, base.slot, used.slot);
        advance(&mut self.next.storage, base.storage, used.storage);
        advance(&mut self.next.allocation, base.allocation, used.allocation);
        advance(&mut self.next.loan, base.loan, used.loan);
        advance(
            &mut self.next.loan_origin,
            base.loan_origin,
            used.loan_origin,
        );
        advance(
            &mut self.next.storage_origin,
            base.storage_origin,
            used.storage_origin,
        );
        advance(
            &mut self.next.domain_port,
            base.domain_port,
            used.domain_port,
        );
        advance(&mut self.next.selection, base.selection, used.selection);
        self.bodies = self.bodies.saturating_add(1);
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
    base: DomainBases,
    used: DomainUsed,
}

impl BodyRoleAllocator<'_> {
    /// Allocate the next slot ID for this body.
    pub fn alloc_slot(&mut self) -> Result<SlotId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.slot);
        checked_id(self.base.slot, index, SlotId::KIND)
    }

    /// Allocate the next storage role ID for this body.
    pub fn alloc_storage_role(&mut self) -> Result<StorageRoleId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.storage);
        checked_id(self.base.storage, index, StorageRoleId::KIND)
    }

    /// Allocate the next allocation role ID for this body.
    pub fn alloc_allocation_role(&mut self) -> Result<AllocationRoleId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.allocation);
        checked_id(self.base.allocation, index, AllocationRoleId::KIND)
    }

    /// Allocate the next loan role ID for this body.
    pub fn alloc_loan_role(&mut self) -> Result<LoanRoleId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.loan);
        checked_id(self.base.loan, index, LoanRoleId::KIND)
    }

    /// Allocate the next loan origin ID for this body.
    pub fn alloc_loan_origin(&mut self) -> Result<LoanOriginId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.loan_origin);
        checked_id(self.base.loan_origin, index, LoanOriginId::KIND)
    }

    /// Allocate the next storage origin ID for this body.
    pub fn alloc_storage_origin(&mut self) -> Result<StorageOriginId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.storage_origin);
        checked_id(self.base.storage_origin, index, StorageOriginId::KIND)
    }

    /// Allocate the next domain port ID for this body.
    pub fn alloc_domain_port(&mut self) -> Result<DomainPortId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.domain_port);
        checked_id(self.base.domain_port, index, DomainPortId::KIND)
    }

    /// Allocate the next fixed selection role for this body.
    pub fn alloc_selection(&mut self) -> Result<SelectionId, PrepareError> {
        let index = DomainUsed::bump(&mut self.used.selection);
        checked_id(self.base.selection, index, SelectionId::KIND)
    }

    /// Commit this body's reservation and return to the shared allocator.
    pub fn finish(self) {
        self.allocator.commit(self.base, self.used);
    }
}

fn checked_id<I: Idx>(base: u64, index: u64, kind: &'static str) -> Result<I, PrepareError> {
    let raw = base
        .checked_add(index)
        .ok_or_else(|| PrepareError::overflow(kind))?;
    if raw > u64::from(u32::MAX) {
        return Err(PrepareError::overflow(kind));
    }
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
    /// The storage footprint of the return slot.
    pub return_storage: Vec<StorageRoleId>,
    /// Slots with prepared write authority.
    pub writable_slots: BTreeSet<SlotId>,
    /// Generic parameters in declaration order.
    pub generic_params: Vec<GenericParamId>,
    /// The declaration signature.
    pub signature: SignatureId,
    /// Body-local type per slot, used for instantiation.
    pub local_types: BTreeMap<SlotId, TypeId>,
    /// Body-local slots in local order.
    pub local_slots: BTreeMap<LocalId, SlotId>,
    /// Reserved loan origin per prepared `Borrow` point.
    pub borrow_origins: BTreeMap<ProgramPoint, LoanOriginId>,
}

impl PreparedBodyShape {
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
        self.instantiate_with_fields(type_args, types, definitions, self.shape.env_capacity(), &mut fields)
    }

    pub(super) fn instantiate_with_fields(
        &self,
        type_args: &[TypeId],
        types: &mut TypeInterner,
        definitions: &Definitions,
        mut env_capacity: usize,
        fields: &mut RoleAllocator,
    ) -> Result<ContextShape, PrepareError> {
        if type_args.len() != self.generic_params.len() {
            return Err(PrepareError::GenericArityMismatch {
                expected: self.generic_params.len(),
                found: type_args.len(),
            });
        }
        let pairs: Vec<(GenericParamId, TypeId)> = self
            .generic_params
            .iter()
            .copied()
            .zip(type_args.iter().copied())
            .collect();
        let substitution = TypeSubstitution::from_pairs(pairs);

        let mut builder = ContextShape::builder();
        builder.drop_access.clone_from(&self.shape.drop_access);
        builder.construction_locals.clone_from(&self.shape.construction_locals);
        builder.guarded_moves.clone_from(&self.shape.guarded_moves);
        builder.safe_arithmetic.clone_from(&self.shape.safe_arithmetic);
        builder.scalar_locals.clone_from(&self.shape.scalar_locals);
        for (place, slot) in self.shape.places() {
            builder = builder.place(*place, *slot);
        }
        for (local, slot) in self.shape.direct_locals() {
            builder = builder.direct_local(*local, *slot);
        }
        for observation in self.shape.variant_observations() {
            builder = builder.variant_observation(
                observation.local,
                observation.slot,
                observation.labels.iter().copied(),
            );
        }
        for (place, ty) in self.shape.place_value_types() {
            let substituted = types.substitute(*ty, &substitution);
            let copyable =
                crate::types::properties::is_copyable_shape(definitions, types, substituted);
            builder = builder
                .place_value_type(*place, substituted)
                .place_copyable(*place, copyable);
        }
        for (place, element) in self.shape.element_places() {
            let element_type = types.substitute(element.element_type, &substitution);
            builder = match element.index {
                Some(index) => {
                    builder.element_place_index(*place, element.base, element_type, index)
                }
                None => builder.element_place(*place, element.base, element_type),
            };
        }
        for (slot, path) in self.shape.field_paths() {
            let field_type = self
                .shape
                .field_value_type(*slot)
                .map(|ty| types.substitute(ty, &substitution));
            builder = builder.field(path.base, path.steps.clone(), *slot, field_type);
        }
        for ((base, index), slot) in self.shape.element_slots() {
            builder = builder.element_slot(*base, *index, *slot);
        }
        for (slot, fields) in self.shape.env_fields() {
            builder = builder.env_field_slots(*slot, fields.iter().copied().take(env_capacity));
        }
        for (slot, storage) in self.shape.env_field_storage_map() {
            builder = builder.env_field_storage(*slot, storage.iter().copied().take(env_capacity));
        }
        for (slot, allocations) in self.shape.env_field_allocations_map() {
            builder = builder
                .env_field_allocations(*slot, allocations.iter().copied().take(env_capacity));
        }
        for (place, (env, index)) in self.shape.capture_fields() {
            if (*index as usize) < env_capacity {
                if let Some(field) = self.shape.capture_field_slot(*place) {
                    builder = builder.capture_field(*place, *env, *index, field);
                }
            }
        }
        if let Some(env) = self.shape.env_parameter() {
            builder = builder.env_parameter(env);
        }
        if let Some(roles) = self.shape.generator_internal_roles() {
            builder = builder.generator_internal(*roles);
        }
        if let Some(frame) = self.shape.generator_frame_schema() {
            builder = builder.generator_frame(frame.clone());
        }
        for (point, roles) in self.shape.resume_loans() {
            builder = builder.resume(*point, roles.clone());
        }
        for (point, roles) in self.shape.split_at_roles_map() {
            builder = builder.split_at_roles(*point, *roles);
        }
        for slot in self.shape.split_at_result_slots() {
            builder = builder.split_at_result(*slot);
        }
        for (point, roles) in self.shape.matrix_roles_map() {
            builder = builder.matrix_roles(*point, roles.clone());
        }
        for (slot, role) in self.shape.group_roles() {
            builder = builder.group_role(*slot, *role);
        }
        for (slot, variant) in self.shape.take_none_variants() {
            builder = builder.take_none_variant(*slot, *variant);
        }
        for (slot, residual) in self.shape.take_residual_slots() {
            builder = builder.take_residual_slot(*slot, *residual);
        }
        for (point, kind) in self.shape.intrinsic_kinds() {
            builder = builder.intrinsic_kind(*point, *kind);
        }
        builder = builder.array_edit_lengths(self.shape.array_edit_lengths().clone());
        builder.boolean_slots.clone_from(&self.shape.boolean_slots);
        builder
            .boolean_literals
            .clone_from(&self.shape.boolean_literals);
        for (local, value) in self.shape.branch_constants() {
            builder = builder.branch_constant(*local, *value);
        }
        for (local, value) in self.shape.constant_locals() {
            builder = builder.constant_local(*local, *value);
        }
        if let Some(result_exit) = self.shape.result_exit() {
            builder = builder.result_exit(result_exit);
        }
        builder = builder.cleanup_sets(self.shape.cleanup_sets().clone());
        for (storage, origin) in self.shape.storage_origins() {
            builder = builder.storage_origin(*storage, *origin);
        }
        for (origin, site) in self.shape.storage_origin_sites() {
            builder = builder.storage_origin_site(*origin, site.clone());
        }
        for (loan, origin) in self.shape.loan_origins() {
            builder = builder.loan_origin(*loan, *origin);
        }
        for (origin, site) in self.shape.loan_origin_sites() {
            builder = builder.loan_origin_site(*origin, *site);
        }
        for selection in self.shape.selections().values() {
            builder = builder.selection(selection.clone());
        }
        builder = builder.capture_count(self.shape.capture_count());
        builder =
            builder.parameter_clears_children(self.shape.parameter_clears_children().to_vec());
        builder = builder.env_capacity(env_capacity);
        for (slot, footprint) in self.shape.slot_footprints() {
            builder = builder.slot_footprint(*slot, footprint.iter().copied());
        }
        for (storage, allocation) in self.shape.storage_allocations() {
            builder = builder.storage_allocation(*storage, *allocation);
        }
        for (point, roles) in self.shape.borrows() {
            let mode = self.shape.borrow_mode(*point).unwrap_or(RefMode::Shared);
            builder = builder.borrow(*point, roles.clone(), mode);
        }
        for slot in self.shape.temporary_slots() {
            builder = builder.temporary(*slot);
        }

        let mut slots: BTreeSet<SlotId> = self.shape.slot_footprints().keys().copied().collect();
        slots.extend(self.shape.direct_locals().values().copied());
        slots.extend(self.shape.places().values().copied());

        for slot in slots {
            let ty = self.local_types.get(&slot).copied();
            let substituted = ty.map(|ty| types.substitute(ty, &substitution));
            let copyable = substituted
                .map(|ty| crate::types::properties::is_copyable_shape(definitions, types, ty))
                .or_else(|| self.shape.slot_copyable(slot))
                .unwrap_or(false);
            let mode = substituted.and_then(|ty| reference_mode(types, ty));
            let convention = if mode.is_some() {
                OwnershipConvention::Reference
            } else {
                self.shape
                    .slot_convention(slot)
                    .unwrap_or(OwnershipConvention::OrdinaryValue)
            };
            builder = builder
                .copyable(slot, copyable)
                .convention(slot, convention);
            if self.writable_slots.contains(&slot) {
                builder = builder.writable(slot);
            }
            if let Some(substituted) = substituted {
                if matches!(
                    types.get(substituted),
                    Some(TypeKind::Internal(InternalType::CallableEnvironment))
                ) {
                    builder = builder.callable_environment_slot(slot);
                }
                match nominal_builtin(types, definitions, substituted) {
                    Some(BuiltinType::Array) => builder = builder.owned_array_slot(slot),
                    Some(BuiltinType::Claim) => builder = builder.claim_slot(slot),
                    Some(BuiltinType::Matrix) => builder = builder.matrix_slot(slot),
                    Some(BuiltinType::RowView) => builder = builder.row_view_slot(slot),
                    _ => {}
                }
            }
        }

        for (index, slot) in self.parameter_slots.iter().copied().enumerate() {
            let ty = self.local_types.get(&slot).copied();
            let substituted = ty.map(|ty| types.substitute(ty, &substitution));
            let mode = substituted
                .and_then(|ty| reference_mode(types, ty))
                .or_else(|| self.parameter_modes.get(index).copied().flatten());
            let convention = if mode.is_some() {
                OwnershipConvention::Reference
            } else {
                self.shape
                    .slot_convention(slot)
                    .unwrap_or(OwnershipConvention::OrdinaryValue)
            };
            builder = builder.parameter(slot, convention, mode);
            if matches!(mode, Some(RefMode::Exclusive)) {
                let port = BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
                let kind = self
                    .shape
                    .exit_obligations()
                    .iter()
                    .find(|obligation| obligation.port == port)
                    .map(|obligation| obligation.kind)
                    .unwrap_or(ExitObligationKind::Ordinary);
                builder = builder.exit_obligation(ExitObligation::new(port, slot).with_kind(kind));
            }
        }
        builder = builder.exit_obligations(self.shape.exit_obligations().iter().copied());

        // Generic slots have no concrete inline fields before substitution.
        // Keep the root IDs and allocate the missing layout once per instance.
        if !type_args.is_empty() {
            let mut roles = fields.begin_body();
            let mut layout_types = BTreeMap::new();
            let mut index = FieldLayoutIndex::default();
            let mut next_group = self.shape.group_roles().values()
                .map(|role| role.raw() + 1).max().unwrap_or(0);
            for (&slot, &ty) in &self.local_types {
                let concrete = types.substitute(ty, &substitution);
                if concrete == ty {
                    continue;
                }
                if env_bearing_value_type(types, definitions, concrete)
                    && !self.shape.env_fields().contains_key(&slot) {
                    let layout = EnvironmentLayout::for_value(types, definitions, concrete, None, 0)?;
                    env_capacity = env_capacity.max(layout.fields.len());
                    layout.allocate(slot, &mut roles, &mut builder, &mut layout_types)?;
                }
                if !self.shape.field_children(slot).is_empty() {
                    continue;
                }
                let path = self.shape.field_path(slot);
                let base = path.map_or(slot, |p| p.base);
                let prefix = path.map_or(&[][..], |p| p.steps.as_slice());
                builder = allocate_field_schema(
                    types, definitions, &mut roles, builder, &mut layout_types,
                    &mut index,
                    base, slot, concrete, prefix, prefix.len(), &mut Vec::new(),
                    &mut 0, &mut env_capacity, &mut next_group,
                )?;
            }
            roles.finish();
            builder = builder.env_capacity(env_capacity);
        }
        let mut shape = builder.build();
        shape
            .array_payload_borrows
            .clone_from(&self.shape.array_payload_borrows);
        shape.selected_row_loans.clone_from(&self.shape.selected_row_loans);
        Ok(shape)
    }
}

fn closure_generic_params(body: &TypedBody, types: &TypeInterner) -> Vec<GenericParamId> {
    let mut params = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for (_, declaration) in body.iter_locals() {
        collect_type_generic_params(types, declaration.ty, &mut params, &mut seen);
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

/// Resolve the array slot and constant index of the terminal indexed element.
fn element_place_details(
    place: &crate::mir::Place,
    root_slot: SlotId,
    field_slot_index: &BTreeMap<(SlotId, Vec<FieldStep>), SlotId>,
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
        .and_then(|steps| field_slot_index.get(&(root_slot, steps)).copied())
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
                OperationKind::ResolvePlace { handle, .. } => {
                    record(*handle, LocalWriteSource::Other);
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
                OperationKind::StorageLive(_)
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
    body: &TypedBody,
    constants: Option<&ConstantPool>,
) -> BTreeMap<LocalId, Scalar> {
    let sources = local_write_sources(body, constants);
    let mut values = BTreeMap::new();
    loop {
        let previous = values.len();
        for (local, writes) in &sources {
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

/// Resolve provably known lengths for array-shaped local slots.
///
/// Inline arrays are fixed by their type. Owned arrays inherit a length from a
/// literal construction, a store/copy/move from another known local, or an
/// empty `array()` intrinsic. Push, remove, and clear mutate the length at
/// runtime, so their borrowed roots are conservatively demoted to unknown.
fn analyze_array_lengths(
    body: &TypedBody,
    types: &TypeInterner,
    definitions: &Definitions,
    local_slots: &BTreeMap<LocalId, SlotId>,
) -> BTreeMap<SlotId, u64> {
    let mut lengths_by_local: BTreeMap<LocalId, u64> = BTreeMap::new();
    let mut sources: BTreeMap<LocalId, Vec<LengthSource>> = BTreeMap::new();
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
                OperationKind::CheckPlace(_) | OperationKind::ResolvePlace { .. } => {}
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

    let mut poisoned: BTreeSet<LocalId> = BTreeSet::new();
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
                    LengthSource::Local(source) => lengths_by_local.get(source).copied(),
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
    let reference_roots = reference_root_aliases(body);
    let mut mutated: BTreeSet<LocalId> = BTreeSet::new();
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
        if !matches!(kind, Some(IntrinsicKind::Remove | IntrinsicKind::Clear)) {
            continue;
        }
        for argument in arguments {
            let Some(local) = argument.operand.as_local() else {
                continue;
            };
            if let Some(roots) = reference_roots.get(&local) {
                mutated.extend(roots.iter().copied().filter(|root| {
                    let element = body
                        .local_type(*root)
                        .and_then(|ty| array_shape(types, definitions, *ty))
                        .and_then(|(element, _)| types.get(element));
                    kind != Some(IntrinsicKind::Remove)
                        || !matches!(
                            element,
                            Some(
                                TypeKind::Integer(_)
                                    | TypeKind::Float(_)
                                    | TypeKind::Bool
                                    | TypeKind::Void
                            )
                        )
                }));
            }
        }
    }
    // Propagate mutation backwards through value transfers: an array literal
    // temporary stored into a mutated binding is no longer a stable fixed
    // layout either.
    let mut value_sources: BTreeMap<LocalId, Vec<LocalId>> = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            let (source, destination) = match &operation.kind {
                OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                } => (
                    direct_local_of_place(body, *source),
                    direct_local_of_place(body, *destination),
                ),
                OperationKind::Store {
                    destination,
                    incoming: crate::mir::Operand::Local(source),
                } => (Some(*source), Some(*destination)),
                _ => continue,
            };
            if let (Some(source), Some(destination)) = (source, destination) {
                if source != destination {
                    value_sources.entry(destination).or_default().push(source);
                }
            }
        }
    }
    loop {
        let mut changed = false;
        let current: Vec<LocalId> = mutated.iter().copied().collect();
        for local in current {
            if let Some(sources) = value_sources.get(&local) {
                for source in sources {
                    if mutated.insert(*source) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for local in mutated {
        lengths_by_local.remove(&local);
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

fn construct_field_steps(
    definitions: &Definitions,
    kind: &AggregateKind,
) -> Option<Vec<FieldStep>> {
    match kind {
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
/// This complements the direct-local length analysis: an array literal stored
/// into a record field or tuple component keeps its length through structural
/// construction and store/copy/move chains.
fn analyze_array_path_lengths(
    body: &TypedBody,
    definitions: &Definitions,
    local_slots: &BTreeMap<LocalId, SlotId>,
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
                OperationKind::CheckPlace(_)
                | OperationKind::ResolvePlace { .. }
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

    let mut maps: BTreeMap<LocalId, BTreeMap<Vec<FieldStep>, u64>> = BTreeMap::new();
    let mut poisoned: BTreeSet<LocalId> = BTreeSet::new();
    loop {
        let mut changed = false;
        for (local, local_writes) in &writes {
            if poisoned.contains(local) {
                continue;
            }
            if local_writes
                .iter()
                .any(|write| matches!(write, PathWrite::Other))
            {
                poisoned.insert(*local);
                if maps.remove(local).is_some() {
                    changed = true;
                }
                continue;
            }
            let mut candidate: BTreeMap<Vec<FieldStep>, u64> = BTreeMap::new();
            let mut conflict = false;
            let mut unknown = false;
            for write in local_writes {
                let contribution = match write {
                    PathWrite::Transfer(source) => {
                        // A transfer from a local whose paths are unknown (for
                        // example a parameter, an uninitialized binding, or a
                        // poisoned join) makes this local's paths unknown too.
                        // Treating the missing map as an empty contribution
                        // would let a literal on another path win.
                        if poisoned.contains(source) || !writes.contains_key(source) {
                            unknown = true;
                            BTreeMap::new()
                        } else {
                            maps.get(source).cloned().unwrap_or_default()
                        }
                    }
                    PathWrite::Construct(kind, fields) => {
                        let mut result = BTreeMap::new();
                        match kind {
                            AggregateKind::Array { .. } => {
                                result.insert(Vec::new(), fields.len() as u64);
                            }
                            AggregateKind::InlineArray { length, .. } => {
                                result.insert(Vec::new(), *length);
                            }
                            _ => {
                                let Some(steps) = construct_field_steps(definitions, kind) else {
                                    unknown = true;
                                    continue;
                                };
                                if steps.len() != fields.len() {
                                    unknown = true;
                                    continue;
                                }
                                for (step, operand) in steps.into_iter().zip(fields) {
                                    let crate::mir::Operand::Local(source) = operand else {
                                        continue;
                                    };
                                    // A source without a known path map (a
                                    // parameter, an uninitialized binding, or
                                    // a poisoned join) must poison the whole
                                    // construction rather than contributing an
                                    // empty map that lets another arm's
                                    // literal win.
                                    let Some(source_paths) = maps.get(source) else {
                                        unknown = true;
                                        continue;
                                    };
                                    for (path, length) in source_paths {
                                        let mut path = path.clone();
                                        path.insert(0, step);
                                        result.insert(path, *length);
                                    }
                                }
                            }
                        }
                        result
                    }
                    PathWrite::Other => BTreeMap::new(),
                };
                for (path, length) in contribution {
                    match candidate.get(&path).copied() {
                        Some(existing) if existing != length => conflict = true,
                        Some(_) => {}
                        None => {
                            candidate.insert(path, length);
                        }
                    }
                }
            }
            if conflict || unknown {
                poisoned.insert(*local);
                if maps.remove(local).is_some() {
                    changed = true;
                }
                continue;
            }
            if maps.get(local) != Some(&candidate) {
                if candidate.is_empty() {
                    if maps.remove(local).is_some() {
                        changed = true;
                    }
                } else {
                    maps.insert(*local, candidate);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mutated = mutated_array_roots(body, definitions);
    maps.retain(|local, _| !mutated.contains(local));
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

/// Compute the possible storage roots reached by each reference-like local.
///
/// The alias relation is monotone: a rebinding may contribute another root, but
/// an earlier root is never removed. Treating the relation as a single
/// must-root map makes sequential rebindings oscillate forever because each
/// write flips the recorded root.
fn reference_root_aliases(body: &TypedBody) -> BTreeMap<LocalId, BTreeSet<LocalId>> {
    let mut roots: BTreeMap<LocalId, BTreeSet<LocalId>> = BTreeMap::new();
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
                    roots.entry(local).or_default().insert(path.base);
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (_, block) in body.iter_blocks() {
            for operation in &block.operations {
                let (source, destination) = match &operation.kind {
                    OperationKind::Copy {
                        source,
                        destination,
                    }
                    | OperationKind::Move {
                        source,
                        destination,
                    } => (
                        direct_local_of_place(body, *source),
                        direct_local_of_place(body, *destination),
                    ),
                    OperationKind::Store {
                        destination,
                        incoming: crate::mir::Operand::Local(source),
                    } => (Some(*source), Some(*destination)),
                    _ => continue,
                };
                let (Some(source), Some(destination)) = (source, destination) else {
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

/// Array roots mutated by push/remove/clear, including literals transferred
/// into a mutated binding.
fn mutated_array_roots(body: &TypedBody, definitions: &Definitions) -> BTreeSet<LocalId> {
    let reference_roots = reference_root_aliases(body);
    let mut mutated: BTreeSet<LocalId> = BTreeSet::new();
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
        if !matches!(
            kind,
            Some(IntrinsicKind::Push | IntrinsicKind::Remove | IntrinsicKind::Clear)
        ) {
            continue;
        }
        for argument in arguments {
            let Some(local) = argument.operand.as_local() else {
                continue;
            };
            if let Some(roots) = reference_roots.get(&local) {
                mutated.extend(roots.iter().copied());
            }
        }
    }
    let mut value_sources: BTreeMap<LocalId, Vec<LocalId>> = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            let (source, destination) = match &operation.kind {
                OperationKind::Copy {
                    source,
                    destination,
                }
                | OperationKind::Move {
                    source,
                    destination,
                } => (
                    direct_local_of_place(body, *source),
                    direct_local_of_place(body, *destination),
                ),
                OperationKind::Store {
                    destination,
                    incoming: crate::mir::Operand::Local(source),
                } => (Some(*source), Some(*destination)),
                _ => continue,
            };
            if let (Some(source), Some(destination)) = (source, destination) {
                if source != destination {
                    value_sources.entry(destination).or_default().push(source);
                }
            }
        }
    }
    loop {
        let mut changed = false;
        let current: Vec<LocalId> = mutated.iter().copied().collect();
        for local in current {
            if let Some(sources) = value_sources.get(&local) {
                for source in sources {
                    if mutated.insert(*source) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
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
fn env_bearing_value_type(types: &TypeInterner, definitions: &Definitions, ty: TypeId) -> bool {
    let ty = environment_payload_type(types, definitions, ty);
    let callable = |candidate: TypeId| {
        nominal_builtin(types, definitions, candidate) == Some(BuiltinType::Task)
            || matches!(
                types.get(candidate),
                Some(TypeKind::Function(_)) | Some(TypeKind::Closure { .. })
            )
    };
    callable(ty) || sequence_element_type(types, definitions, ty).is_some_and(callable)
}

/// Boxes use the handle slot to represent the separately allocated payload.
fn environment_payload_type(types: &TypeInterner, definitions: &Definitions, mut ty: TypeId) -> TypeId {
    while nominal_builtin(types, definitions, ty) == Some(BuiltinType::Box) {
        let Some(TypeKind::Nominal { arguments, .. }) = types.get(ty) else { break };
        let Some(payload) = arguments.first() else { break };
        ty = *payload;
    }
    ty
}

/// A rigid argument is opaque to the callee. The shape keeps the box handle
/// and all fields of its ultimate payload. Adjacent box handles share that
/// slot, even when a recursive call adds another layer of indirection.
pub(super) fn direct_argument_shape(
    types: &mut TypeInterner,
    definitions: &Definitions,
    ty: TypeId,
) -> TypeId {
    let payload = environment_payload_type(types, definitions, ty);
    if payload == ty {
        return ty;
    }
    let TypeKind::Nominal { definition, .. } = *types.resolve(ty) else { unreachable!() };
    types.nominal(definition, vec![payload])
}

/// Capture storage for a concrete closure or the union of possible function values.
/// Child layouts follow closure-valued captures through the same preparation path.
#[derive(Default)]
struct EnvironmentLayout {
    fields: Vec<EnvironmentLayout>,
    ty: Option<TypeId>,
}

impl EnvironmentLayout {
    fn for_value(
        types: &TypeInterner,
        defs: &Definitions,
        ty: TypeId,
        environment: Option<BodyId>,
        fallback: usize,
    ) -> Result<Self, PrepareError> {
        let ty = environment_payload_type(types, defs, ty);
        let element = sequence_element_type(types, defs, ty).unwrap_or(ty);
        let body = environment.or_else(|| match types.get(element) {
            Some(TypeKind::Closure { body, .. }) => Some(*body),
            _ => None,
        });
        let all = defs.closure_bodies();
        if all.is_empty() {
            let mut fields = Vec::new();
            fields.resize_with(fallback, Self::default);
            return Ok(Self { fields, ty: None });
        }
        let candidates = body.map(|body| vec![body]);
        let mut remaining = DEFAULT_MAX_INLINE_ARRAY_ELEMENTS;
        Self::for_bodies(
            types,
            defs,
            &all,
            candidates.as_deref().unwrap_or(&all),
            all.len().min(MAX_FIELD_DEPTH),
            &mut remaining,
        )
    }

    fn for_bodies(
        types: &TypeInterner,
        defs: &Definitions,
        all: &[BodyId],
        bodies: &[BodyId],
        depth: usize,
        remaining: &mut usize,
    ) -> Result<Self, PrepareError> {
        if depth == 0 {
            return Ok(Self::default());
        }
        let count = bodies
            .iter()
            .filter_map(|body| defs.closure_capture_count(*body))
            .max()
            .unwrap_or(0);
        *remaining = remaining
            .checked_sub(count)
            .ok_or(PrepareError::EnvironmentTooLarge)?;
        let mut fields = Vec::with_capacity(count);
        for index in 0..count {
            let mut children = BTreeSet::new();
            let mut capture_types = BTreeSet::new();
            for body in bodies {
                let Some(ty) = defs.closure_capture_type(*body, index as u32) else {
                    continue;
                };
                capture_types.insert(ty);
                match types.get(ty) {
                    Some(TypeKind::Closure { body, .. }) => {
                        children.insert(*body);
                    }
                    Some(TypeKind::Function(_)) => {
                        children.extend(all);
                    }
                    _ => {}
                }
            }
            let mut child = Self::for_bodies(
                types,
                defs,
                all,
                &children.into_iter().collect::<Vec<_>>(),
                depth - 1,
                remaining,
            )?;
            if capture_types.len() == 1 {
                child.ty = capture_types.first().copied();
            }
            fields.push(child);
        }
        Ok(Self { fields, ty: None })
    }

    fn allocate(
        &self,
        base: SlotId,
        roles: &mut BodyRoleAllocator<'_>,
        builder: &mut ContextShapeBuilder,
        slot_types: &mut BTreeMap<SlotId, TypeId>,
    ) -> Result<EnvironmentFields, PrepareError> {
        let mut fields = EnvironmentFields::default();
        for child in &self.fields {
            let slot = roles.alloc_slot()?;
            let storage = roles.alloc_storage_role()?;
            let allocation = roles.alloc_allocation_role()?;
            fields.slots.push(slot);
            fields.storage.push(storage);
            fields.allocations.push(allocation);
            *builder = std::mem::take(builder)
                .slot_footprint(slot, [storage])
                .storage_allocation(storage, allocation)
                .copyable(slot, false)
                .convention(slot, OwnershipConvention::OrdinaryValue);
            if let Some(ty) = child.ty {
                slot_types.insert(slot, ty);
            }
            if !child.fields.is_empty() {
                child.allocate(slot, roles, builder, slot_types)?;
            }
        }
        *builder = std::mem::take(builder)
            .env_field_slots(base, fields.slots.iter().copied())
            .env_field_storage(base, fields.storage.iter().copied())
            .env_field_allocations(base, fields.allocations.iter().copied());
        Ok(fields)
    }
}

#[derive(Default)]
struct EnvironmentFields {
    slots: Vec<SlotId>,
    storage: Vec<StorageRoleId>,
    allocations: Vec<AllocationRoleId>,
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
                            Some(BuiltinType::Box | BuiltinType::Task | BuiltinType::Claim)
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
                    let mut observe = |id: LocalId| {
                        if let Some(base) = borrowed.get(&id) {
                            escaped.insert(*base);
                        }
                        if candidates.contains(&id) {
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
struct FieldLayoutIndex {
    paths: BTreeMap<(SlotId, Vec<FieldStep>), SlotId>,
    storage: BTreeMap<SlotId, StorageRoleId>,
    allocations: BTreeMap<SlotId, AllocationRoleId>,
    array_lengths: BTreeMap<SlotId, u64>,
    array_path_lengths: BTreeMap<(SlotId, Vec<FieldStep>), u64>,
    indexed_references: BTreeMap<(SlotId, Vec<FieldStep>), BTreeSet<u64>>,
}

/// Allocate the finite inline child layout of one aggregate type.
///
/// Every declared record field, tuple component, enum variant payload, and
/// known-length array element gets a deterministic child slot with its own
/// storage and allocation role. The recursion stops at indirection (references,
/// boxes, slices), dynamic-length owned arrays, and a generic `Parameter` whose
/// layout is unknown until a caller instantiates it.
#[allow(clippy::too_many_arguments)]
fn allocate_field_schema(
    types: &TypeInterner,
    definitions: &Definitions,
    roles: &mut BodyRoleAllocator<'_>,
    mut builder: ContextShapeBuilder,
    local_types: &mut BTreeMap<SlotId, TypeId>,
    index: &mut FieldLayoutIndex,
    base: SlotId,
    parent: SlotId,
    parent_type: TypeId,
    prefix: &[FieldStep],
    depth: usize,
    seen_types: &mut Vec<TypeId>,
    array_elements: &mut u64,
    env_capacity: &mut usize,
    next_group_role: &mut u32,
) -> Result<ContextShapeBuilder, PrepareError> {
    if depth >= MAX_FIELD_DEPTH {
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
        if seen_types.contains(&layout_type) {
            break;
        }
        let Some(payload) = arguments.first().copied() else {
            break;
        };
        if seen_types.contains(&payload) {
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
            *array_elements = array_elements.saturating_add(*length);
            if *array_elements > DEFAULT_MAX_INLINE_ARRAY_ELEMENTS as u64 {
                return Err(PrepareError::InlineArrayTooLarge {
                    length: *array_elements,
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
                let length = index.array_lengths
                    .get(&parent)
                    .copied()
                    .or_else(|| index.array_path_lengths.get(&(base, prefix.to_vec())).copied());
                if let Some(length) = length {
                    steps.extend((0..length).map(|index| (FieldStep::Element(index), element)));
                } else if matches!(
                    types.get(element),
                    Some(TypeKind::Reference { .. } | TypeKind::GeneratorFrame { .. })
                ) {
                    if let Some(indices) = index.indexed_references.get(&(base, prefix.to_vec())) {
                        steps.extend(
                            indices
                                .iter()
                                .map(|index| (FieldStep::Element(*index), element)),
                        );
                    }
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

    seen_types.push(layout_type);
    for (step, field_type) in steps {
        let mut path = prefix.to_vec();
        path.push(step);
        let slot = roles.alloc_slot()?;
        let storage = roles.alloc_storage_role()?;
        let allocation = roles.alloc_allocation_role()?;
        let copyable = crate::types::properties::is_copyable_shape(definitions, types, field_type);
        let convention = match types.get(field_type) {
            Some(TypeKind::Reference { .. }) => OwnershipConvention::Reference,
            _ => OwnershipConvention::OrdinaryValue,
        };
        local_types.insert(slot, field_type);
        index.storage.insert(slot, storage);
        index.allocations.insert(slot, allocation);
        index.paths.insert((base, path.clone()), slot);
        builder = builder
            .field(base, path.clone(), slot, Some(field_type))
            .slot_footprint(slot, [storage])
            .storage_allocation(storage, allocation)
            .copyable(slot, copyable)
            .convention(slot, convention);
        builder = match nominal_builtin(types, definitions, field_type) {
            Some(BuiltinType::Array) => builder.owned_array_slot(slot),
            Some(BuiltinType::Claim) => builder.claim_slot(slot),
            Some(BuiltinType::Box) => builder.box_slot(slot),
            _ => builder,
        };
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
            let role = alloc_group_role(next_group_role)?;
            builder = builder.group_role(slot, role);
        }
        if let FieldStep::Element(index) = step {
            builder = builder.element_slot(parent, index, slot);
        }
        if env_bearing_value_type(types, definitions, field_type) {
            let layout = EnvironmentLayout::for_value(
                types,
                definitions,
                field_type,
                None,
                DEFAULT_ENV_CAPACITY,
            )?;
            *env_capacity = (*env_capacity).max(layout.fields.len());
            layout.allocate(slot, roles, &mut builder, local_types)?;
        }
        builder = allocate_field_schema(
            types,
            definitions,
            roles,
            builder,
            local_types,
            index,
            base,
            slot,
            field_type,
            &path,
            depth + 1,
            seen_types,
            array_elements,
            env_capacity,
            next_group_role,
        )?;
    }
    seen_types.pop();
    Ok(builder)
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

fn capture_place_index(place: &crate::mir::Place, env_local: Option<LocalId>) -> Option<u32> {
    let env = env_local?;
    if place.base != env || place.projections.len() != 2 {
        return None;
    }
    match (&place.projections[0], &place.projections[1]) {
        (Projection::Dereference, Projection::TupleField(index)) => Some(*index),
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

fn closure_capture_count(body: &TypedBody, env_local: Option<LocalId>) -> usize {
    let mut count = closure_construct_capacity(body)
        .values()
        .copied()
        .max()
        .unwrap_or(0);
    count = count.max(capture_place_capacity(body, env_local));
    count
}

fn closure_construct_capacity(body: &TypedBody) -> BTreeMap<LocalId, usize> {
    let mut capacity = BTreeMap::new();
    for (_, block) in body.iter_blocks() {
        for operation in &block.operations {
            if let OperationKind::Construct {
                kind: AggregateKind::ClosureEnvironment { .. },
                fields,
                destination,
                ..
            } = &operation.kind
            {
                let Some(place) = body.place(*destination) else {
                    continue;
                };
                // The destination of a closure construction is always a
                // direct local place, so the body-local local key is enough to
                // drive this pre-pass. The actual slot is resolved later.
                let entry = capacity.entry(place.base);
                let current = entry.or_insert(0);
                *current = (*current).max(fields.len());
            }
        }
    }
    capacity
}

fn capture_place_capacity(body: &TypedBody, env_local: Option<LocalId>) -> usize {
    let mut count = 0_usize;
    for (_, place) in body.iter_places() {
        if let Some(index) = capture_place_index(place, env_local) {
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
    for projection in projections {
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
                BuiltinType::Array | BuiltinType::Matrix | BuiltinType::RowView => {
                    arguments.first().copied()
                }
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
            let callable = types.callable(signature)?;
            let contains_substituted = callable
                .parameters
                .iter()
                .map(|parameter| parameter.passing_type)
                .chain(std::iter::once(callable.result))
                .any(|parameter| contains_substituted_parameter(types, parameter, substitution));
            return (!contains_substituted).then_some(ty);
        }
        _ => return Some(ty),
    };
    if substituted == original {
        Some(ty)
    } else {
        find_interned_type(types, &substituted)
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

fn contains_substituted_parameter(
    types: &TypeInterner,
    ty: TypeId,
    substitution: &BTreeMap<GenericParamId, TypeId>,
) -> bool {
    match types.get(ty) {
        Some(TypeKind::Parameter(parameter)) => substitution.contains_key(parameter),
        Some(TypeKind::Tuple(elements)) => elements
            .iter()
            .any(|element| contains_substituted_parameter(types, *element, substitution)),
        Some(TypeKind::InlineArray { element, .. }) | Some(TypeKind::Slice { element }) => {
            contains_substituted_parameter(types, *element, substitution)
        }
        Some(TypeKind::Reference { target, .. }) => {
            contains_substituted_parameter(types, *target, substitution)
        }
        Some(TypeKind::Nominal { arguments, .. })
        | Some(TypeKind::Closure { arguments, .. })
        | Some(TypeKind::GeneratorFrame { arguments, .. }) => arguments
            .iter()
            .any(|argument| contains_substituted_parameter(types, *argument, substitution)),
        _ => false,
    }
}

fn find_interned_type(types: &TypeInterner, kind: &TypeKind) -> Option<TypeId> {
    (0..types.len()).find_map(|raw| {
        let ty = TypeId::from_raw(raw as u64);
        (types.get(ty) == Some(kind)).then_some(ty)
    })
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

/// Deterministically canonicalize a type-argument vector.
///
/// Generic substitution order is part of the type identity, so this helper
/// preserves order; it only provides one shared spelling for caching and
/// comparison.
pub fn canonicalize_type_args(type_args: &[TypeId]) -> Vec<TypeId> {
    type_args.to_vec()
}

/// Compare two type-argument vectors in canonical form.
pub fn type_args_equal(left: &[TypeId], right: &[TypeId]) -> bool {
    canonicalize_type_args(left) == canonicalize_type_args(right)
}

#[derive(Default)]
struct PreparedOriginMetadata {
    storage_origins: BTreeMap<StorageRoleId, StorageOriginId>,
    storage_origin_sites: BTreeMap<StorageOriginId, StorageOriginSite>,
    loan_origins: BTreeMap<LoanRoleId, LoanOriginId>,
    loan_origin_sites: BTreeMap<LoanOriginId, LoanOriginSite>,
    selections: BTreeMap<SelectionId, SelectionRecord>,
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
) -> Result<PreparedOriginMetadata, PrepareError> {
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
    for (slot, storage) in shape.env_field_storage_map() {
        for (index, storage) in storage.iter().enumerate() {
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            storage_sites
                .entry(*storage)
                .or_insert(StorageOriginSite::EnvironmentField { base: *slot, index });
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
    let mut metadata = PreparedOriginMetadata::default();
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
    let roots = reference_root_aliases(body);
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

/// Prepare one body shape using a globally shared role allocator./// Prepare one body shape using a globally shared role allocator.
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
    let mut roles = allocator.begin_body();
    let mut builder = ContextShape::builder();
    let mut next_group_role = 0_u32;
    let mut local_slots: BTreeMap<LocalId, SlotId> = BTreeMap::new();
    let mut local_storage: BTreeMap<LocalId, StorageRoleId> = BTreeMap::new();
    let mut local_allocations: BTreeMap<LocalId, AllocationRoleId> = BTreeMap::new();
    let mut local_types: BTreeMap<SlotId, TypeId> = BTreeMap::new();
    let mut parameter_slots = Vec::new();
    let mut parameter_modes = Vec::new();
    let mut writable_slots = BTreeSet::new();
    let mut return_slot = None;
    let mut parameter_index = 0_u32;

    let env_local = body.iter_locals().find_map(|(local, declaration)| {
        matches!(declaration.role, LocalRole::Environment).then_some(local)
    });
    let body_capture_count = closure_capture_count(body, env_local);
    let construct_capacity = closure_construct_capacity(body);
    let mut env_capacity = body_capture_count;
    let mut env_field_slots: BTreeMap<SlotId, Vec<SlotId>> = BTreeMap::new();
    let mut env_field_storage: BTreeMap<SlotId, Vec<StorageRoleId>> = BTreeMap::new();
    let mut env_field_allocations: BTreeMap<SlotId, Vec<AllocationRoleId>> = BTreeMap::new();

    for (local, declaration) in body.iter_locals() {
        let slot = roles.alloc_slot()?;
        let storage = roles.alloc_storage_role()?;
        let allocation = roles.alloc_allocation_role()?;
        local_slots.insert(local, slot);
        local_storage.insert(local, storage);
        local_allocations.insert(local, allocation);
        local_types.insert(slot, declaration.ty);
        if declaration.role == LocalRole::Binding && matches!(types.get(declaration.ty),
            Some(TypeKind::Nominal { definition, .. }) if definitions.destructor(*definition).is_some()
            && definitions.type_def(*definition).is_some_and(|def| def.fields().is_some())) {
            builder.construction_locals.insert(local);
        }
        if types.get(declaration.ty) == Some(&TypeKind::Bool) {
            builder.boolean_slots.insert(slot);
        }

        let mode = match types.get(declaration.ty) {
            Some(TypeKind::Reference { mode, .. }) => Some(*mode),
            _ => None,
        };
        let is_env_parameter = body.kind == BodyKind::Closure && Some(local) == env_local;
        let convention = if mode.is_some() || is_env_parameter {
            OwnershipConvention::Reference
        } else {
            OwnershipConvention::OrdinaryValue
        };
        let copyable =
            crate::types::properties::is_copyable_shape(definitions, types, declaration.ty);
        let writable = declaration.binding_mutability.is_mutable()
            || matches!(declaration.role, LocalRole::Temporary);

        builder = builder
            .direct_local(local, slot)
            .slot_footprint(slot, [storage])
            .storage_allocation(storage, allocation)
            .copyable(slot, copyable)
            .convention(slot, convention);
        if matches!(
            nominal_builtin(types, definitions, declaration.ty),
            Some(BuiltinType::Box)
        ) {
            builder = builder.box_slot(slot);
        }
        if generator_frame_body(types, definitions, declaration.ty).is_some() {
            builder = builder.generator_frame_slot(slot);
        }
        if let Some(labels) = variant_labels_for_type(types, definitions, declaration.ty) {
            builder = builder.variant_observation(local, slot, labels);
        }
        match nominal_builtin(types, definitions, declaration.ty) {
            Some(BuiltinType::Array) => builder = builder.owned_array_slot(slot),
            Some(BuiltinType::Claim) => builder = builder.claim_slot(slot),
            Some(BuiltinType::Matrix) => {
                let role = alloc_group_role(&mut next_group_role)?;
                builder = builder.matrix_slot(slot).group_role(slot, role);
            }
            Some(BuiltinType::RowView) => {
                let role = alloc_group_role(&mut next_group_role)?;
                builder = builder.row_view_slot(slot).group_role(slot, role);
            }
            _ => {}
        }
        if writable {
            writable_slots.insert(slot);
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
            let environment = is_env_parameter.then_some(body.id);
            let fallback = if is_env_parameter {
                capture_place_capacity(body, env_local)
            } else {
                construct_capacity
                    .get(&local)
                    .copied()
                    .unwrap_or(DEFAULT_ENV_CAPACITY)
            };
            let layout = EnvironmentLayout::for_value(
                types,
                definitions,
                declaration.ty,
                environment,
                fallback,
            )?;
            env_capacity = env_capacity.max(layout.fields.len());
            let fields = layout.allocate(slot, &mut roles, &mut builder, &mut local_types)?;
            env_field_slots.insert(slot, fields.slots);
            env_field_storage.insert(slot, fields.storage);
            env_field_allocations.insert(slot, fields.allocations);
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
    let slot_storage_for_fields = local_slots
        .iter()
        .filter_map(|(local, slot)| local_storage.get(local).map(|storage| (*slot, *storage)))
        .collect();
    let slot_allocations_for_fields = local_slots
        .iter()
        .filter_map(|(local, slot)| {
            local_allocations
                .get(local)
                .map(|allocation| (*slot, *allocation))
        })
        .collect();
    let mut seen_field_types: Vec<TypeId> = Vec::new();
    let mut array_lengths = analyze_array_lengths(body, types, definitions, &local_slots);
    let array_path_lengths = analyze_array_path_lengths(body, definitions, &local_slots);
    if let Some(constants) = constants {
        builder.boolean_literals = constants
            .iter()
            .filter_map(|(id, value)| match value {
                Constant::Bool(value) => Some((id, *value)),
                _ => None,
            })
            .collect();
    }
    let mut constant_indices = BTreeMap::new();
    for (local, value) in analyze_local_constants(body, constants) {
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
        for (destination, sources) in local_write_sources(body, None) {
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
    let mut index = FieldLayoutIndex {
        storage: slot_storage_for_fields,
        allocations: slot_allocations_for_fields,
        paths: BTreeMap::new(),
        array_lengths, array_path_lengths, indexed_references,
    };
    for (slot, ty) in local_types.clone() {
        builder = allocate_field_schema(
            types,
            definitions,
            &mut roles,
            builder,
            &mut local_types,
            &mut index,
            slot,
            slot,
            ty,
            &[],
            0,
            &mut seen_field_types,
            &mut 0,
            &mut env_capacity,
            &mut next_group_role,
        )?;
    }

    let FieldLayoutIndex { paths: field_slot_index, storage: slot_storage_for_fields,
        allocations: slot_allocations_for_fields, .. } = index;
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

    let mut capture_place_fields: BTreeMap<PlaceId, (SlotId, u32)> = BTreeMap::new();
    for (place, path) in body.iter_places() {
        let Some(slot) = local_slots.get(&path.base).copied() else {
            return Err(PrepareError::UnknownLocal {
                body: body.id,
                local: path.base,
            });
        };
        let capture_index = capture_place_index(path, env_local);
        if let Some(index) = capture_index {
            if let Some(field_slot) = env_field_slots
                .get(&slot)
                .and_then(|fields| fields.get(index as usize))
                .copied()
            {
                capture_place_fields.insert(place, (slot, index));
                builder = builder.capture_field(place, slot, index, field_slot);
                continue;
            }
        }
        // A projection rooted at a capture field names storage reached through
        // that field's reference. Map the whole place to the field slot so a
        // dereference uses the captured reference loan rather than the
        // environment handle.
        if let Some(index) = capture_field_prefix_index(path, env_local) {
            if let Some(field_slot) = env_field_slots
                .get(&slot)
                .and_then(|fields| fields.get(index as usize))
                .copied()
            {
                capture_place_fields.insert(place, (slot, index));
                let payload = Place::new(path.base, path.projections[2..].to_vec());
                let projected = structural_prefix_steps(&payload, &constant_indices)
                    .and_then(|steps| field_slot_index.get(&(field_slot, steps)).copied())
                    .unwrap_or(field_slot);
                builder = builder.capture_field(place, slot, index, projected);
                if let Some(value_type) = resolve_place_value_type(types, definitions, body, path) {
                    let copyable =
                        crate::types::properties::is_copyable_shape(definitions, types, value_type);
                    builder = builder
                        .place_value_type(place, value_type)
                        .place_copyable(place, copyable);
                    if is_sequence_index_place(types, definitions, body, path) {
                        builder = builder.element_place(place, field_slot, value_type);
                    }
                }
                continue;
            }
        }
        let exact_slot = {
            let mut steps = structural_prefix_steps(path, &constant_indices).unwrap_or_default();
            loop {
                if !steps.is_empty() {
                    if let Some(found) = field_slot_index.get(&(slot, steps.clone())).copied() {
                        break Some(found);
                    }
                }
                match steps.last() {
                    // A dynamic-length array has no prepared element child.
                    // Keep the containing array field as the storage subject
                    // of an indexed operation rather than falling back to the
                    // whole aggregate.
                    Some(FieldStep::Element(_)) => {
                        steps.pop();
                    }
                    _ => break None,
                }
            }
            .or_else(|| {
                structural_field_steps(path, &constant_indices)
                    .filter(|steps| !steps.is_empty())
                    .and_then(|steps| field_slot_index.get(&(slot, steps)).copied())
            })
            .unwrap_or(slot)
        };
        builder = builder.place(place, exact_slot);
        if let Some(value_type) = resolve_place_value_type(types, definitions, body, path) {
            let copyable =
                crate::types::properties::is_copyable_shape(definitions, types, value_type);
            builder = builder
                .place_value_type(place, value_type)
                .place_copyable(place, copyable);
            if is_sequence_index_place(types, definitions, body, path) {
                let (element_base, index) =
                    element_place_details(path, slot, &field_slot_index, &constant_indices);
                builder = match index {
                    Some(index) => {
                        builder.element_place_index(place, element_base, value_type, index)
                    }
                    None => builder.element_place(place, element_base, value_type),
                };
            }
        }
    }

    let mut borrow_origins = BTreeMap::new();
    // Immutable byte slices can share an abstract target across branch joins.
    let mut literal_target = None;
    for (block, basic_block) in body.iter_blocks() {
        for (index, operation) in basic_block.operations.iter().enumerate() {
            let point = ProgramPoint::new(block, u32::try_from(index).unwrap_or(u32::MAX));
            if let OperationKind::Constant { value, .. } = operation.kind {
                if constants.and_then(|pool| pool.bytes(value)).is_some() {
                    let (slot, storage, allocation) = match literal_target {
                        Some(target) => target,
                        None => *literal_target.insert((
                            roles.alloc_slot()?,
                            roles.alloc_storage_role()?,
                            roles.alloc_allocation_role()?,
                        )),
                    };
                    let mut literal =
                        BorrowRoles::new(roles.alloc_loan_role()?, allocation, vec![storage]);
                    literal.static_target = Some(slot);
                    builder = builder
                        .slot_footprint(slot, [storage])
                        .storage_allocation(storage, allocation)
                        .copyable(slot, true)
                        .borrow(point, literal, RefMode::Shared);
                    borrow_origins.insert(point, roles.alloc_loan_origin()?);
                }
                continue;
            }
            let OperationKind::Borrow { source, mode, .. } = &operation.kind else {
                continue;
            };
            let Some(path) = body.place(*source) else {
                return Err(PrepareError::UnknownPlace {
                    body: body.id,
                    place: *source,
                });
            };
            let capture_field = capture_place_fields.get(source).copied();
            let (storage, allocation) =
                match capture_field {
                    Some((env, field_index)) => {
                        let storage = env_field_storage
                            .get(&env)
                            .and_then(|roles| roles.get(field_index as usize))
                            .copied();
                        let allocation = env_field_allocations
                            .get(&env)
                            .and_then(|roles| roles.get(field_index as usize))
                            .copied();
                        match (storage, allocation) {
                            (Some(storage), Some(allocation)) => (storage, allocation),
                            _ => {
                                return Err(PrepareError::UnknownLocal {
                                    body: body.id,
                                    local: path.base,
                                })
                            }
                        }
                    }
                    None => {
                        let base_slot = local_slots.get(&path.base).copied().ok_or(
                            PrepareError::UnknownLocal {
                                body: body.id,
                                local: path.base,
                            },
                        )?;
                        let steps = structural_field_steps(path, &constant_indices);
                        let exact_field = steps
                            .as_ref()
                            .filter(|steps| !steps.is_empty())
                            .and_then(|steps| {
                                field_slot_index.get(&(base_slot, steps.clone())).copied()
                            });
                        // A prepared element has its own target slot. Its lender
                        // allocation is the containing sequence across calls.
                        let storage_slot = match steps.as_deref() {
                            Some([prefix @ .., FieldStep::Element(_)]) if prefix.is_empty() => {
                                Some(base_slot)
                            }
                            Some([prefix @ .., FieldStep::Element(_)]) => {
                                field_slot_index.get(&(base_slot, prefix.to_vec())).copied()
                            }
                            _ => exact_field,
                        };
                        let Some(storage) = exact_field
                            .and_then(|field| slot_storage_for_fields.get(&field).copied())
                            .or_else(|| local_storage.get(&path.base).copied())
                        else {
                            return Err(PrepareError::UnknownLocal {
                                body: body.id,
                                local: path.base,
                            });
                        };
                        let Some(allocation) = storage_slot
                            .and_then(|field| slot_allocations_for_fields.get(&field).copied())
                            .or_else(|| local_allocations.get(&path.base).copied())
                        else {
                            return Err(PrepareError::UnknownLocal {
                                body: body.id,
                                local: path.base,
                            });
                        };
                        (storage, allocation)
                    }
                };
            let loan = roles.alloc_loan_role()?;
            let origin = roles.alloc_loan_origin()?;
            let mut borrow_roles = BorrowRoles::new(loan, allocation, vec![storage]);
            if let Some(field) = aggregate_field_index(path) {
                borrow_roles = borrow_roles.with_field(field);
            }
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
        if matches!(kind, Some(IntrinsicKind::SplitAt)) {
            let roles = SplitAtRoles::new(
                roles.alloc_loan_role()?,
                roles.alloc_loan_role()?,
                roles.alloc_allocation_role()?,
            );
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
                            field_slot_index.get(&(slot, vec![FieldStep::Tuple(index)]))
                        {
                            builder = builder.group_role(*field, role);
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
    // it must not be read through `Definitions`. The parameters actually used
    // by the body are recoverable from its local types and are sufficient for
    // instantiation and callable dispatch.
    let generic_params = if body.kind == BodyKind::Closure {
        closure_generic_params(body, types)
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
    let cleanups = build_cleanup_sets(std::iter::once(body), &FrameLayouts::new());
    let (moves, yield_sequence) = constants
        .map(|constants| super::guarded_moves::prove(body, constants, &cleanups, &constant_indices))
        .unwrap_or_default();
    builder.guarded_moves = moves;
    builder.safe_arithmetic = constants.map(|pool| super::integer_ranges::prove(body, types, pool, &cleanups)).unwrap_or_default();
    if body.kind == BodyKind::Function {
        builder.scalar_locals = body.iter_locals().filter_map(|(id, local)| {
            matches!(types.get(local.ty), Some(TypeKind::Bool | TypeKind::Void
                | TypeKind::Integer(_) | TypeKind::Float(_))).then_some(id)
        }).collect();
    }
    builder.drop_access = prepare_drop_access(body, types, definitions);
    builder = builder
        .capture_count(body_capture_count)
        .env_capacity(env_capacity)
        .parameter_clears_children(parameter_clears_children)
        .cleanup_sets(cleanups);
    let mut shape = builder.build();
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
                    return Some((roles.loan, index));
                }
                ty = projected_value_type(types, definitions, ty, step)?;
            }
            None
        })
        .chain(shape.split_at_roles_map().values().flat_map(|roles| {
            [(roles.prefix_loan, None), (roles.suffix_loan, None)]
        }))
        .collect();
    shape.yield_sequence = yield_sequence;
    let return_storage = shape.footprint(return_slot).to_vec();
    let metadata = build_origin_metadata(body.id, &shape, &borrow_origins, &mut roles)?;
    shape.install_origin_metadata(
        metadata.storage_origins,
        metadata.storage_origin_sites,
        metadata.loan_origins,
        metadata.loan_origin_sites,
        metadata.selections,
    );

    roles.finish();

    Ok(PreparedBodyShape {
        body: body.id,
        shape,
        parameter_slots,
        parameter_modes,
        return_slot,
        return_storage,
        writable_slots,
        generic_params,
        signature: body.signature,
        local_types,
        local_slots,
        borrow_origins,
    })
}

/// Immutable prepared-shape table keyed by body, with a substitution cache.
#[derive(Clone, Debug, Default)]
pub struct PreparedBodyShapeTable {
    pub(super) field_allocator: RoleAllocator,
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

    /// The finite program-wide capture count used to trim every reserved
    /// environment field list.
    pub fn capture_capacity(&self) -> usize {
        self.entries
            .values()
            .map(|prepared| prepared.shape.capture_count())
            .max()
            .unwrap_or(0)
    }

    /// Instantiate and cache a context shape for one body/type-argument pair.
    pub fn instantiate(
        &mut self,
        body: BodyId,
        type_args: &[TypeId],
        types: &mut TypeInterner,
        definitions: &Definitions,
    ) -> Result<&ContextShape, PrepareError> {
        let prepared = self
            .entries
            .get(&body)
            .cloned()
            .ok_or(PrepareError::MissingBody { body })?;
        let key = (body, canonicalize_type_args(type_args));
        if !self.instantiated.contains_key(&key) {
            let capacity = self.capture_capacity();
            let shape = prepared.instantiate_with_fields(type_args, types, definitions, capacity, &mut self.field_allocator)?;
            self.instantiated.insert(key.clone(), shape);
        }
        self.instantiated
            .get(&key)
            .ok_or(PrepareError::MissingBody { body })
    }

    /// Number of cached instantiations.
    pub fn instantiated_len(&self) -> usize {
        self.instantiated.len()
    }
}
