//! Concrete observation projection.
//!
//! The projection maps concrete cells, allocations, loans, holders, and slots
//! to prepared semantic roles using a [`RoleInterpretation`]. Every fact is
//! derived from concrete storage, permission, or loan data; no abstract
//! transfer is consulted.
//!
//! Two concrete loans can share one static origin while having different
//! holders. They remain distinct [`LoanObservation`] entries, and an explicit
//! interpretation can assign them distinct roles. No comparison equates loans
//! through their origin alone.

use std::collections::{BTreeMap, BTreeSet};

use crate::analysis::facts::{GroupMask, MayFact, MustFact};
use crate::analysis::partitions::ObservationLabel;
use crate::analysis::prepare::PreparedBodyShapeTable;
use crate::analysis::shape::{ContextShape, FieldStep, MemberStep};
use crate::ids::{
    ActivationId, AllocationId, AllocationRoleId, BodyId, CellId, LoanInstanceId, LoanOriginId,
    LoanRoleId, LocalId, ProgramPoint, SlotId, StorageRoleId,
};
use crate::runtime::loans::{Controller, LoanOutput, LoanStore, PermissionStore};
use crate::runtime::machine::Machine;
use crate::runtime::storage::{CellState, Storage};
use crate::runtime::value::{RuntimeValue, ValueOccurrenceId};
use crate::types::RefMode;

/// Possible observations of one concrete state.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MayObs {
    facts: BTreeSet<MayFact>,
}

impl MayObs {
    /// Build from a fact set.
    pub fn new(facts: BTreeSet<MayFact>) -> Self {
        Self { facts }
    }

    /// Insert one possible fact.
    pub fn insert(&mut self, fact: MayFact) -> bool {
        self.facts.insert(fact.canonicalize())
    }

    /// True when the fact is present.
    pub fn contains(&self, fact: &MayFact) -> bool {
        self.facts.contains(&fact.canonicalize())
    }

    /// Iterate in canonical fact order.
    pub fn iter(&self) -> impl Iterator<Item = &MayFact> {
        self.facts.iter()
    }

    /// Borrow the underlying set.
    pub fn as_set(&self) -> &BTreeSet<MayFact> {
        &self.facts
    }

    /// Number of observed facts.
    pub fn len(&self) -> usize {
        self.facts.len()
    }

    /// True when no fact was observed.
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
    }
}

impl FromIterator<MayFact> for MayObs {
    fn from_iter<T: IntoIterator<Item = MayFact>>(iter: T) -> Self {
        Self::new(iter.into_iter().map(MayFact::canonicalize).collect())
    }
}

/// Guaranteed observations of one concrete state.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MustObs {
    facts: BTreeSet<MustFact>,
}

impl MustObs {
    /// Build from a fact set.
    pub fn new(facts: BTreeSet<MustFact>) -> Self {
        Self { facts }
    }

    /// Insert one guaranteed fact.
    pub fn insert(&mut self, fact: MustFact) -> bool {
        self.facts.insert(fact.canonicalize())
    }

    /// True when the fact is present.
    pub fn contains(&self, fact: &MustFact) -> bool {
        self.facts.contains(&fact.canonicalize())
    }

    /// Iterate in canonical fact order.
    pub fn iter(&self) -> impl Iterator<Item = &MustFact> {
        self.facts.iter()
    }

    /// Borrow the underlying set.
    pub fn as_set(&self) -> &BTreeSet<MustFact> {
        &self.facts
    }

    /// Number of observed facts.
    pub fn len(&self) -> usize {
        self.facts.len()
    }

    /// True when no fact was observed.
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
    }
}

impl FromIterator<MustFact> for MustObs {
    fn from_iter<T: IntoIterator<Item = MustFact>>(iter: T) -> Self {
        Self::new(iter.into_iter().map(MustFact::canonicalize).collect())
    }
}

/// Which optional concrete observations to include.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ObservationConfig {
    /// Emit `Initialization` may facts for mapped cells.
    pub initialization: bool,
    /// Emit `Cardinality` may facts for present mapped slots.
    pub cardinality: bool,
}

impl ObservationConfig {
    /// Include only the categories the abstract may domain always retains.
    ///
    /// The abstract solver deliberately keeps initialization and cardinality
    /// alternatives out of many reachable partitions. Checking those optional
    /// categories against the default state therefore reports facts that are
    /// concretely true but intentionally not materialized instead of finding a
    /// real coverage defect.
    pub const fn conservative() -> Self {
        Self {
            initialization: false,
            cardinality: false,
        }
    }

    /// Include every representable may-fact category.
    ///
    /// This is an explicit opt-in for tests that want the full vocabulary.
    pub const fn full() -> Self {
        Self {
            initialization: true,
            cardinality: true,
        }
    }
}

impl Default for ObservationConfig {
    fn default() -> Self {
        Self::conservative()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ProjectedTarget {
    slot: SlotId,
    storage: Vec<StorageRoleId>,
    allocation: AllocationRoleId,
}

/// The explicit mapping from concrete identities to prepared semantic roles.
///
/// The builder accepts already allocated roles and never allocates. Auto
/// interpretation from a prepared table is available through
/// [`RoleInterpretation::from_machine`]; tests and the driver may instead build
/// an explicit mapping cell by cell.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RoleInterpretation {
    // Static bytes are already in the program, even before a first read
    // materializes their interpreter cells.
    byte_pool: Option<(SlotId, StorageRoleId)>,
    cell_slots: BTreeMap<CellId, SlotId>,
    slot_roots: BTreeMap<SlotId, CellId>,
    cell_storage: BTreeMap<CellId, StorageRoleId>,
    field_cells: BTreeMap<SlotId, CellId>,
    field_storage: BTreeMap<SlotId, StorageRoleId>,
    field_bases: BTreeMap<SlotId, CellId>,
    field_absent: BTreeMap<SlotId, CellId>,
    member_facts: BTreeSet<MustFact>,
    member_holders: BTreeMap<CellId, SlotId>,
    element_children: BTreeMap<SlotId, BTreeSet<SlotId>>,
    writable_slots: BTreeSet<SlotId>,
    allocation_roles: BTreeMap<AllocationId, AllocationRoleId>,
    loan_roles: BTreeMap<LoanInstanceId, LoanRoleId>,
    task_environments: BTreeMap<LoanInstanceId, ActivationId>,
    projected_targets: BTreeMap<LoanInstanceId, ProjectedTarget>,
    loan_storage: BTreeMap<LoanRoleId, Vec<StorageRoleId>>,
    loan_allocation: BTreeMap<LoanRoleId, AllocationRoleId>,
    holder_slots: BTreeMap<ValueOccurrenceId, SlotId>,
    labels: Vec<ObservationLabel>,
    array_positions: BTreeSet<usize>,
}

impl RoleInterpretation {
    /// Start with an empty interpretation.
    pub fn new() -> Self {
        Self::default()
    }

    /// Map a concrete cell to a prepared slot and storage role.
    pub fn map_cell(&mut self, cell: CellId, slot: SlotId, storage: StorageRoleId) {
        self.cell_slots.insert(cell, slot);
        self.slot_roots.entry(slot).or_insert(cell);
        self.cell_storage.insert(cell, storage);
    }

    /// Map a concrete allocation to a prepared allocation role.
    pub fn map_allocation(&mut self, allocation: AllocationId, role: AllocationRoleId) {
        self.allocation_roles.insert(allocation, role);
    }

    /// Map one concrete loan instance to a prepared loan role.
    pub fn map_loan(&mut self, loan: LoanInstanceId, role: LoanRoleId) {
        self.loan_roles.insert(loan, role);
    }

    /// Map one concrete child cell to a prepared field slot and storage role.
    pub fn map_field(
        &mut self,
        cell: CellId,
        slot: SlotId,
        storage: Option<StorageRoleId>,
        base_root: CellId,
    ) {
        self.field_cells.insert(slot, cell);
        self.field_bases.insert(slot, base_root);
        // A prepared field child owns its concrete cell for loan targets and
        // cell observations. Record it after the base footprint so the child
        // identity wins over the coarse parent slot.
        self.slot_roots.entry(slot).or_insert(cell);
        self.cell_slots.insert(cell, slot);
        if let Some(storage) = storage {
            self.field_storage.insert(slot, storage);
            self.cell_storage.insert(cell, storage);
        }
    }

    fn map_runtime_field(
        &mut self,
        storage: &Storage,
        cell: CellId,
        slot: SlotId,
        role: Option<StorageRoleId>,
        base_root: CellId,
    ) {
        self.map_field(cell, slot, role, base_root);
        // Unindexed backing cells belong to the nearest array field. A
        // prepared child can still refine the mapping later in this walk.
        if let Ok(RuntimeValue::Array(_)) = storage.value(cell) {
            self.map_owned_cells(storage, cell, slot, role);
        }
    }

    fn map_owned_cells(
        &mut self,
        storage: &Storage,
        cell: CellId,
        slot: SlotId,
        role: Option<StorageRoleId>,
    ) {
        for child in storage.access_footprint(cell) {
            self.cell_slots.insert(child, slot);
            if let Some(role) = role {
                self.cell_storage.insert(child, role);
            }
        }
    }

    /// Record that a prepared field slot's current parent has no concrete child
    /// cell. The parent root is retained so the projection can distinguish an
    /// absent aggregate from a merely unresolved path.
    pub fn map_field_absent(
        &mut self,
        slot: SlotId,
        base_root: CellId,
        storage: Option<StorageRoleId>,
    ) {
        self.field_bases.insert(slot, base_root);
        if let Some(storage) = storage {
            self.field_storage.insert(slot, storage);
        }
        self.field_absent.insert(slot, base_root);
    }

    fn map_missing_field(
        &mut self,
        slot: SlotId,
        missing: MissingField,
        storage: Option<StorageRoleId>,
    ) {
        self.map_field_absent(slot, missing.parent, storage);
        if missing.inactive {
            self.member_facts.insert(MustFact::InactivePayload(slot));
        }
    }

    /// Map one reference occurrence to the slot that holds it.
    pub fn map_holder(&mut self, holder: ValueOccurrenceId, slot: SlotId) {
        self.holder_slots.insert(holder, slot);
    }

    /// The prepared slot of a concrete cell.
    pub fn cell_slot(&self, cell: CellId) -> Option<SlotId> {
        self.cell_slots.get(&cell).copied()
    }

    /// The representative root cell of a prepared slot.
    pub fn slot_root(&self, slot: SlotId) -> Option<CellId> {
        self.slot_roots.get(&slot).copied()
    }

    /// The prepared storage role of a concrete cell.
    pub fn cell_storage(&self, cell: CellId) -> Option<StorageRoleId> {
        self.cell_storage.get(&cell).copied()
    }

    /// The concrete child cell of a prepared field slot.
    pub fn field_cell(&self, slot: SlotId) -> Option<CellId> {
        self.field_cells.get(&slot).copied()
    }

    /// The prepared storage role of one field slot.
    pub fn field_storage(&self, slot: SlotId) -> Option<StorageRoleId> {
        self.field_storage.get(&slot).copied()
    }

    /// The representative root cell of the field slot's current parent.
    pub fn field_base(&self, slot: SlotId) -> Option<CellId> {
        self.field_bases.get(&slot).copied()
    }

    /// Whether a prepared slot was marked writable.
    pub fn slot_writable(&self, slot: SlotId) -> bool {
        self.writable_slots.contains(&slot)
    }

    /// The prepared allocation role of a concrete allocation.
    pub fn allocation_role(&self, allocation: AllocationId) -> Option<AllocationRoleId> {
        self.allocation_roles.get(&allocation).copied()
    }

    /// The prepared loan role of one concrete instance.
    pub fn loan_role(&self, loan: LoanInstanceId) -> Option<LoanRoleId> {
        self.loan_roles.get(&loan).copied()
    }

    /// The prepared storage roles of one loan role.
    pub fn loan_storage(&self, role: LoanRoleId) -> Option<&[StorageRoleId]> {
        self.loan_storage.get(&role).map(Vec::as_slice)
    }

    /// The prepared lifetime allocation role of one loan role.
    pub fn loan_allocation(&self, role: LoanRoleId) -> Option<AllocationRoleId> {
        self.loan_allocation.get(&role).copied()
    }

    /// The prepared element children of one array or slice slot.
    pub fn element_child_slots(&self, slot: SlotId) -> Option<&BTreeSet<SlotId>> {
        self.element_children.get(&slot)
    }

    /// The slot that holds one reference occurrence.
    pub fn holder_slot(&self, holder: ValueOccurrenceId) -> Option<SlotId> {
        self.holder_slots.get(&holder).copied()
    }

    /// Selected concrete labels in partition-position order.
    pub fn labels(&self) -> &[ObservationLabel] {
        &self.labels
    }

    /// Build an automatic interpretation for the current machine state.
    ///
    /// Local cells are mapped through the prepared body's direct-local slots.
    /// A loan's creating body, instruction, and output identify its prepared
    /// role. For loans without a recorded site, use the holders and target
    /// cells to interpret the static origin. Each instance remains distinct.
    pub fn from_machine(machine: &Machine<'_>, prepared: &PreparedBodyShapeTable) -> Self {
        let mut interpretation = Self::new();
        let mut origin_roles: BTreeMap<(BodyId, u64), Vec<LoanRoleId>> = BTreeMap::new();
        // The solver merges every prepared body's field schema into a context
        // and then installs generator-frame observation positions. Mirror that
        // shape here so label vectors have the same width as the prepared
        // context, including frames reached through aggregate fields.
        let mut all_frame_slots: BTreeSet<SlotId> = BTreeSet::new();
        let mut merged_field_slots: BTreeSet<SlotId> = BTreeSet::new();

        for (body_id, body) in prepared
            .iter()
            .chain(prepared.activations.values().flatten().map(|s| (s.body, s)))
        {
            let shape = &body.shape;
            all_frame_slots.extend(shape.generator_frame_slots().iter().copied());
            merged_field_slots.extend(shape.field_value_types().keys().copied());
            interpretation
                .writable_slots
                .extend(shape.writable_slots().iter().copied());
            for (slot, path) in shape.field_paths() {
                if shape.slot_writable(path.base) {
                    interpretation.writable_slots.insert(*slot);
                }
                if matches!(path.steps.last(), Some(FieldStep::Element(_))) {
                    interpretation
                        .element_children
                        .entry(path.base)
                        .or_default()
                        .insert(*slot);
                }
            }
            for (point, roles) in shape.borrows() {
                if let Some(target) = roles.static_target {
                    if let Some(crate::mir::OperationKind::Constant { value, .. }) = machine
                        .program()
                        .body(body_id)
                        .and_then(|body| body.operation_at(*point))
                        .map(|op| &op.kind)
                    {
                        if let Some(cell) = machine.byte_constant_cell(*value) {
                            interpretation.map_cell(cell, target, roles.storage[0]);
                        } else if machine.program().constants.bytes(*value).is_some() {
                            interpretation.byte_pool = Some((target, roles.storage[0]));
                        }
                    }
                    continue;
                }
                origin_roles
                    .entry((body_id, runtime_origin(*point)))
                    .or_default()
                    .push(roles.loan);
                interpretation
                    .loan_storage
                    .insert(roles.loan, roles.storage.clone());
                interpretation
                    .loan_allocation
                    .insert(roles.loan, roles.allocation);
            }
            for (point, roles) in shape.matrix_roles_map() {
                let entry = origin_roles
                    .entry((body_id, runtime_origin(*point)))
                    .or_default();
                entry.extend(roles.domain_loans.iter().copied());
                entry.extend(roles.element_loans.iter().copied());
                for loan in roles.domain_loans.iter().chain(roles.element_loans.iter()) {
                    interpretation
                        .loan_storage
                        .insert(*loan, roles.storage.clone());
                    interpretation
                        .loan_allocation
                        .insert(*loan, roles.allocation);
                }
            }
        }
        for roles in origin_roles.values_mut() {
            roles.sort_unstable();
            roles.dedup();
        }

        let mut cell_bodies: BTreeMap<CellId, BodyId> = BTreeMap::new();
        // Visit inner activations first so a prepared slot shared by recursive
        // activations resolves its representative root in the current frame.
        for activation in machine.activations().iter().rev() {
            let Some(body) = prepared.activation(activation.body, activation.observed_layout)
            else {
                continue;
            };
            let shape = &body.shape;
            let mut activation_roots: BTreeMap<SlotId, CellId> = BTreeMap::new();
            for (index, cell) in activation.locals.iter().enumerate() {
                if *cell == CellId::from_u64(u64::MAX) {
                    continue;
                }
                let Ok(raw) = u32::try_from(index) else {
                    continue;
                };
                let local = LocalId::from_u32(raw);
                let Some(slot) = shape.direct_local_slot(local) else {
                    continue;
                };
                activation_roots.insert(slot, *cell);
                let storage = shape.footprint(slot).first().copied();
                let allocation_role = storage.and_then(|role| shape.storage_allocation(role));
                interpretation.map_footprint(
                    machine.storage(),
                    *cell,
                    slot,
                    storage,
                    allocation_role,
                );
            }

            for (field_slot, path) in shape.field_paths() {
                let Some(base_root) = activation_roots.get(&path.base).copied() else {
                    continue;
                };
                if interpretation.field_cells.contains_key(field_slot)
                    || interpretation.field_absent.contains_key(field_slot)
                {
                    continue;
                }
                let storage = shape.footprint(*field_slot).first().copied();
                match resolve_field_cell(machine.storage(), base_root, &path.steps) {
                    Ok(cell) => {
                        interpretation.map_runtime_field(
                            machine.storage(),
                            cell,
                            *field_slot,
                            storage,
                            base_root,
                        );
                        if let Some(allocation_role) =
                            storage.and_then(|role| shape.storage_allocation(role))
                        {
                            if let Some(allocation) =
                                machine.storage().cell(cell).map(|entry| entry.allocation)
                            {
                                interpretation.map_allocation(allocation, allocation_role);
                            }
                        }
                    }
                    Err(missing) => interpretation.map_missing_field(*field_slot, missing, storage),
                }
            }

            for cell in activation
                .locals
                .iter()
                .filter(|cell| **cell != CellId::from_u64(u64::MAX))
            {
                for member in machine.storage().inline_footprint(*cell) {
                    cell_bodies.entry(member).or_insert(activation.body);
                }
            }
        }

        let mut pending_frames: Vec<(BodyId, Vec<CellId>)> = Vec::new();
        let mut seen_frames: BTreeSet<CellId> = BTreeSet::new();
        let frame_candidates: Vec<CellId> = interpretation
            .slot_roots
            .values()
            .copied()
            .chain(interpretation.field_cells.values().copied())
            .collect();
        for cell in frame_candidates {
            if !machine.storage().is_live(cell) {
                continue;
            }
            if let Ok(RuntimeValue::GeneratorFrame { body, locals, .. }) =
                machine.storage().value(cell)
            {
                if seen_frames.insert(cell) {
                    pending_frames.push((*body, locals.clone()));
                }
            }
        }
        while let Some((frame_body, frame_locals)) = pending_frames.pop() {
            let Some(frame_prepared) = prepared.get(frame_body) else {
                continue;
            };
            interpretation.map_frame_children(
                machine.storage(),
                &frame_prepared.shape,
                &frame_locals,
                &mut pending_frames,
                &mut seen_frames,
            );
        }

        for (_, body) in prepared
            .iter()
            .chain(prepared.activations.values().flatten().map(|s| (s.body, s)))
        {
            interpretation.map_environment_fields(machine.storage(), &body.shape, prepared);
            for slot in body.shape.nested_arrays() {
                let Some(root) = interpretation
                    .slot_root(slot)
                    .or_else(|| interpretation.field_cell(slot))
                else {
                    continue;
                };
                let elements = match machine.storage().value(root) {
                    Ok(RuntimeValue::Array(array)) => &array.elements,
                    Ok(RuntimeValue::Aggregate(array)) => &array.components,
                    _ => continue,
                };
                for (index, path) in body.shape.array_paths(slot).iter().enumerate() {
                    if elements
                        .iter()
                        .all(|&cell| arrays_empty_at(machine.storage(), cell, path))
                    {
                        interpretation
                            .member_facts
                            .insert(MustFact::EmptyArraysAt(slot, index as u32 + 1));
                    }
                }
            }
        }

        if let Some(activation) = machine.activations().last() {
            if let Some(body) = prepared.activation(activation.body, activation.observed_layout) {
                let shape = &body.shape;
                for observation in shape.variant_observations() {
                    let local_cell = activation
                        .locals
                        .get(observation.local.index())
                        .copied()
                        .filter(|cell| *cell != CellId::from_u64(u64::MAX));
                    let cell = local_cell
                        .or_else(|| interpretation.slot_root(observation.slot))
                        .or_else(|| interpretation.field_cell(observation.slot));
                    let label = cell
                        .and_then(|cell| machine.storage().value(cell).ok())
                        .and_then(|value| match value {
                            RuntimeValue::Array(array) => {
                                interpretation.array_positions.insert(observation.position);
                                uniform_variant(machine.storage(), &array.elements)
                            }
                            RuntimeValue::Aggregate(aggregate)
                                if shape.element_child(observation.slot, 0).is_some() =>
                            {
                                interpretation.array_positions.insert(observation.position);
                                uniform_variant(machine.storage(), &aggregate.components)
                            }
                            RuntimeValue::Aggregate(aggregate) => aggregate.shape.variant(),
                            _ => None,
                        })
                        .map(ObservationLabel::Tag)
                        .unwrap_or(ObservationLabel::Inactive);
                    interpretation.labels.push(label);
                }

                // Generator frames are appended after carrier positions by
                // the solver: direct locals in local order, then merged field
                // slots in slot order. Pushing `Inactive` for an unresolved
                // frame keeps the key width identical to the prepared context
                // instead of selecting a truncated prefix key.
                let mut frame_slots: Vec<SlotId> = Vec::new();
                for slot in shape.direct_locals().values() {
                    if all_frame_slots.contains(slot) && !frame_slots.contains(slot) {
                        frame_slots.push(*slot);
                    }
                }
                for slot in &merged_field_slots {
                    if all_frame_slots.contains(slot) && !frame_slots.contains(slot) {
                        frame_slots.push(*slot);
                    }
                }
                for slot in frame_slots {
                    let label = interpretation
                        .slot_root(slot)
                        .or_else(|| interpretation.field_cell(slot))
                        .and_then(|cell| machine.storage().value(cell).ok())
                        .and_then(|value| match value {
                            RuntimeValue::GeneratorFrame { state, .. } => Some(*state),
                            _ => None,
                        })
                        .map(ObservationLabel::FrameState)
                        .unwrap_or(ObservationLabel::Inactive);
                    interpretation.labels.push(label);
                }
                for local in shape.callable_locals.values() {
                    let label = activation
                        .locals
                        .get(local.index())
                        .and_then(|cell| machine.storage().value(*cell).ok())
                        .and_then(|value| match value {
                            RuntimeValue::Closure { body, .. } => {
                                Some(ObservationLabel::Closure(*body))
                            }
                            _ => None,
                        })
                        .unwrap_or(ObservationLabel::Inactive);
                    interpretation.labels.push(label);
                }
            }
        }

        let mut holder_bodies: BTreeMap<ValueOccurrenceId, BodyId> = BTreeMap::new();
        for (cell, entry) in machine.storage().iter_cells() {
            if let CellState::Present(RuntimeValue::Reference(reference)) = &entry.state {
                if let Some(body) = cell_bodies.get(&cell).copied() {
                    holder_bodies.entry(reference.holder).or_insert(body);
                }
                // A slice's access target starts at its first element. Its
                // lender is the original sequence, even for an empty suffix.
                let cell = reference
                    .source
                    .as_ref()
                    .map_or(reference.target.cell, |source| source.slot);
                for &instance in &reference.loans {
                    if let Some(target) =
                        interpretation.projected_target(machine, prepared, instance, cell)
                    {
                        interpretation.projected_targets.insert(instance, target);
                    }
                }
            }
        }

        // Spawn supplies its own hidden environment argument. Its exclusive
        // access belongs to the child's root activation. There is no Borrow
        // instruction in the parent for this runtime-created reference.
        for (task, _, stack) in machine.tasks() {
            let Some(root) = stack
                .first()
                .filter(|a| a.id == task && machine.spawn_site(task).is_some())
            else {
                continue;
            };
            let Some(body) = machine.program().body(root.body) else {
                continue;
            };
            let Some((env, _)) = body
                .iter_locals()
                .find(|(_, local)| local.role == crate::mir::LocalRole::Environment)
            else {
                continue;
            };
            let Ok(RuntimeValue::Reference(reference)) =
                machine.storage().value(root.locals[env.index()])
            else {
                continue;
            };
            if reference.mode == RefMode::Exclusive
                && matches!(
                    machine.storage().value(reference.target.cell),
                    Ok(RuntimeValue::Closure { body, .. }) if *body == root.body
                )
            {
                for &loan in &reference.loans {
                    interpretation.task_environments.insert(loan, task);
                }
            }
        }

        let top_body = machine
            .activations()
            .last()
            .map(|activation| activation.body);
        for (instance, loan) in machine.loans().iter() {
            if interpretation.task_environments.contains_key(&instance) {
                continue;
            }
            if let Some((body, point, output)) = loan.site {
                let index = machine
                    .loans()
                    .origin_layouts
                    .get(&instance)
                    .copied()
                    .unwrap_or(0);
                let role = prepared
                    .activation(body, index)
                    .and_then(|body| match output {
                        LoanOutput::Borrow => {
                            body.shape.borrow_roles(point).map(|roles| roles.loan)
                        }
                        LoanOutput::SplitPrefix => body
                            .shape
                            .split_at_roles(point)
                            .map(|roles| roles.prefix_loan),
                        LoanOutput::SplitSuffix => body
                            .shape
                            .split_at_roles(point)
                            .map(|roles| roles.suffix_loan),
                        LoanOutput::MatrixElement => body
                            .shape
                            .matrix_roles(point)
                            .and_then(|roles| roles.element_loans.first().copied()),
                    });
                if let Some(role) = role {
                    interpretation.map_loan(instance, role);
                }
                continue;
            }
            let origin = loan.origin.raw_u64();
            let mut body: Option<BodyId> = None;
            for holder in &loan.holders {
                if let Some(found) = holder_bodies.get(holder).copied() {
                    body = Some(found);
                    break;
                }
            }
            if body.is_none() {
                for target in loan.target.cells() {
                    if let Some(found) = cell_bodies.get(target).copied() {
                        body = Some(found);
                        break;
                    }
                }
            }
            if body.is_none() {
                if let Some(top) = top_body {
                    if origin_roles.contains_key(&(top, origin)) {
                        body = Some(top);
                    }
                }
            }

            let role = body
                .and_then(|body| {
                    origin_roles
                        .get(&(body, origin))
                        .and_then(|roles| roles.first().copied())
                })
                .or_else(|| {
                    // When no body-specific role is present, accept an origin
                    // that is unambiguous across the prepared program.
                    let mut matches = origin_roles
                        .iter()
                        .filter(|((_, raw), _)| *raw == origin)
                        .flat_map(|(_, roles)| roles.iter().copied());
                    match (matches.next(), matches.next()) {
                        (Some(role), None) => Some(role),
                        _ => None,
                    }
                })
                .or_else(|| {
                    if body.is_some() {
                        return None;
                    }
                    top_body
                        .and_then(|body| origin_roles.get(&(body, origin)))
                        .and_then(|roles| roles.first().copied())
                })
                .or_else(|| {
                    if body.is_some() {
                        return None;
                    }
                    origin_roles
                        .iter()
                        .filter(|((_, raw), _)| *raw == origin)
                        .flat_map(|(_, roles)| roles.iter().copied())
                        .next()
                });
            if let Some(role) = role {
                interpretation.map_loan(instance, role);
            }
        }

        let mapped: Vec<(CellId, SlotId)> = interpretation
            .cell_slots
            .iter()
            .map(|(cell, slot)| (*cell, *slot))
            .collect();
        for (cell, slot) in mapped {
            let slot = interpretation
                .member_holders
                .get(&cell)
                .copied()
                .unwrap_or(slot);
            if let Ok(RuntimeValue::Reference(reference)) = machine.storage().value(cell) {
                interpretation.map_holder(reference.holder, slot);
            }
            if let Ok(RuntimeValue::RowView(view)) = machine.storage().value(cell) {
                for dependency in &view.dependencies {
                    let (body, point) = dependency.site;
                    let Some(roles) = prepared.get(body).and_then(|b| b.shape.matrix_roles(point))
                    else {
                        continue;
                    };
                    let Some(role) = roles.domain_loans.first().copied() else {
                        continue;
                    };
                    interpretation.map_holder(dependency.holder, slot);
                    for loan in &dependency.loans {
                        interpretation.map_loan(*loan, role);
                        if let Some(crate::runtime::loans::Controller::Root(root)) =
                            machine.permissions().controller(*loan)
                        {
                            if let Some(storage) = interpretation.cell_storage(root) {
                                interpretation.loan_storage.insert(role, vec![storage]);
                            }
                        }
                    }
                }
            }
        }

        interpretation
    }

    fn projected_target(
        &self,
        machine: &Machine<'_>,
        prepared: &PreparedBodyShapeTable,
        instance: LoanInstanceId,
        cell: CellId,
    ) -> Option<ProjectedTarget> {
        let Some((id, point, LoanOutput::Borrow)) = machine.loans().get(instance)?.site else {
            return None;
        };
        let body = machine.program().body(id)?;
        let crate::mir::OperationKind::Borrow { source, .. } = body.operation_at(point)?.kind
        else {
            return None;
        };
        let indexed = matches!(
            body.place(source)?.projections.last(),
            Some(crate::mir::Projection::Index(_) | crate::mir::Projection::IndexCursor(_))
        );
        let slot = self.cell_slot(cell)?;
        let parent = match machine.permissions().controller(instance)? {
            Controller::Root(root) => {
                // A dynamic index into a local array uses its prepared family
                // role. Check that the concrete cell is a child of that array.
                if !indexed || root != cell {
                    return None;
                }
                let activation = machine
                    .loans()
                    .origin_layouts
                    .get(&instance)
                    .copied()
                    .unwrap_or(0);
                let shape = &prepared.activation(id, activation)?.shape;
                let element = shape.element_place(source)?;
                let (array, _) = shape.element_slot_index(slot)?;
                if element.index.is_some()
                    || element.base != array
                    || shape.place_slot(source)? != array
                {
                    return None;
                }
                let roles = shape.borrow_roles(point)?;
                return Some(ProjectedTarget {
                    slot: array,
                    storage: roles.storage.clone(),
                    allocation: roles.allocation,
                });
            }
            Controller::Parent(parent) => machine.loans().get(parent)?,
        };
        let shape = prepared
            .iter()
            .map(|(_, body)| body)
            .chain(prepared.activations.values().flatten())
            .map(|body| &body.shape)
            .find(|shape| shape.slot_footprint(slot).is_some())?;
        // Reborrowing an element through a slice uses the sequence role.
        // The slice footprint can omit the handle, even for a full slice.
        // Reborrowing a reference to the element itself keeps its address.
        let lender = shape
            .element_slot_index(slot)
            .map_or(slot, |(array, _)| array);
        let slot = if indexed
            || self
                .slot_root(lender)
                .is_some_and(|root| parent.target.contains(root))
        {
            lender
        } else {
            slot
        };
        Some(ProjectedTarget {
            slot,
            storage: shape.footprint(slot).to_vec(),
            allocation: shape.storage_allocation(*shape.footprint(lender).first()?)?,
        })
    }

    fn map_environment_fields(
        &mut self,
        storage: &Storage,
        shape: &ContextShape,
        prepared: &PreparedBodyShapeTable,
    ) {
        let mut captured_arrays = BTreeMap::new();
        for (&owner, slots) in shape.env_fields() {
            let Some(root) = self.slot_root(owner) else {
                if shape.element_summaries(owner).is_none()
                    && self
                        .field_absent
                        .get(&owner)
                        .is_some_and(|cell| storage.is_live(*cell))
                {
                    self.member_facts
                        .extend(slots.iter().copied().map(MustFact::vacant));
                }
                continue;
            };
            if !storage.is_live(root) {
                continue;
            }
            let value = match storage.value(slot_content(storage, root)) {
                Ok(RuntimeValue::Reference(reference)) if shape.env_parameter() == Some(owner) => {
                    storage.value(reference.target.cell)
                }
                value => value,
            };
            if let Some(paths) = shape
                .element_summaries(owner)
                .or_else(|| captured_arrays.get(&owner).copied())
            {
                for (path, &slot) in paths.keys().zip(slots) {
                    self.member_facts.extend(
                        shape
                            .footprint(slot)
                            .iter()
                            .copied()
                            .map(MustFact::valid_storage),
                    );
                    let Ok(RuntimeValue::Array(array)) = &value else {
                        continue;
                    };
                    let role = shape.footprint(slot).first().copied();
                    let inactive = self.map_members(storage, &array.elements, path, slot, role);
                    if inactive
                        && path
                            .iter()
                            .any(|s| matches!(s, MemberStep::Field(FieldStep::VariantPayload(..))))
                    {
                        self.member_facts.insert(MustFact::InactivePayload(slot));
                    }
                }
                continue;
            }
            let value = match value {
                Ok(RuntimeValue::Array(array)) if array.elements.len() == 1 => {
                    storage.value(array.elements[0])
                }
                other => other,
            };
            let Ok(RuntimeValue::Closure { body, fields, .. }) = value else {
                self.member_facts
                    .extend(slots.iter().copied().map(MustFact::vacant));
                continue;
            };
            for (index, (&slot, &cell)) in slots.iter().zip(fields).enumerate() {
                // An erased capture keeps only positional holders. The actual
                // closure body identifies the array member assigned to each.
                let declared = prepared.get(*body).and_then(|body| {
                    let layout = &body.shape;
                    let capture = layout.env_field_slot(layout.env_parameter()?, index as u32)?;
                    Some((layout, capture))
                });
                if let Some((layout, capture)) = declared {
                    if let Some(paths) = layout.element_summaries(capture) {
                        captured_arrays.insert(slot, paths);
                    }
                }
                if let Some(role) = shape.footprint(slot).first().copied() {
                    self.map_cell(cell, slot, role);
                    // Backing cells belong to this capture even when the
                    // callback sits in a field of another aggregate.
                    self.map_owned_cells(storage, cell, slot, Some(role));
                    if let (Some(entry), Some(allocation)) =
                        (storage.cell(cell), shape.storage_allocation(role))
                    {
                        self.map_allocation(entry.allocation, allocation);
                    }
                }
                // Captured fields have no direct local. Their owner becomes
                // known here, before any nested callback is visited.
                for field in shape.field_descendants(slot) {
                    let Some(path) = shape.field_path(field) else {
                        continue;
                    };
                    if let Some(paths) = declared.and_then(|(layout, capture)| {
                        layout.element_summaries(layout.field_slot(capture, &path.steps)?)
                    }) {
                        captured_arrays.insert(field, paths);
                    }
                    let role = shape.footprint(field).first().copied();
                    match resolve_field_cell(storage, cell, &path.steps) {
                        Ok(child) => self.map_runtime_field(storage, child, field, role, cell),
                        Err(missing) => self.map_missing_field(field, missing, role),
                    }
                }
                if capture_present(storage, cell) {
                    self.member_facts.insert(MustFact::CaptureReady(slot));
                }
            }
            // A shorter implementation does not use the reserved suffix.
            // A moved field still occupies an index and fails the check above.
            for &slot in slots.iter().skip(fields.len()) {
                self.member_facts.insert(MustFact::vacant(slot));
                self.member_facts
                    .extend(shape.value_slots(slot).map(MustFact::CaptureReady));
            }
        }
    }

    /// A wildcard holder denotes all matching fields. Only a different
    /// concrete variant can exclude a payload. A moved cell cannot do so.
    fn map_members(
        &mut self,
        storage: &Storage,
        elements: &[CellId],
        path: &[MemberStep],
        slot: SlotId,
        role: Option<StorageRoleId>,
    ) -> bool {
        let mut inactive = true;
        let unique = role.filter(|_| elements.len() == 1);
        for &cell in elements {
            // Visit every holder even after the first active member.
            inactive &= self.map_member(storage, cell, path, slot, unique);
        }
        inactive
    }

    fn map_member(
        &mut self,
        storage: &Storage,
        cell: CellId,
        path: &[MemberStep],
        slot: SlotId,
        unique: Option<StorageRoleId>,
    ) -> bool {
        match path {
            [] => {
                self.member_holders.insert(cell, slot);
                // Only a unique callback can supply a concrete environment
                // for the summary slot. A family can contain different bodies.
                if let Some(role) = unique {
                    if matches!(storage.value(cell), Ok(RuntimeValue::Closure { .. })) {
                        self.map_cell(cell, slot, role);
                    }
                }
                false
            }
            [MemberStep::Field(step), rest @ ..] => {
                match resolve_field_cell(storage, cell, std::slice::from_ref(step)) {
                    Ok(child) => self.map_member(storage, child, rest, slot, unique),
                    Err(missing) => missing.inactive,
                }
            }
            [MemberStep::Each, rest @ ..] => {
                let children = match storage.value(cell) {
                    Ok(RuntimeValue::Array(array)) => &array.elements,
                    Ok(RuntimeValue::Aggregate(aggregate)) => &aggregate.components,
                    _ => return false,
                };
                self.map_members(storage, children, rest, slot, unique)
            }
        }
    }

    fn map_frame_children(
        &mut self,
        storage: &Storage,
        shape: &crate::analysis::shape::ContextShape,
        locals: &[CellId],
        pending: &mut Vec<(BodyId, Vec<CellId>)>,
        seen_frames: &mut BTreeSet<CellId>,
    ) {
        let mut activation_roots: BTreeMap<SlotId, CellId> = BTreeMap::new();
        for (index, cell) in locals.iter().enumerate() {
            if *cell == CellId::from_u64(u64::MAX) {
                continue;
            }
            let Ok(raw) = u32::try_from(index) else {
                continue;
            };
            let Some(slot) = shape.direct_local_slot(LocalId::from_u32(raw)) else {
                continue;
            };
            activation_roots.insert(slot, *cell);
            let storage_role = shape.footprint(slot).first().copied();
            let allocation_role = storage_role.and_then(|role| shape.storage_allocation(role));
            self.map_footprint(storage, *cell, slot, storage_role, allocation_role);
        }

        for (field_slot, path) in shape.field_paths() {
            let Some(base_root) = activation_roots.get(&path.base).copied() else {
                continue;
            };
            if self.field_cells.contains_key(field_slot)
                || self.field_absent.contains_key(field_slot)
            {
                continue;
            }
            let storage_role = shape.footprint(*field_slot).first().copied();
            match resolve_field_cell(storage, base_root, &path.steps) {
                Ok(cell) => {
                    self.map_runtime_field(storage, cell, *field_slot, storage_role, base_root);
                    if let Some(allocation_role) =
                        storage_role.and_then(|role| shape.storage_allocation(role))
                    {
                        if let Some(allocation) = storage.cell(cell).map(|entry| entry.allocation) {
                            self.allocation_roles
                                .entry(allocation)
                                .or_insert(allocation_role);
                        }
                    }
                }
                Err(missing) => self.map_missing_field(*field_slot, missing, storage_role),
            }
        }

        let candidates = activation_roots.values().copied().chain(
            shape
                .field_paths()
                .keys()
                .filter_map(|slot| self.field_cells.get(slot).copied()),
        );
        for cell in candidates {
            if !storage.is_live(cell) {
                continue;
            }
            if let Ok(RuntimeValue::GeneratorFrame { body, locals, .. }) = storage.value(cell) {
                if seen_frames.insert(cell) {
                    pending.push((*body, locals.clone()));
                }
            }
        }
    }

    fn map_footprint(
        &mut self,
        storage: &Storage,
        root: CellId,
        slot: SlotId,
        storage_role: Option<StorageRoleId>,
        allocation_role: Option<AllocationRoleId>,
    ) {
        let mut cells: Vec<CellId> = storage.access_footprint(root).into_iter().collect();
        if cells.is_empty() {
            cells.push(root);
        }
        self.slot_roots.entry(slot).or_insert(root);
        for cell in cells {
            self.cell_slots.entry(cell).or_insert(slot);
            if let Some(role) = storage_role {
                self.cell_storage.entry(cell).or_insert(role);
            }
            if let Some(role) = allocation_role {
                if let Some(allocation) = storage.cell(cell).map(|entry| entry.allocation) {
                    self.allocation_roles.entry(allocation).or_insert(role);
                }
            }
        }
        if let Some(role) = allocation_role {
            if let Some(allocation) = storage.cell(root).map(|entry| entry.allocation) {
                self.allocation_roles.entry(allocation).or_insert(role);
            }
        }
    }
}

/// One observed concrete cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CellObservation {
    /// The prepared slot, when the cell was mapped.
    pub slot: Option<SlotId>,
    /// The prepared storage role, when the cell was mapped.
    pub storage: Option<StorageRoleId>,
    /// Whether the storage lifetime is active.
    pub live: bool,
    /// Whether the cell currently holds a value.
    pub present: bool,
    /// The registered root ownership occurrence, when present.
    pub owner: Option<ValueOccurrenceId>,
}

/// One observed concrete loan instance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoanObservation {
    /// The concrete non-reused instance identity.
    pub instance: LoanInstanceId,
    /// The prepared role, when the instance was mapped.
    pub role: Option<LoanRoleId>,
    /// The owning child for an implicit task environment grant.
    pub task_environment: Option<ActivationId>,
    /// The static creation origin.
    pub origin: LoanOriginId,
    /// Shared or exclusive authority.
    pub mode: RefMode,
    /// True while at least one holder remains.
    pub live: bool,
    /// Concrete holder occurrences.
    pub holders: BTreeSet<ValueOccurrenceId>,
    /// Holder slots resolved through the interpretation.
    pub holder_slots: BTreeSet<SlotId>,
    /// Concrete target cells.
    pub targets: BTreeSet<CellId>,
    /// Target slots resolved through the interpretation.
    pub target_slots: BTreeSet<SlotId>,
}

/// A complete concrete observation at one execution boundary.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PackageObservation {
    pub claimed: bool,
    pub payload_live: bool,
    pub handles: BTreeSet<CellId>,
    pub controllers: BTreeSet<CellId>,
}

/// Concrete permissions and protocol state at a MIR boundary.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ConcreteObservation {
    pub packages: BTreeMap<CellId, PackageObservation>,
    /// Each active or parked task and its current MIR location, if any.
    pub tasks: BTreeMap<
        ActivationId,
        (
            crate::runtime::machine::TaskState,
            Option<(BodyId, ProgramPoint)>,
        ),
    >,
    /// Possible facts derived from concrete state.
    pub may: MayObs,
    /// Guaranteed facts derived from concrete state.
    pub must: MustObs,
    /// Concrete labels used to select an abstract partition, in position order.
    pub labels: Vec<ObservationLabel>,
    /// Positions that describe a common tag across array elements.
    pub array_positions: BTreeSet<usize>,
    /// Observed cells keyed by concrete identity.
    pub cells: BTreeMap<CellId, CellObservation>,
    /// Observed loans keyed by concrete instance identity.
    pub loans: BTreeMap<LoanInstanceId, LoanObservation>,
    /// Number of live loans without a prepared role or a child environment.
    pub unmapped_loans: usize,
}

/// Observe a concrete machine state with automatic role interpretation.
pub fn observe(machine: &Machine<'_>, prepared: &PreparedBodyShapeTable) -> ConcreteObservation {
    let interpretation = RoleInterpretation::from_machine(machine, prepared);
    let mut observation = observe_with(machine, &interpretation, ObservationConfig::default());
    let mut slices = BTreeMap::<_, Vec<SlotId>>::new();
    for (&slot, &cell) in &interpretation.slot_roots {
        if let Ok(RuntimeValue::Reference(reference)) = machine.storage().value(cell) {
            if let Some(source) = &reference.source {
                let siblings = slices
                    .entry((reference.target.allocation, &source.cells))
                    .or_default();
                for &sibling in siblings.iter() {
                    observation
                        .must
                        .insert(MustFact::same_source(sibling, slot));
                }
                siblings.push(slot);
            }
        }
    }
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (slot, cell) in &interpretation.slot_roots {
        let (domain, rows, members) = match machine.storage().value(*cell) {
            Ok(RuntimeValue::Matrix(m)) => (m.source, m.rows, None),
            Ok(RuntimeValue::RowView(v)) => (v.source, v.source_rows, v.indices().ok()),
            _ => continue,
        };
        let Some((body, point)) = machine.domains().get(domain).and_then(|d| d.site) else {
            continue;
        };
        let Some(port) = prepared
            .get(body)
            .and_then(|b| b.shape.matrix_roles(point))
            .map(|r| r.domain_port)
        else {
            continue;
        };
        observation.must.insert(MustFact::belongs_to(*slot, port));
        let role = prepared.iter().find_map(|(_, b)| b.shape.group_role(*slot));
        groups
            .entry((domain, port, rows))
            .or_default()
            .push((*slot, role, members));
    }
    for ((_, port, rows), positions) in groups {
        let mut mask = GroupMask::empty();
        let mut covered = BTreeSet::new();
        let has_views = positions.iter().any(|(_, _, members)| members.is_some());
        let mut disjoint = true;
        for (i, (slot, role, members)) in positions.iter().enumerate() {
            for (other, _, _) in &positions[..i] {
                observation
                    .must
                    .insert(MustFact::same_source(*slot, *other));
            }
            if let Some(role) = role {
                if members.is_some() || !has_views {
                    let _ = mask.insert(role.raw());
                }
            }
            if let Some(members) = members {
                for row in members {
                    disjoint &= *row < rows && covered.insert(*row);
                }
            }
        }
        if !mask.is_empty() && (!has_views || (disjoint && covered.len() as u64 == rows)) {
            observation.must.insert(MustFact::covers(port, mask));
        }
    }
    observation
}

/// Observe a concrete machine state using an explicit interpretation.
pub fn observe_with(
    machine: &Machine<'_>,
    interpretation: &RoleInterpretation,
    config: ObservationConfig,
) -> ConcreteObservation {
    let mut observation = observe_parts(
        machine.storage(),
        machine.loans(),
        machine.permissions(),
        interpretation,
        config,
    );
    observation.tasks = machine
        .tasks()
        .map(|(id, state, stack)| (id, (state, stack.last().map(|a| (a.body, a.point)))))
        .collect();
    for (&cell, &slot) in &interpretation.cell_slots {
        use crate::analysis::facts::CompletionObligation;
        let slot = interpretation
            .member_holders
            .get(&cell)
            .copied()
            .unwrap_or(slot);
        let obligation = match machine.storage().value(cell) {
            Ok(RuntimeValue::Claim(_)) => CompletionObligation::Publish,
            Ok(RuntimeValue::Task(task)) => {
                let Some((body, point)) = machine.spawn_site(*task) else {
                    continue;
                };
                CompletionObligation::Join(body, point)
            }
            Ok(RuntimeValue::TaskGroup(group)) => {
                let Some((body, point)) = machine.task_group_site(*group) else {
                    continue;
                };
                for (owner, site) in machine.enrolled_sites(*group) {
                    observation
                        .must
                        .insert(MustFact::Enrolled(slot, owner, site));
                }
                CompletionObligation::Drain(body, point)
            }
            _ => continue,
        };
        observation
            .may
            .insert(MayFact::Outstanding(slot, obligation));
    }
    observation
}

/// Observe concrete storage, loans, and permissions directly.
///
/// This is the small test entry point used when no executable program is
/// needed. It uses only the supplied concrete stores and interpretation.
pub fn observe_parts(
    storage: &Storage,
    loans: &LoanStore,
    permissions: &PermissionStore,
    interpretation: &RoleInterpretation,
    config: ObservationConfig,
) -> ConcreteObservation {
    let mut observation = ConcreteObservation {
        labels: interpretation.labels().to_vec(),
        array_positions: interpretation.array_positions.clone(),
        ..ConcreteObservation::default()
    };
    if let Some((target, role)) = interpretation.byte_pool {
        // Once materialized the ordinary storage walk checks the actual cell.
        if interpretation.slot_root(target).is_none() {
            observation.must.insert(MustFact::valid_storage(role));
            observation.must.insert(MustFact::full(target));
            observation.must.insert(MustFact::can_read(target));
        }
    }
    for (cell, _) in storage.iter_cells() {
        let (group, controller) = match storage.value(cell) {
            Ok(RuntimeValue::Shared(group)) => (group, false),
            Ok(RuntimeValue::Claim(group)) => (group, true),
            _ => continue,
        };
        let payload = group.storage.payload;
        let entry = observation
            .packages
            .entry(payload)
            .or_insert_with(|| PackageObservation {
                claimed: group.is_claimed(),
                payload_live: storage.is_live(payload),
                ..PackageObservation::default()
            });
        if controller {
            entry.controllers.insert(cell);
        } else {
            entry.handles.insert(cell);
        }
    }
    for &fact in &interpretation.member_facts {
        observation.must.insert(fact);
    }

    let mut cells_by_slot: BTreeMap<SlotId, Vec<CellId>> = BTreeMap::new();
    for (cell, slot) in interpretation.cell_slots.iter() {
        cells_by_slot.entry(*slot).or_default().push(*cell);
    }

    for (slot, cells) in &cells_by_slot {
        for cell in cells {
            let Some(entry) = storage.cell(*cell) else {
                continue;
            };
            let live = storage.is_live(*cell);
            observation.cells.insert(
                *cell,
                CellObservation {
                    slot: interpretation.cell_slot(*cell),
                    storage: interpretation.cell_storage(*cell),
                    live,
                    present: entry.is_present(),
                    owner: permissions.owner(*cell),
                },
            );
            if live {
                if let Some(role) = interpretation.cell_storage(*cell) {
                    observation.must.insert(MustFact::valid_storage(role));
                }
            }
        }

        let root = interpretation
            .slot_root(*slot)
            .or_else(|| cells.first().copied());
        if let Some(root) = root {
            let content = slot_content(storage, root);
            let live = storage.is_live(content);
            if let Ok(RuntimeValue::Bool(value)) = storage.value(root) {
                observation.must.insert(MustFact::BoolValue(*slot, *value));
            }
            if let Ok(RuntimeValue::Array(array)) = storage.value(root) {
                if array.elements.is_empty() {
                    observation.must.insert(MustFact::EmptyArray(*slot));
                }
                observation
                    .must
                    .insert(MustFact::AppendPosition(*slot, array.elements.len() as u64));
            }
            let present = storage.value(content).is_ok();
            let (can_read, can_write) =
                derive_slot_access(storage, loans, root, *slot, interpretation);
            if can_read {
                observation.must.insert(MustFact::can_read(*slot));
            }
            if can_write {
                observation.must.insert(MustFact::can_write(*slot));
            }
            if live && can_write {
                let controls_environment = match storage.value(root) {
                    Ok(RuntimeValue::Closure { .. }) => true,
                    Ok(RuntimeValue::Reference(reference))
                        if reference.mode == RefMode::Exclusive =>
                    {
                        matches!(
                            storage.value(reference.target.cell),
                            Ok(RuntimeValue::Closure { .. })
                        )
                    }
                    _ => false,
                };
                if controls_environment {
                    observation.must.insert(MustFact::controls_package(*slot));
                }
            }
            // Field slots project through `FieldFull`/`FieldVacant`; their
            // concrete cell is still a child of the base aggregate and must
            // not be re-reported as a whole slot.
            let is_field_slot = interpretation.field_cells.contains_key(slot)
                || interpretation.field_absent.contains_key(slot);
            let children_present = slot_children_present(storage, interpretation, root);
            let owned_box = content != root && (!present || children_present);
            let owned_array =
                !is_field_slot && matches!(storage.value(root), Ok(RuntimeValue::Array(_)));
            if live && (owned_box || owned_array) {
                observation.must.insert(MustFact::owns(*slot));
            }
            if live && owned_box && !present {
                if let Some(cell) = storage.cell(content) {
                    observation
                        .must
                        .insert(MustFact::VacantPayload(*slot, cell.ty));
                }
            }
            if !is_field_slot && live && present && children_present {
                observation.must.insert(MustFact::full(*slot));
                observation.must.insert(MustFact::owns(*slot));
                if config.initialization {
                    observation.may.insert(MayFact::initialization(
                        *slot,
                        crate::analysis::facts::InitAlternative::Full,
                    ));
                }
                if config.cardinality {
                    observation.may.insert(MayFact::cardinality(
                        *slot,
                        crate::analysis::facts::CardinalityClass::One,
                    ));
                }
            } else if !is_field_slot && live && !present {
                observation.must.insert(MustFact::vacant(*slot));
                if config.initialization {
                    observation.may.insert(MayFact::initialization(
                        *slot,
                        crate::analysis::facts::InitAlternative::Vacant,
                    ));
                }
            }
            if let Some(CellState::Present(RuntimeValue::GeneratorFrame {
                completed: true, ..
            })) = storage.cell(root).map(|entry| &entry.state)
            {
                observation.must.insert(MustFact::frame_completed(*slot));
            }
        }
    }

    for (slot, cell) in interpretation.field_cells.iter() {
        let Some(entry) = storage.cell(*cell) else {
            continue;
        };
        let live = storage.is_live(*cell);
        let present = entry.is_present();
        let storage_role = interpretation.field_storage(*slot);
        observation.cells.insert(
            *cell,
            CellObservation {
                slot: Some(*slot),
                storage: storage_role,
                live,
                present,
                owner: permissions.owner(*cell),
            },
        );
        let base_live = interpretation
            .field_base(*slot)
            .map(|base| storage.is_live(base))
            .unwrap_or(false);
        if live || base_live {
            if let Some(role) = storage_role {
                observation.must.insert(MustFact::valid_storage(role));
            }
        }
        let (can_read, can_write) =
            derive_slot_access(storage, loans, *cell, *slot, interpretation);
        if can_read {
            observation.must.insert(MustFact::can_read(*slot));
        }
        if can_write {
            observation.must.insert(MustFact::can_write(*slot));
        }
        let content = slot_content(storage, *cell);
        if !storage.is_live(content) {
            continue;
        }
        if storage.value(content).is_ok() {
            observation.must.insert(MustFact::field_full(*slot));
            if config.initialization {
                observation.may.insert(MayFact::field_initialization(
                    *slot,
                    crate::analysis::facts::InitAlternative::Full,
                ));
            }
        } else {
            observation.must.insert(MustFact::field_vacant(*slot));
            if config.initialization {
                observation.may.insert(MayFact::field_initialization(
                    *slot,
                    crate::analysis::facts::InitAlternative::Vacant,
                ));
            }
        }
    }

    for (slot, base_root) in interpretation.field_absent.iter() {
        if !storage.is_live(*base_root) {
            continue;
        }
        if let Some(role) = interpretation.field_storage(*slot) {
            observation.must.insert(MustFact::valid_storage(role));
        }
        let parent_present = storage
            .cell(*base_root)
            .map(|entry| entry.is_present())
            .unwrap_or(false);
        if !parent_present {
            observation.must.insert(MustFact::field_vacant(*slot));
            if config.initialization {
                observation.may.insert(MayFact::field_initialization(
                    *slot,
                    crate::analysis::facts::InitAlternative::Vacant,
                ));
            }
        }
    }

    let slot_roots: Vec<(SlotId, CellId)> = cells_by_slot
        .iter()
        .filter_map(|(slot, cells)| {
            interpretation
                .slot_root(*slot)
                .or_else(|| cells.first().copied())
                .map(|cell| (*slot, cell))
        })
        .collect();
    for (index, (left, left_root)) in slot_roots.iter().enumerate() {
        for (right, right_root) in slot_roots.iter().skip(index + 1) {
            if left_root != right_root {
                observation.must.insert(MustFact::separate(*left, *right));
            }
        }
    }

    for (instance, loan) in loans.iter() {
        let role = interpretation.loan_role(instance);
        let holder_slots: BTreeSet<SlotId> = loan
            .holders
            .iter()
            .filter_map(|holder| interpretation.holder_slot(*holder))
            .collect();
        // A split borrows a range of the original sequence. Its concrete
        // element footprint is retained below, while the prepared loan
        // target and storage roles name the source sequence.
        let mut source = instance;
        while loans.get(source).is_some_and(|parent| {
            matches!(
                parent.site,
                Some((
                    _,
                    _,
                    crate::runtime::loans::LoanOutput::SplitPrefix
                        | crate::runtime::loans::LoanOutput::SplitSuffix
                ))
            )
        }) {
            let Some(crate::runtime::loans::Controller::Parent(parent)) =
                permissions.controller(source)
            else {
                break;
            };
            source = parent;
        }
        let source_role = interpretation.loan_role(source);
        let projected = interpretation.projected_targets.get(&source);
        let root_slot =
            projected
                .map(|target| target.slot)
                .or_else(|| match permissions.controller(source) {
                    Some(Controller::Root(cell)) => interpretation.cell_slot(cell),
                    _ => None,
                });
        let target_slots: BTreeSet<SlotId> = root_slot
            .map(|root| BTreeSet::from([root]))
            .unwrap_or_else(|| {
                loan.target
                    .cells()
                    .iter()
                    .filter_map(|cell| interpretation.cell_slot(*cell))
                    .collect()
            });
        let task_environment = interpretation.task_environments.get(&instance).copied();
        if role.is_none() && task_environment.is_none() && loan.is_live() {
            observation.unmapped_loans = observation.unmapped_loans.saturating_add(1);
        }
        observation.loans.insert(
            instance,
            LoanObservation {
                instance,
                role,
                task_environment,
                origin: loan.origin,
                mode: loan.mode,
                live: loan.is_live(),
                holders: loan.holders.clone(),
                holder_slots: holder_slots.clone(),
                targets: loan.target.cells().clone(),
                target_slots: target_slots.clone(),
            },
        );

        let Some(role) = role else {
            continue;
        };
        if !loan.is_live() {
            continue;
        }
        observation.may.insert(MayFact::live_loan(role));
        let view_root = target_slots.first().filter(|&&slot| {
            if target_slots.len() != 1 {
                return false;
            }
            match interpretation
                .slot_root(slot)
                .and_then(|cell| storage.value(cell).ok())
            {
                Some(RuntimeValue::Array(_)) => true,
                Some(RuntimeValue::Aggregate(value)) => matches!(
                    value.shape,
                    crate::runtime::value::AggregateShape::InlineArray { .. }
                ),
                _ => false,
            }
        });
        for holder in holder_slots {
            observation.may.insert(MayFact::held_by(role, holder));
            if let Some(&target) = view_root {
                observation.must.insert(MustFact::ViewRoot(holder, target));
            }
        }
        for target in target_slots {
            observation.may.insert(MayFact::targets(role, target));
        }
        for parent in &loan.parents {
            if let Some(parent) = loans
                .get(*parent)
                .filter(|parent| parent.is_live())
                .and_then(|_| interpretation.loan_role(*parent))
            {
                observation.may.insert(MayFact::parent(role, parent));
            }
        }
        let storages = projected
            .map(|target| target.storage.as_slice())
            .or_else(|| source_role.and_then(|r| interpretation.loan_storage(r)));
        if let Some(storages) = storages {
            for storage in storages {
                observation
                    .may
                    .insert(MayFact::needs_address(role, *storage));
            }
        } else {
            for cell in &loan.address_requirements {
                if let Some(storage) = interpretation.cell_storage(*cell) {
                    observation
                        .may
                        .insert(MayFact::needs_address(role, storage));
                }
            }
        }
        let allocation = projected
            .map(|target| target.allocation)
            .or_else(|| source_role.and_then(|r| interpretation.loan_allocation(r)));
        if let Some(allocation) = allocation {
            observation
                .may
                .insert(MayFact::needs_lifetime(role, allocation));
        } else {
            for allocation in loan.lifetime_requirements.iter() {
                if let Some(allocation) = interpretation.allocation_role(*allocation) {
                    observation
                        .may
                        .insert(MayFact::needs_lifetime(role, allocation));
                }
            }
        }
    }

    observation
}

/// A box and its payload share a prepared slot. The handle can remain owned
/// while the innermost payload is vacant. Keep the physical cells distinct.
fn slot_content(storage: &Storage, mut cell: CellId) -> CellId {
    while let Ok(RuntimeValue::Box(handle)) = storage.value(cell) {
        cell = handle.payload;
    }
    cell
}

/// Check every concrete field, including array elements without a static index.
/// A nested callback owns separate captures. Calling it can consume one of
/// them without moving the callback itself.
fn capture_present(storage: &Storage, cell: CellId) -> bool {
    let mut pending = vec![cell];
    while let Some(cell) = pending.pop() {
        match storage.value(slot_content(storage, cell)) {
            Ok(RuntimeValue::Aggregate(value)) => pending.extend(&value.components),
            Ok(RuntimeValue::Array(value)) => pending.extend(&value.elements),
            Ok(_) => {}
            Err(_) => return false,
        }
    }
    true
}

/// Whether every prepared child cell concretely modelled below `root` is
/// present and live. A partially moved aggregate is still a present aggregate
/// value, but it is no longer a whole-slot `Full`/`Owns` value.
fn slot_children_present(
    storage: &Storage,
    interpretation: &RoleInterpretation,
    root: CellId,
) -> bool {
    for (field_slot, cell) in interpretation.field_cells.iter() {
        if interpretation.field_base(*field_slot) != Some(root) || *cell == root {
            continue;
        }
        if storage.value(slot_content(storage, *cell)).is_err() {
            return false;
        }
    }
    true
}

fn derive_slot_access(
    storage: &Storage,
    loans: &LoanStore,
    root: CellId,
    slot: SlotId,
    interpretation: &RoleInterpretation,
) -> (bool, bool) {
    let Some(entry) = storage.cell(root) else {
        return (false, false);
    };
    let live = storage.is_live(root);
    let present = entry.is_present();
    // Read authority exists only while a value is available. Write authority
    // comes from the binding and from the concrete owned value, so it survives
    // the storage-live prologue. Live loans then suspend the relevant direct
    // access: an exclusive loan suspends both reads and writes, while a shared
    // loan suspends only writes.
    let mut can_read = storage.value(slot_content(storage, root)).is_ok();
    let mut can_write = interpretation.slot_writable(slot) || (live && present);
    let footprint = storage.access_footprint(root);
    for (_, loan) in loans.iter() {
        // Runtime access checks include retained parents until their last
        // child ends, even when the parent's own holder has been consumed.
        // Resolve targets through the prepared roles first. A field or element
        // loan suspends the exact prepared child, not every concrete cell that
        // shares the parent allocation. An element loan additionally suspends
        // the whole-family base because element mutation is a base operation.
        let mut resolved = false;
        let mut targeted = false;
        for cell in loan.target.cells() {
            let Some(target) = interpretation.cell_slot(*cell) else {
                continue;
            };
            resolved = true;
            if target == slot
                || interpretation
                    .element_child_slots(slot)
                    .is_some_and(|children| children.contains(&target))
            {
                targeted = true;
                break;
            }
        }
        if !resolved {
            targeted = loan
                .target
                .cells()
                .iter()
                .any(|cell| footprint.contains(cell));
        }
        if !targeted {
            continue;
        }
        match loan.mode {
            RefMode::Exclusive => {
                can_read = false;
                can_write = false;
            }
            RefMode::Shared => {
                can_write = false;
            }
        }
    }
    (can_read, can_write)
}

fn arrays_empty_at(storage: &Storage, root: CellId, path: &[MemberStep]) -> bool {
    // A consuming cursor leaves a hole. Only remaining values can
    // contradict a guarantee about the elements of the array.
    if storage.cell(root).is_some_and(|cell| !cell.is_present()) {
        return true;
    }
    match path {
        [] => {
            matches!(storage.value(root), Ok(RuntimeValue::Array(array)) if array.elements.is_empty())
        }
        [MemberStep::Field(step), tail @ ..] => {
            match resolve_field_cell(storage, root, std::slice::from_ref(step)) {
                Ok(child) => arrays_empty_at(storage, child, tail),
                Err(missing) => missing.inactive,
            }
        }
        [MemberStep::Each, tail @ ..] => {
            let children = match storage.value(root) {
                Ok(RuntimeValue::Array(array)) => &array.elements,
                Ok(RuntimeValue::Aggregate(aggregate)) => &aggregate.components,
                _ => return false,
            };
            children
                .iter()
                .all(|&child| arrays_empty_at(storage, child, tail))
        }
    }
}

/// A prepared element family has one tag exactly when all its members agree.
fn uniform_variant(storage: &Storage, cells: &[CellId]) -> Option<crate::ids::VariantId> {
    let tag = |&cell| match storage.value(cell) {
        Ok(RuntimeValue::Aggregate(aggregate)) => aggregate.shape.variant(),
        _ => None,
    };
    let (first, rest) = cells.split_first()?;
    let first = tag(first)?;
    rest.iter()
        .all(|cell| tag(cell) == Some(first))
        .then_some(first)
}

struct MissingField {
    parent: CellId,
    inactive: bool,
}

/// On a missing child, distinguish a mismatched tag from a vacant parent.
fn resolve_field_cell(
    storage: &Storage,
    root: CellId,
    steps: &[FieldStep],
) -> Result<CellId, MissingField> {
    let mut current = root;
    for step in steps {
        current = slot_content(storage, current);
        let missing = |inactive| MissingField {
            parent: current,
            inactive,
        };
        let value = storage.value(current).map_err(|_| missing(false))?;
        let child = match step {
            FieldStep::Field(field) => match value {
                RuntimeValue::Aggregate(aggregate) => aggregate
                    .shape
                    .record_field_index(*field)
                    .and_then(|position| aggregate.components.get(position)),
                _ => None,
            },
            FieldStep::Tuple(position) => match value {
                RuntimeValue::Aggregate(aggregate) => aggregate.components.get(*position as usize),
                RuntimeValue::Closure { fields, .. } => fields.get(*position as usize),
                _ => None,
            },
            FieldStep::VariantPayload(variant, position) => match value {
                RuntimeValue::Aggregate(aggregate) => match aggregate.shape.variant() {
                    Some(actual) if actual != *variant => return Err(missing(true)),
                    Some(_) => aggregate.components.get(*position as usize),
                    None => None,
                },
                _ => None,
            },
            FieldStep::Element(index) => match value {
                RuntimeValue::Aggregate(aggregate) => aggregate.components.get(*index as usize),
                RuntimeValue::Array(array) => array.elements.get(*index as usize),
                _ => None,
            },
        };
        current = *child.ok_or_else(|| missing(false))?;
    }
    Ok(current)
}

fn runtime_origin(point: ProgramPoint) -> u64 {
    let block = point.block.index() as u32;
    LoanOriginId::from_u32(block.wrapping_mul(1_000_003) ^ point.operation).raw_u64()
}
