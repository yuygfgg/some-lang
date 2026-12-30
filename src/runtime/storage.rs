//! Concrete cells, allocations, and value storage.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ids::{AllocationId, CellId, IdCounter, TypeId};

use super::error::{ExecutionLimit, RuntimeError, RuntimeErrorKind};
use super::value::{AggregateShape, AggregateValue, ObservedValue, RuntimeValue};

/// Whether a cell currently holds a value.
#[derive(Debug)]
pub enum CellState {
    /// Storage is live but holds no value (never initialized or moved out).
    Vacant,
    /// Storage holds one affine runtime value.
    Present(RuntimeValue),
}

/// One concrete storage cell.
#[derive(Debug)]
pub struct Cell {
    /// The allocation containing this cell.
    pub allocation: AllocationId,
    /// The declared type of the cell.
    pub ty: TypeId,
    /// The current value state.
    pub state: CellState,
}

impl Cell {
    /// True when the cell currently holds a value.
    pub const fn is_present(&self) -> bool {
        matches!(self.state, CellState::Present(_))
    }
}

/// Why an allocation exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AllocationKind {
    /// Root local storage for one activation.
    Local,
    /// Inline component storage within another allocation.
    Inline,
    /// A separately allocated Box payload.
    BoxPayload,
    /// An in-place shared capability package.
    SharedPayload,
    /// A separately allocated array backing store.
    ArrayBacking,
    /// A dense row-major matrix backing store.
    Matrix,
    /// A temporary row-membership index table.
    IndexTable,
    /// A generator frame's persistent local storage.
    Frame,
}

/// One concrete allocation lifetime.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Allocation {
    /// The allocation identity.
    pub id: AllocationId,
    /// The allocation category.
    pub kind: AllocationKind,
    /// True until the allocation is released.
    pub live: bool,
    /// An optional owner cell in another allocation.
    pub owner: Option<CellId>,
}

/// Deterministic concrete storage.
#[derive(Debug)]
pub struct Storage {
    cells: BTreeMap<CellId, Cell>,
    allocations: BTreeMap<AllocationId, Allocation>,
    allocation_cells: BTreeMap<AllocationId, BTreeSet<CellId>>,
    /// A backing store can outlive its original handle. Empty views need
    /// a stable address even when the backing store has no elements.
    array_descriptors: BTreeMap<AllocationId, CellId>,
    dead: BTreeSet<CellId>,
    next_cell: IdCounter<CellId>,
    next_allocation: IdCounter<AllocationId>,
    allocated_cell_count: u64,
    pub(super) max_cells: u64,
    /// Upper bound on cell records still held by allocations, including
    /// vacant slots and old array backings during relocation.
    pub(crate) max_retained_cells: usize,
    /// Repeated whole-array borrows share the exact reachable cells.
    array_regions: BTreeMap<CellId, AccessRegion>,
    /// Reverse membership identifies the cached arrays affected by a write.
    array_roots: BTreeMap<CellId, BTreeSet<CellId>>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct AccessRegion {
    pub cells: Arc<BTreeSet<CellId>>,
    pub allocations: Arc<BTreeSet<AllocationId>>,
}

impl Storage {
    /// Create empty storage.
    pub fn new() -> Self {
        Self {
            cells: BTreeMap::new(),
            allocations: BTreeMap::new(),
            allocation_cells: BTreeMap::new(),
            array_descriptors: BTreeMap::new(),
            dead: BTreeSet::new(),
            next_cell: IdCounter::new(),
            next_allocation: IdCounter::new(),
            allocated_cell_count: 0,
            max_cells: u64::MAX,
            max_retained_cells: usize::MAX,
            array_regions: BTreeMap::new(),
            array_roots: BTreeMap::new(),
        }
    }

    /// Create a fresh allocation.
    pub fn allocate_allocation(
        &mut self,
        kind: AllocationKind,
        owner: Option<CellId>,
    ) -> Result<AllocationId, RuntimeError> {
        let id = self.next_allocation.alloc().map_err(|error| {
            RuntimeError::new(RuntimeErrorKind::ResourceLimit, error.to_string())
        })?;
        self.allocations.insert(
            id,
            Allocation {
                id,
                kind,
                live: true,
                owner,
            },
        );
        Ok(id)
    }

    /// Allocate a root local cell in a fresh local allocation.
    pub fn allocate_root(&mut self, ty: TypeId) -> Result<CellId, RuntimeError> {
        let allocation = self.allocate_allocation(AllocationKind::Local, None)?;
        self.allocate_cell(allocation, ty, false)
    }

    /// Check bulk requests before reserving space. Checking individual cells
    /// as well covers nested values and allocations within a single MIR step.
    pub(super) fn check_cell_capacity(&self, additional: usize) -> Result<(), RuntimeError> {
        let limit = if additional as u64 > self.max_cells.saturating_sub(self.allocated_cell_count)
        {
            ExecutionLimit::Cells
        } else if additional > self.max_retained_cells.saturating_sub(self.cells.len()) {
            ExecutionLimit::RetainedCells
        } else {
            return Ok(());
        };
        Err(RuntimeError::new(
            RuntimeErrorKind::Limit(limit),
            limit.message(),
        ))
    }

    /// Allocate a cell in an existing allocation.
    pub fn allocate_cell(
        &mut self,
        allocation: AllocationId,
        ty: TypeId,
        live: bool,
    ) -> Result<CellId, RuntimeError> {
        self.check_cell_capacity(1)?;
        if !self
            .allocations
            .get(&allocation)
            .map(|value| value.live)
            .unwrap_or(false)
        {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                format!("allocation {allocation} is not live"),
            ));
        }
        let cell = self.next_cell.alloc().map_err(|error| {
            RuntimeError::new(RuntimeErrorKind::ResourceLimit, error.to_string())
        })?;
        if !live {
            self.dead.insert(cell);
        }
        self.cells.insert(
            cell,
            Cell {
                allocation,
                ty,
                state: CellState::Vacant,
            },
        );
        self.allocation_cells
            .entry(allocation)
            .or_default()
            .insert(cell);
        self.allocated_cell_count += 1;
        Ok(cell)
    }

    /// Resolve a cell.
    pub fn cell(&self, cell: CellId) -> Option<&Cell> {
        self.cells.get(&cell)
    }

    /// Resolve an allocation.
    pub fn allocation(&self, allocation: AllocationId) -> Option<&Allocation> {
        self.allocations.get(&allocation)
    }

    pub(super) fn array_descriptor(&self, allocation: AllocationId) -> Option<CellId> {
        self.array_descriptors.get(&allocation).copied()
    }

    /// Reserve one address per backing store. No element value lives here.
    pub(super) fn ensure_array_descriptor(
        &mut self,
        allocation: AllocationId,
        element: TypeId,
    ) -> Result<CellId, RuntimeError> {
        if let Some(descriptor) = self.array_descriptor(allocation) {
            return Ok(descriptor);
        }
        let descriptor = self.allocate_cell(allocation, element, true)?;
        self.array_descriptors.insert(allocation, descriptor);
        Ok(descriptor)
    }

    /// True when the cell exists and its storage lifetime is active.
    pub fn is_live(&self, cell: CellId) -> bool {
        self.cells.contains_key(&cell) && !self.dead.contains(&cell)
    }

    /// True when the cell existed but its storage lifetime ended.
    pub fn is_dead(&self, cell: CellId) -> bool {
        u128::from(cell.raw_u64()) < self.next_cell.next_raw() && !self.is_live(cell)
    }

    /// True when the allocation exists and has not been released.
    pub fn allocation_is_live(&self, allocation: AllocationId) -> bool {
        self.allocations
            .get(&allocation)
            .map(|value| value.live)
            .unwrap_or(false)
    }

    /// Begin a cell's storage lifetime.
    pub fn mark_live(&mut self, cell: CellId) -> Result<(), RuntimeError> {
        if !self.cells.contains_key(&cell) {
            return Err(RuntimeError::new(
                RuntimeErrorKind::InvalidIdentity,
                format!("cell {cell} was not allocated"),
            ));
        }
        self.dead.remove(&cell);
        Ok(())
    }

    /// End a cell's storage lifetime. The cell record is retained so stale
    /// references can be diagnosed rather than becoming unknown identities.
    pub fn mark_dead(&mut self, cell: CellId) {
        self.invalidate_regions(cell);
        if let Some(entry) = self.cells.get_mut(&cell) {
            entry.state = CellState::Vacant;
        }
        self.dead.insert(cell);
    }

    /// Release a component that its owning value can no longer reach.
    pub(crate) fn release_cell(&mut self, cell: CellId) {
        self.invalidate_regions(cell);
        if let Some(entry) = self.cells.remove(&cell) {
            if let Some(cells) = self.allocation_cells.get_mut(&entry.allocation) {
                cells.remove(&cell);
            }
            self.dead.remove(&cell);
        }
    }

    /// Release one allocation. Every cell in it becomes dead storage.
    pub fn release_allocation(&mut self, allocation: AllocationId) {
        self.array_descriptors.remove(&allocation);
        if let Some(cells) = self.allocation_cells.remove(&allocation) {
            for cell in cells {
                self.invalidate_regions(cell);
                self.cells.remove(&cell);
                self.dead.remove(&cell);
            }
        }
        self.allocations.remove(&allocation);
    }

    /// Mutably borrow a live present value.
    pub fn value_mut(
        &mut self,
        cell: CellId,
    ) -> Result<&mut RuntimeValue, super::error::ResourceError> {
        self.invalidate_regions(cell);
        self.present_value_mut(cell)
    }

    fn present_value_mut(
        &mut self,
        cell: CellId,
    ) -> Result<&mut RuntimeValue, super::error::ResourceError> {
        if !self.is_live(cell) {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::StaleReference,
                format!("cell {cell} is not live"),
            ));
        }
        let Some(entry) = self.cells.get_mut(&cell) else {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            ));
        };
        match &mut entry.state {
            CellState::Present(value) => Ok(value),
            CellState::Vacant => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::UseAfterMove,
                format!("cell {cell} holds no value"),
            )),
        }
    }

    /// Read a live present value.
    pub fn value(&self, cell: CellId) -> Result<&RuntimeValue, super::error::ResourceError> {
        match self.cells.get(&cell) {
            None => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            )),
            Some(_) if self.dead.contains(&cell) => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::StaleReference,
                format!("cell {cell} is no longer live"),
            )),
            Some(Cell {
                state: CellState::Vacant,
                ..
            }) => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::UseAfterMove,
                format!("cell {cell} is vacant"),
            )),
            Some(Cell {
                state: CellState::Present(value),
                ..
            }) => Ok(value),
        }
    }

    /// Take a live present value, leaving the cell live and vacant.
    pub fn take(&mut self, cell: CellId) -> Result<RuntimeValue, super::error::ResourceError> {
        self.invalidate_regions(cell);
        if !self.is_live(cell) {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::UseAfterMove,
                format!("cell {cell} is not live"),
            ));
        }
        let Some(entry) = self.cells.get_mut(&cell) else {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            ));
        };
        match std::mem::replace(&mut entry.state, CellState::Vacant) {
            CellState::Present(value) => Ok(value),
            CellState::Vacant => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::UseAfterMove,
                format!("cell {cell} holds no value"),
            )),
        }
    }

    /// Install a value into a live vacant cell.
    pub fn put(
        &mut self,
        cell: CellId,
        value: RuntimeValue,
    ) -> Result<(), super::error::ResourceError> {
        self.invalidate_regions(cell);
        if !self.is_live(cell) {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::StaleReference,
                format!("cell {cell} is not live"),
            ));
        }
        let Some(entry) = self.cells.get_mut(&cell) else {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            ));
        };
        match entry.state {
            CellState::Present(_) => Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::DestinationOccupied,
                format!("cell {cell} already holds a value"),
            )),
            CellState::Vacant => {
                entry.state = CellState::Present(value);
                Ok(())
            }
        }
    }

    /// Replace the value in a live cell, returning the old value.
    pub fn replace(
        &mut self,
        cell: CellId,
        value: RuntimeValue,
    ) -> Result<Option<RuntimeValue>, super::error::ResourceError> {
        self.invalidate_regions(cell);
        if !self.is_live(cell) {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::StaleReference,
                format!("cell {cell} is not live"),
            ));
        }
        let Some(entry) = self.cells.get_mut(&cell) else {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                format!("cell {cell} does not exist"),
            ));
        };
        Ok(
            match std::mem::replace(&mut entry.state, CellState::Present(value)) {
                CellState::Present(old) => Some(old),
                CellState::Vacant => None,
            },
        )
    }

    /// Clear a cell's value without ending its storage lifetime.
    pub fn clear(&mut self, cell: CellId) -> Option<RuntimeValue> {
        self.invalidate_regions(cell);
        let entry = self.cells.get_mut(&cell)?;
        match std::mem::replace(&mut entry.state, CellState::Vacant) {
            CellState::Present(value) => Some(value),
            CellState::Vacant => None,
        }
    }

    fn invalidate_regions(&mut self, cell: CellId) {
        for root in self.array_roots.remove(&cell).unwrap_or_default() {
            if let Some(region) = self.array_regions.remove(&root) {
                for member in region.cells.iter() {
                    if let Some(roots) = self.array_roots.get_mut(member) {
                        roots.remove(&root);
                        if roots.is_empty() {
                            self.array_roots.remove(member);
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn region_for_cells(&self, cells: BTreeSet<CellId>) -> AccessRegion {
        let allocations = cells
            .iter()
            .filter_map(|id| self.cell(*id).map(|cell| cell.allocation))
            .collect();
        AccessRegion {
            cells: Arc::new(cells),
            allocations: Arc::new(allocations),
        }
    }

    pub(crate) fn borrow_region(&mut self, root: CellId) -> AccessRegion {
        if let Some(cached) = self.array_regions.get(&root) {
            return cached.clone();
        }
        let region = self.region_for_cells(self.access_footprint(root));
        if matches!(self.value(root), Ok(RuntimeValue::Array(_))) {
            for cell in region.cells.iter() {
                self.array_roots.entry(*cell).or_default().insert(root);
            }
            self.array_regions.insert(root, region.clone());
        }
        region
    }

    /// Append within reserved capacity. Extend all cached enclosing regions
    /// by the new element's subtree while preserving existing loan snapshots.
    pub(crate) fn append_array_cell(
        &mut self,
        array: CellId,
        element: CellId,
    ) -> Result<(), super::error::ResourceError> {
        let RuntimeValue::Array(handle) = self.present_value_mut(array)? else {
            return Err(super::error::ResourceError::new(
                super::error::ResourceErrorKind::InvalidIdentity,
                "append target is not an array",
            ));
        };
        handle.elements.push(element);
        if let Some(roots) = self.array_roots.get(&array).cloned() {
            let added = self.region_for_cells(self.access_footprint(element));
            for root in roots {
                let region = self
                    .array_regions
                    .get_mut(&root)
                    .expect("indexed array region");
                Arc::make_mut(&mut region.cells).extend(added.cells.iter().copied());
                Arc::make_mut(&mut region.allocations).extend(added.allocations.iter().copied());
                for cell in added.cells.iter() {
                    self.array_roots.entry(*cell).or_default().insert(root);
                }
            }
        }
        Ok(())
    }

    /// All cells allocated over the whole execution.
    pub fn cell_count(&self) -> u64 {
        self.allocated_cell_count
    }

    /// Iterate cells in identity order.
    pub fn iter_cells(&self) -> impl Iterator<Item = (CellId, &Cell)> + '_ {
        self.cells.iter().map(|(id, cell)| (*id, cell))
    }

    /// Iterate allocations in identity order.
    pub fn iter_allocations(&self) -> impl Iterator<Item = (AllocationId, &Allocation)> + '_ {
        self.allocations
            .iter()
            .map(|(id, allocation)| (*id, allocation))
    }

    /// The inline footprint of a live cell. Aggregate components are included;
    /// Box payloads are separate allocations and therefore stop the walk.
    pub fn inline_footprint(&self, cell: CellId) -> BTreeSet<CellId> {
        let mut result = BTreeSet::new();
        let mut stack = vec![cell];
        while let Some(current) = stack.pop() {
            if !result.insert(current) {
                continue;
            }
            let Ok(value) = self.value(current) else {
                continue;
            };
            match value {
                RuntimeValue::Aggregate(aggregate) => {
                    stack.extend(aggregate.components.iter().copied());
                }
                RuntimeValue::Closure { fields, .. } => {
                    stack.extend(fields.iter().copied());
                }
                _ => {}
            }
        }
        result
    }

    /// The cells a move of this value would relocate.
    ///
    /// This includes ordinary inline components and, for a generator frame
    /// value, every live frame-local cell. A Box handle intentionally stops at
    /// its handle cell: moving the handle preserves the payload allocation.
    pub fn relocation_footprint(&self, cell: CellId) -> BTreeSet<CellId> {
        let mut result = self.inline_footprint(cell);
        let mut stack: Vec<CellId> = result.iter().copied().collect();
        let mut expanded = std::collections::BTreeSet::new();
        while let Some(current) = stack.pop() {
            if !expanded.insert(current) {
                continue;
            }
            let Ok(value) = self.value(current) else {
                continue;
            };
            if let RuntimeValue::GeneratorFrame { locals, .. } = value {
                for local in locals {
                    if !self.is_live(*local) {
                        continue;
                    }
                    for nested in self.inline_footprint(*local) {
                        if result.insert(nested) {
                            stack.push(nested);
                        }
                    }
                }
            }
        }
        result
    }

    /// Owned storage includes boxes and array elements. A shared handle
    /// does not grant access to its payload.
    pub fn owned_footprint(&self, cell: CellId) -> BTreeSet<CellId> {
        self.owned_cells([cell], |_| false)
    }

    /// A group releases its payload only when the region contains every
    /// handle. A surviving handle or a live claim keeps its loans alive.
    pub(super) fn cleanup_cells(
        &self,
        roots: impl IntoIterator<Item = CellId>,
    ) -> BTreeSet<CellId> {
        let mut owners = BTreeMap::<CellId, usize>::new();
        self.owned_cells(roots, |group| {
            let count = owners.entry(group.storage.payload).or_default();
            *count += 1;
            *count == Arc::strong_count(group)
        })
    }

    fn owned_cells(
        &self,
        roots: impl IntoIterator<Item = CellId>,
        mut include_shared: impl FnMut(&Arc<super::sync::SharedGroup>) -> bool,
    ) -> BTreeSet<CellId> {
        let mut result = BTreeSet::new();
        let mut stack: Vec<_> = roots.into_iter().collect();
        while let Some(current) = stack.pop() {
            if !result.insert(current) {
                continue;
            }
            let Ok(value) = self.value(current) else {
                continue;
            };
            match value {
                RuntimeValue::Aggregate(aggregate) => {
                    stack.extend(aggregate.components.iter().copied());
                }
                RuntimeValue::Closure { fields, .. } => {
                    stack.extend(fields.iter().copied());
                }
                RuntimeValue::Shared(group) if include_shared(group) => {
                    stack.push(group.storage.payload);
                }
                RuntimeValue::Box(handle) => stack.push(handle.payload),
                RuntimeValue::Array(handle) => {
                    stack.extend(self.array_descriptor(handle.allocation));
                    stack.extend(handle.elements.iter().copied());
                }
                RuntimeValue::Matrix(matrix) => {
                    stack.extend(matrix.elements.iter().copied());
                }
                RuntimeValue::GeneratorFrame { locals, .. } => {
                    stack.extend(locals.iter().copied());
                }
                _ => {}
            }
        }
        result
    }

    /// The access footprint used by borrow targets.
    ///
    /// It descends through aggregates, Box payloads, and array backing elements
    /// so a borrow of an owner can authorize access to its components. It is
    /// deliberately distinct from [`Storage::inline_footprint`], which stops at
    /// separately allocated payloads because moving a handle does not move
    /// them.
    pub fn access_footprint(&self, cell: CellId) -> BTreeSet<CellId> {
        let mut result = BTreeSet::new();
        let mut stack = vec![cell];
        while let Some(current) = stack.pop() {
            if !result.insert(current) {
                continue;
            }
            let Ok(value) = self.value(current) else {
                continue;
            };
            match value {
                RuntimeValue::Aggregate(aggregate) => {
                    stack.extend(aggregate.components.iter().copied());
                }
                RuntimeValue::Closure { fields, .. } => {
                    stack.extend(fields.iter().copied());
                }
                RuntimeValue::Box(handle) => stack.push(handle.payload),
                RuntimeValue::Array(handle) => {
                    stack.extend(handle.elements.iter().copied());
                }
                _ => {}
            }
        }
        result
    }

    /// A cloneable snapshot of a cell.
    pub fn observe(&self, cell: CellId) -> ObservedValue {
        let mut visiting = BTreeSet::new();
        self.observe_inner(cell, &mut visiting)
    }

    fn observe_inner(&self, cell: CellId, visiting: &mut BTreeSet<CellId>) -> ObservedValue {
        if !self.is_live(cell) || !visiting.insert(cell) {
            return ObservedValue::Vacant;
        }
        let value = match self.value(cell) {
            Ok(value) => value,
            Err(_) => {
                visiting.remove(&cell);
                return ObservedValue::Vacant;
            }
        };
        let observed = match value {
            RuntimeValue::Atomic(cell) => ObservedValue::Atomic(cell.load()),
            RuntimeValue::Shared(group) => ObservedValue::Shared(group.storage.payload),
            RuntimeValue::Claim(group) => ObservedValue::Claim(group.storage.payload),
            RuntimeValue::Task(id) => ObservedValue::Task(*id),
            RuntimeValue::TaskGroup(id) => ObservedValue::TaskGroup(*id),
            RuntimeValue::Integer(value) => ObservedValue::Integer {
                ty: value.ty(),
                bits: value.bits(),
            },
            RuntimeValue::Float(value) => ObservedValue::Float {
                ty: value.ty(),
                bits: value.bits(),
            },
            RuntimeValue::ForeignHandle(bits) => ObservedValue::ForeignHandle(*bits),
            RuntimeValue::Bool(value) => ObservedValue::Bool(*value),
            RuntimeValue::Unit => ObservedValue::Unit,
            RuntimeValue::Bytes(bytes) => ObservedValue::Bytes(bytes.clone()),
            RuntimeValue::Aggregate(aggregate) => ObservedValue::Aggregate {
                shape: aggregate.shape.clone(),
                components: aggregate
                    .components
                    .iter()
                    .map(|component| self.observe_inner(*component, visiting))
                    .collect(),
            },
            RuntimeValue::Box(handle) => ObservedValue::Box {
                payload_ty: handle.payload_ty,
                payload: Box::new(self.observe_inner(handle.payload, visiting)),
            },
            RuntimeValue::Array(handle) => ObservedValue::Array {
                element_ty: handle.element_ty,
                capacity: handle.capacity,
                elements: handle
                    .elements
                    .iter()
                    .map(|element| self.observe_inner(*element, visiting))
                    .collect(),
            },
            RuntimeValue::Matrix(matrix) => ObservedValue::Matrix {
                source: matrix.source,
                allocation: matrix.allocation,
                rows: matrix.rows,
                columns: matrix.columns,
                element_ty: matrix.element_ty,
                elements: matrix
                    .elements
                    .iter()
                    .map(|element| self.observe_inner(*element, visiting))
                    .collect(),
            },
            RuntimeValue::RowView(view) => ObservedValue::RowView {
                source: view.source,
                permission: view.permission,
                source_rows: view.source_rows,
                rows: view.rows(),
                columns: view.columns,
                element_ty: view.element_ty,
                layout: view.layout.clone(),
                loans: view
                    .dependencies
                    .iter()
                    .flat_map(|dependency| dependency.loans.iter().copied())
                    .collect(),
            },
            RuntimeValue::Closure { body, fields, .. } => ObservedValue::Closure {
                body: *body,
                fields: fields
                    .iter()
                    .map(|field| self.observe_inner(*field, visiting))
                    .collect(),
            },
            RuntimeValue::Reference(reference) => ObservedValue::Reference {
                target: reference.target.cell,
                allocation: reference.target.allocation,
                mode: reference.mode,
                loans: reference.loans.clone(),
                holder: reference.holder,
                length: reference.length,
                elements: reference.elements.clone(),
            },
            RuntimeValue::GeneratorFrame {
                body,
                state,
                locals,
                completed,
                ..
            } => ObservedValue::GeneratorFrame {
                body: *body,
                state: *state,
                completed: *completed,
                locals: locals
                    .iter()
                    .map(|local| self.observe_inner(*local, visiting))
                    .collect(),
            },
        };
        visiting.remove(&cell);
        observed
    }

    /// Collect reference holders in owned storage without crossing shared handles.
    pub fn reference_holders(&self, cell: CellId) -> BTreeSet<super::value::ValueOccurrenceId> {
        self.region_reference_holders(&self.owned_footprint(cell))
    }

    pub(super) fn region_reference_holders(
        &self,
        cells: &BTreeSet<CellId>,
    ) -> BTreeSet<super::value::ValueOccurrenceId> {
        let mut holders = self.region_row_view_dependency_holders(cells);
        for &cell in cells {
            if let Ok(RuntimeValue::Reference(reference)) = self.value(cell) {
                holders.insert(reference.holder);
            }
        }
        holders
    }

    /// Dependency holders whose complete set of owners lies in one region.
    ///
    /// Row views share host-side `MatrixDependency` records. A dependency
    /// holder is internal to a cleanup region only when every view clone that
    /// owns that record is itself part of the region; otherwise a surviving
    /// view outside the region still needs the source loan.
    pub fn region_row_view_dependency_holders(
        &self,
        region_cells: &BTreeSet<CellId>,
    ) -> BTreeSet<super::value::ValueOccurrenceId> {
        use std::collections::BTreeMap;
        use std::sync::Arc;

        let mut owners: BTreeMap<
            *const super::matrix::MatrixDependency,
            (&Arc<super::matrix::MatrixDependency>, usize),
        > = BTreeMap::new();
        for cell in region_cells {
            let Ok(RuntimeValue::RowView(view)) = self.value(*cell) else {
                continue;
            };
            for dependency in &view.dependencies {
                let entry = owners
                    .entry(Arc::as_ptr(dependency))
                    .or_insert((dependency, 0));
                entry.1 += 1;
            }
        }
        owners
            .into_values()
            .filter_map(|(dependency, count)| {
                (Arc::strong_count(dependency) == count).then_some(dependency.holder)
            })
            .collect()
    }

    /// Collect all cells in a cleanup tree, including Box payload allocations.
    pub fn cells_in_tree(&self, cell: CellId) -> BTreeSet<CellId> {
        self.owned_footprint(cell)
    }

    /// Construct a rebuildable aggregate from a shape and components.
    pub fn aggregate_value(shape: AggregateShape, components: Vec<CellId>) -> RuntimeValue {
        RuntimeValue::Aggregate(AggregateValue { shape, components })
    }
}

impl Default for Storage {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::sync::SharedGroup;
    use crate::runtime::value::{ArrayHandle, BoxHandle};

    #[test]
    fn shared_cleanup_requires_every_handle_and_no_surviving_claim() {
        let mut storage = Storage::new();
        let ty = TypeId::from_u32(0);
        let allocation = storage
            .allocate_allocation(AllocationKind::SharedPayload, None)
            .unwrap();
        let payload = storage.allocate_cell(allocation, ty, true).unwrap();
        let group = Arc::new(SharedGroup::new(BoxHandle {
            allocation,
            payload,
            payload_ty: ty,
        }));
        let a = storage.allocate_root(ty).unwrap();
        let b = storage.allocate_root(ty).unwrap();
        for cell in [a, b] {
            storage.mark_live(cell).unwrap();
            storage
                .put(cell, RuntimeValue::Shared(Arc::clone(&group)))
                .unwrap();
        }
        assert!(group.try_claim());
        assert!(!storage.cleanup_cells([a, b]).contains(&payload));
        assert!(group.publish());
        drop(group);
        assert!(!storage.cleanup_cells([a, a]).contains(&payload));
        assert!(storage.cleanup_cells([a, b]).contains(&payload));
    }

    #[test]
    fn releasing_storage_frees_only_the_retained_cell_budget() {
        let mut storage = Storage::new();
        storage.max_cells = 2;
        storage.max_retained_cells = 1;
        let ty = TypeId::from_u32(0);
        let allocation = storage
            .allocate_allocation(AllocationKind::Local, None)
            .unwrap();
        let first = storage.allocate_cell(allocation, ty, false).unwrap();
        assert_eq!(
            storage
                .allocate_cell(allocation, ty, true)
                .unwrap_err()
                .kind,
            RuntimeErrorKind::Limit(ExecutionLimit::RetainedCells)
        );
        storage.release_cell(first);
        storage.allocate_cell(allocation, ty, true).unwrap();
        storage.release_allocation(allocation);
        assert_eq!(
            storage.check_cell_capacity(1).unwrap_err().kind,
            RuntimeErrorKind::Limit(ExecutionLimit::Cells)
        );
    }

    #[test]
    fn array_borrow_regions_track_element_replacements_and_preserve_loan_snapshots() {
        let mut storage = Storage::new();
        let ty = TypeId::from_u32(0);
        let root = storage.allocate_root(ty).unwrap();
        storage.mark_live(root).unwrap();
        let backing = storage
            .allocate_allocation(AllocationKind::ArrayBacking, Some(root))
            .unwrap();
        let element = storage.allocate_cell(backing, ty, true).unwrap();
        storage.put(element, RuntimeValue::Unit).unwrap();
        storage
            .put(
                root,
                RuntimeValue::Array(ArrayHandle {
                    allocation: backing,
                    elements: vec![element],
                    element_ty: ty,
                    capacity: 2,
                }),
            )
            .unwrap();
        let original = storage.borrow_region(root);
        assert!(Arc::ptr_eq(
            &original.cells,
            &storage.borrow_region(root).cells
        ));

        let allocation = storage
            .allocate_allocation(AllocationKind::BoxPayload, Some(element))
            .unwrap();
        let payload = storage.allocate_cell(allocation, ty, true).unwrap();
        storage.put(payload, RuntimeValue::Unit).unwrap();
        storage
            .replace(
                element,
                RuntimeValue::Box(BoxHandle {
                    allocation,
                    payload,
                    payload_ty: ty,
                }),
            )
            .unwrap();
        let replaced = storage.borrow_region(root);
        assert!(replaced.cells.contains(&payload));
        assert!(replaced.allocations.contains(&allocation));
        assert!(!original.cells.contains(&payload));

        let appended = storage.allocate_cell(backing, ty, true).unwrap();
        storage.put(appended, RuntimeValue::Unit).unwrap();
        storage.append_array_cell(root, appended).unwrap();
        assert!(storage.borrow_region(root).cells.contains(&appended));
        assert!(!replaced.cells.contains(&appended));
        storage.take(element).unwrap();
        assert!(!storage.borrow_region(root).cells.contains(&payload));
    }
}
