//! Concrete loans, footprints, and permission bookkeeping.
//!
//! Loans are the runtime authority model. The permission store records
//! ownership tokens and the delegated controller of each loan. Both are checked
//! independently of the abstract analysis.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ids::{AllocationId, CellId, IdCounter, LoanInstanceId, LoanOriginId};
use crate::types::RefMode;

use super::error::{ResourceError, ResourceErrorKind};
use super::trace::TraceSink;
use super::value::ValueOccurrenceId;

/// An ordered concrete cell footprint.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConcreteFootprint {
    cells: Arc<BTreeSet<CellId>>,
}

impl ConcreteFootprint {
    /// An empty footprint.
    pub fn new() -> Self {
        Self {
            cells: Arc::default(),
        }
    }

    /// Build a footprint from an iterator of cells.
    pub fn from_cells(cells: impl IntoIterator<Item = CellId>) -> Self {
        Self {
            cells: Arc::new(cells.into_iter().collect()),
        }
    }

    /// True when the footprint contains no cells.
    pub fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    /// True when the two footprints share at least one cell.
    pub fn intersects(&self, other: &BTreeSet<CellId>) -> bool {
        !self.cells.is_disjoint(other)
    }

    /// True when this footprint contains a cell.
    pub fn contains(&self, cell: CellId) -> bool {
        self.cells.contains(&cell)
    }

    /// The contained cells in identity order.
    pub fn cells(&self) -> &BTreeSet<CellId> {
        &self.cells
    }

    pub(crate) fn shared(cells: Arc<BTreeSet<CellId>>) -> Self {
        Self { cells }
    }
}

/// Borrowing a view can require stable addresses even for vacant cells
/// that do not contribute to its access footprint.
pub(crate) struct LoanTarget {
    pub access: ConcreteFootprint,
    pub address_requirements: BTreeSet<CellId>,
    pub shape: LoanShape,
}

/// A closure body accesses its captures independently. An ordinary receiver
/// stays suspended as a whole, even if a child borrows just one field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoanShape {
    Whole,
    Sequence,
    Captures,
}

/// One restoration obligation retained by a loan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestorationObligation {
    /// The parent loan to restore when this loan ends.
    pub parent: LoanInstanceId,
    /// Cells the parent expects to remain addressable.
    pub cells: Arc<BTreeSet<CellId>>,
}

/// One concrete loan instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoanInstance {
    /// The non-reused runtime instance identity.
    pub id: LoanInstanceId,
    /// The static borrow origin.
    pub origin: LoanOriginId,
    /// The creating instruction and its output when execution records a MIR site.
    pub(crate) site: Option<(crate::ids::BodyId, crate::ids::ProgramPoint, LoanOutput)>,
    /// Shared or exclusive authority.
    pub mode: RefMode,
    /// The exact target footprint.
    pub target: ConcreteFootprint,
    /// Parent loans suspended while this loan is live.
    pub parents: BTreeSet<LoanInstanceId>,
    /// Reference occurrences that currently hold this loan.
    pub holders: BTreeSet<ValueOccurrenceId>,
    /// Cells whose addresses this loan requires.
    pub address_requirements: BTreeSet<CellId>,
    shape: LoanShape,
    /// Allocation lifetimes this loan requires.
    pub lifetime_requirements: Arc<BTreeSet<AllocationId>>,
    /// Parent obligations restored when this loan ends.
    pub restoration: Vec<RestorationObligation>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoanOutput {
    Borrow,
    SplitPrefix,
    SplitSuffix,
    MatrixElement,
}

impl LoanInstance {
    /// True when any holder remains.
    pub fn is_live(&self) -> bool {
        !self.holders.is_empty()
    }
}

/// The ordered set of concrete loans.
#[derive(Debug)]
pub struct LoanStore {
    loans: BTreeMap<LoanInstanceId, LoanInstance>,
    /// Grants whose delegated cells may have changed since the last cleanup.
    pending: BTreeSet<LoanInstanceId>,
    /// Alternate layouts for the observation hook. A returned loan can
    /// outlive the activation that created it.
    pub(crate) origin_layouts: BTreeMap<LoanInstanceId, usize>,
    next: IdCounter<LoanInstanceId>,
}

impl LoanStore {
    /// Create an empty loan store.
    pub fn new() -> Self {
        Self {
            loans: BTreeMap::new(),
            pending: BTreeSet::new(),
            origin_layouts: BTreeMap::new(),
            next: IdCounter::new(),
        }
    }

    /// Resolve a loan.
    pub fn get(&self, id: LoanInstanceId) -> Option<&LoanInstance> {
        self.loans.get(&id)
    }

    /// Iterate loans in identity order.
    pub fn iter(&self) -> impl Iterator<Item = (LoanInstanceId, &LoanInstance)> + '_ {
        self.loans.iter().map(|(id, loan)| (*id, loan))
    }

    /// Number of live loan records.
    pub fn len(&self) -> usize {
        self.loans.len()
    }

    /// True when no loan record remains.
    pub fn is_empty(&self) -> bool {
        self.loans.is_empty()
    }

    /// Create a loan with one holder.
    pub fn create(
        &mut self,
        origin: LoanOriginId,
        mode: RefMode,
        target: ConcreteFootprint,
        parents: BTreeSet<LoanInstanceId>,
        holder: ValueOccurrenceId,
        restoration: Vec<RestorationObligation>,
    ) -> Result<LoanInstanceId, ResourceError> {
        let target = LoanTarget {
            address_requirements: target.cells().clone(),
            access: target,
            shape: LoanShape::Whole,
        };
        self.create_for_target(origin, mode, target, parents, holder, restoration)
    }

    pub(crate) fn create_for_target(
        &mut self,
        origin: LoanOriginId,
        mode: RefMode,
        target: LoanTarget,
        parents: BTreeSet<LoanInstanceId>,
        holder: ValueOccurrenceId,
        restoration: Vec<RestorationObligation>,
    ) -> Result<LoanInstanceId, ResourceError> {
        let id = self.next.alloc().map_err(|error| {
            ResourceError::new(ResourceErrorKind::ResourceLimit, error.to_string())
        })?;
        let mut holders = BTreeSet::new();
        holders.insert(holder);
        self.pending.extend(&parents);
        self.loans.insert(
            id,
            LoanInstance {
                id,
                origin,
                site: None,
                mode,
                address_requirements: target.address_requirements,
                shape: target.shape,
                lifetime_requirements: Arc::default(),
                target: target.access,
                parents,
                holders,
                restoration,
            },
        );
        Ok(id)
    }

    /// Record which result of the MIR instruction produced this instance.
    pub(crate) fn set_site(
        &mut self,
        id: LoanInstanceId,
        body: crate::ids::BodyId,
        point: crate::ids::ProgramPoint,
        output: LoanOutput,
    ) {
        self.loans.get_mut(&id).expect("newly created loan").site = Some((body, point, output));
    }

    /// Add a shared holder to an existing shared loan.
    pub fn add_holder(
        &mut self,
        id: LoanInstanceId,
        holder: ValueOccurrenceId,
    ) -> Result<(), ResourceError> {
        let Some(loan) = self.loans.get_mut(&id) else {
            return Err(ResourceError::new(
                ResourceErrorKind::DanglingLoan,
                format!("loan {id} does not exist"),
            ));
        };
        if loan.mode != RefMode::Shared {
            return Err(ResourceError::new(
                ResourceErrorKind::ExclusiveConflict,
                format!("loan {id} is exclusive and cannot gain a holder"),
            ));
        }
        loan.holders.insert(holder);
        Ok(())
    }

    /// Set the allocation lifetimes a loan requires.
    pub fn set_lifetime_requirements(
        &mut self,
        id: LoanInstanceId,
        allocations: impl Into<Arc<BTreeSet<AllocationId>>>,
    ) {
        if let Some(loan) = self.loans.get_mut(&id) {
            loan.lifetime_requirements = allocations.into();
        }
    }

    fn changing_footprint(&mut self, id: LoanInstanceId) -> Option<&mut LoanInstance> {
        let loan = self.loans.get_mut(&id)?;
        self.pending.insert(id);
        self.pending.extend(&loan.parents);
        Some(loan)
    }

    /// Remove cells from a loan's access target.
    ///
    /// Moving a value out of a referenced place transports the value's
    /// components away from that target. Keeping the old descendant cells in
    /// the loan target would make later cleanup of the moved value look like
    /// destroying an externally borrowed region.
    pub fn remove_target_cells(&mut self, id: LoanInstanceId, cells: &BTreeSet<CellId>) {
        if let Some(loan) = self.changing_footprint(id) {
            for cell in cells {
                Arc::make_mut(&mut loan.target.cells).remove(cell);
            }
        }
    }

    /// Remove cells from a loan's relocation-required address set.
    pub fn remove_address_cells(&mut self, id: LoanInstanceId, cells: &BTreeSet<CellId>) {
        if let Some(loan) = self.changing_footprint(id) {
            for cell in cells {
                loan.address_requirements.remove(cell);
            }
        }
    }

    /// Add cells to a loan's access target.
    ///
    /// Installing a fresh value into a referenced vacant place makes its
    /// components part of the place again, so the loan resumes covering them.
    pub fn add_target_cells(&mut self, id: LoanInstanceId, cells: &BTreeSet<CellId>) {
        if let Some(loan) = self.changing_footprint(id) {
            Arc::make_mut(&mut loan.target.cells).extend(cells.iter().copied());
        }
    }

    /// Add cells to a loan's relocation-required address set.
    pub fn add_address_cells(&mut self, id: LoanInstanceId, cells: &BTreeSet<CellId>) {
        if let Some(loan) = self.changing_footprint(id) {
            loan.address_requirements.extend(cells.iter().copied());
        }
    }

    /// Replace the cells whose addresses a loan requires.
    ///
    /// The access footprint of a loan may be wider than its relocation
    /// requirements. A borrow of an owned array handle, for example, may access
    /// the backing elements but only require the handle's address: growing the
    /// array relocates elements without moving the handle.
    pub fn set_address_requirements(&mut self, id: LoanInstanceId, cells: BTreeSet<CellId>) {
        if let Some(loan) = self.changing_footprint(id) {
            loan.address_requirements = cells;
        }
    }

    /// True when a loan has at least one live child loan.
    pub fn has_children(&self, id: LoanInstanceId) -> bool {
        self.loans.values().any(|loan| loan.parents.contains(&id))
    }

    /// Loans whose target footprint intersects the supplied cells.
    pub fn loans_intersecting<'a>(
        &'a self,
        cells: &'a BTreeSet<CellId>,
    ) -> impl Iterator<Item = &'a LoanInstance> + 'a {
        self.loans
            .values()
            .filter(move |loan| loan.target.intersects(cells))
    }

    /// Loans whose address requirements intersect a relocation region.
    pub fn loans_blocking_relocation(&self, relocation: &BTreeSet<CellId>) -> Vec<LoanInstanceId> {
        self.loans
            .values()
            .filter(|loan| !loan.address_requirements.is_disjoint(relocation))
            .map(|loan| loan.id)
            .collect()
    }

    /// Check that a new borrow is compatible with existing loans.
    pub fn check_borrow(
        &self,
        target: &BTreeSet<CellId>,
        mode: RefMode,
        parents: &BTreeSet<LoanInstanceId>,
    ) -> Result<(), ResourceError> {
        // A new borrow is delegated from the complete authority chain. An
        // ancestor loan is just as suspended as a direct parent when a
        // grandchild borrow names the same footprint, so conflict checks use
        // the transitive parent closure rather than only the immediate parents.
        let ancestors = self.ancestor_closure(parents);
        for loan in self.loans.values() {
            if !loan.target.intersects(target) {
                continue;
            }
            if ancestors.contains(&loan.id) {
                if mode == RefMode::Exclusive && loan.mode == RefMode::Shared {
                    return Err(ResourceError::new(
                        ResourceErrorKind::ExclusiveConflict,
                        format!(
                            "cannot create an exclusive child of shared loan {}",
                            loan.id
                        ),
                    ));
                }
                continue;
            }
            match (loan.mode, mode) {
                (RefMode::Exclusive, _) => {
                    return Err(ResourceError::new(
                        ResourceErrorKind::ExclusiveConflict,
                        format!("exclusive loan {} conflicts with new borrow", loan.id),
                    ));
                }
                (RefMode::Shared, RefMode::Exclusive) => {
                    return Err(ResourceError::new(
                        ResourceErrorKind::SharedConflict,
                        format!("shared loan {} blocks an exclusive borrow", loan.id),
                    ));
                }
                (RefMode::Shared, RefMode::Shared) => {}
            }
        }
        Ok(())
    }

    /// Check a read or write against active loan authority.
    ///
    /// `authority` names the loans through which a dereferenced place was
    /// reached. Direct places supply an empty set. Ancestor loans of the
    /// reached loan are suspended by it, so accessing through a child loan is
    /// authorized even though the parent still names the same target.
    pub fn check_access(
        &self,
        target: &BTreeSet<CellId>,
        write: bool,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> Result<(), ResourceError> {
        let suspended = self.ancestor_closure(authority);
        for loan in self.loans.values() {
            if !loan.target.intersects(target) {
                continue;
            }
            if authority.contains(&loan.id) {
                // A shared delegation suspends writes, but both the parent
                // and child can still read. For sequences and captures, only
                // the delegated members and their addresses are suspended.
                if loan.mode == RefMode::Exclusive
                    && self.loans.values().any(|child| {
                        child.parents.contains(&loan.id)
                            && (write || child.mode == RefMode::Exclusive)
                            && (loan.shape == LoanShape::Whole
                                || child.target.intersects(target)
                                || !child.address_requirements.is_disjoint(target))
                    })
                {
                    return Err(ResourceError::new(
                        ResourceErrorKind::SuspendedAuthority,
                        format!("loan {} is suspended by a live child", loan.id),
                    ));
                }
                if write && loan.mode == RefMode::Shared {
                    return Err(ResourceError::new(
                        ResourceErrorKind::SharedConflict,
                        format!("shared loan {} cannot write", loan.id),
                    ));
                }
                continue;
            }
            if suspended.contains(&loan.id) {
                // This ancestor is suspended by the authority chain that
                // reaches the target; the child loan governs the access.
                continue;
            }
            match loan.mode {
                RefMode::Exclusive => {
                    return Err(ResourceError::new(
                        ResourceErrorKind::ExclusiveConflict,
                        format!("exclusive loan {} blocks direct access", loan.id),
                    ));
                }
                RefMode::Shared if write => {
                    return Err(ResourceError::new(
                        ResourceErrorKind::SharedConflict,
                        format!("shared loan {} blocks a direct write", loan.id),
                    ));
                }
                RefMode::Shared => {}
            }
        }
        Ok(())
    }

    /// The supplied loans plus every transitive parent loan.
    pub fn ancestor_closure(
        &self,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> BTreeSet<LoanInstanceId> {
        let mut closure = authority.clone();
        loop {
            let mut grew = false;
            let parents: Vec<LoanInstanceId> = closure
                .iter()
                .filter_map(|id| self.loans.get(id))
                .flat_map(|loan| loan.parents.iter().copied())
                .collect();
            for parent in parents {
                if closure.insert(parent) {
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        closure
    }

    /// Remove a holder from every loan that names it, then prune loans that no
    /// longer have holders or children. Returns loans in ended order.
    pub fn end_holder(
        &mut self,
        holder: ValueOccurrenceId,
        trace: &mut TraceSink,
    ) -> Vec<LoanInstanceId> {
        self.end_holders(trace, |holders| {
            holders.remove(&holder);
        })
    }

    /// End loans inside a cleanup target while treating `authority` and its
    /// ancestors as authorized survivors. Access through an exclusive
    /// reference may destroy the referent's value even though the reference
    /// itself lives outside the cleanup target.
    pub(crate) fn check_cleanup_region(
        &self,
        target_cells: &BTreeSet<CellId>,
        internal_holders: &BTreeSet<ValueOccurrenceId>,
        authority: &BTreeSet<LoanInstanceId>,
    ) -> Result<(), ResourceError> {
        let authorized = self.ancestor_closure(authority);
        // An external child keeps its parents' target addresses alive even
        // after their original reference occurrences have been consumed.
        let outside = self
            .loans
            .values()
            .filter(|loan| {
                loan.holders
                    .iter()
                    .any(|holder| !internal_holders.contains(holder))
            })
            .map(|loan| loan.id)
            .collect();
        for id in self.ancestor_closure(&outside).difference(&authorized) {
            let loan = self.loans.get(id).ok_or_else(|| {
                ResourceError::new(
                    ResourceErrorKind::DanglingLoan,
                    format!("missing parent loan {id}"),
                )
            })?;
            if loan.target.intersects(target_cells)
                || !loan.address_requirements.is_disjoint(target_cells)
            {
                return Err(ResourceError::new(
                    ResourceErrorKind::ExternalSurvivor,
                    format!("a holder outside the cleanup target depends on loan {id}"),
                ));
            }
        }

        Ok(())
    }

    pub fn end_internal_loans_allowing(
        &mut self,
        target_cells: &BTreeSet<CellId>,
        internal_holders: &BTreeSet<ValueOccurrenceId>,
        authority: &BTreeSet<LoanInstanceId>,
        trace: &mut TraceSink,
    ) -> Result<Vec<LoanInstanceId>, ResourceError> {
        self.check_cleanup_region(target_cells, internal_holders, authority)?;
        // References stored inside the target end even when their loan names a
        // different target (an outgoing reference). References outside the
        // target keep their loans alive.
        Ok(self.end_holders(trace, |holders| {
            holders.retain(|holder| !internal_holders.contains(holder));
        }))
    }

    /// Remove holders before pruning loans, ending children before parents.
    fn end_holders(
        &mut self,
        trace: &mut TraceSink,
        release: impl Fn(&mut BTreeSet<ValueOccurrenceId>),
    ) -> Vec<LoanInstanceId> {
        for loan in self.loans.values_mut().filter(|loan| loan.is_live()) {
            release(&mut loan.holders);
            if !loan.is_live() {
                self.pending.insert(loan.id);
            }
        }
        let mut ended = Vec::new();
        if self.pending.is_empty() {
            return ended;
        }
        loop {
            let next = self
                .loans
                .values()
                .filter(|loan| loan.holders.is_empty())
                .filter(|loan| !self.has_children(loan.id))
                .map(|loan| loan.id)
                .next();
            let Some(id) = next else {
                break;
            };
            let Some(loan) = self.loans.remove(&id) else {
                break;
            };
            self.pending.remove(&id);
            self.pending.extend(&loan.parents);
            self.origin_layouts.remove(&id);
            trace.push(super::trace::TraceEvent::BorrowEnded { loan: id });
            for obligation in &loan.restoration {
                if self.loans.contains_key(&obligation.parent) {
                    trace.push(super::trace::TraceEvent::Restoration {
                        parent: obligation.parent,
                    });
                }
            }
            ended.push(id);
        }
        // Children have newer IDs than their parents. A live holder keeps
        // the full grant, so releasing a single sample does not rebuild
        // the footprints of every ancestor of its lane.
        while let Some(parent) = self.pending.pop_last() {
            if self.loans.get(&parent).is_none_or(LoanInstance::is_live) {
                continue;
            }
            let delegated: BTreeSet<_> = self
                .loans
                .values()
                .filter(|loan| loan.parents.contains(&parent))
                .flat_map(|loan| loan.target.cells().iter().copied())
                .collect();
            let loan = self.loans.get_mut(&parent).expect("live parent loan");
            // A recombined slice can have several parents. Never widen
            // one parent's delegation to include another parent's cells.
            // A sequence can delegate an empty range. Its surviving child
            // pins the source address directly and needs no element access.
            if (loan.shape == LoanShape::Sequence || !delegated.is_empty())
                && loan.target.cells().is_superset(&delegated)
            {
                loan.address_requirements
                    .retain(|cell| delegated.contains(cell));
                if delegated.len() < loan.target.cells().len() {
                    loan.target = ConcreteFootprint::from_cells(delegated);
                    self.pending.extend(&loan.parents);
                }
            }
        }
        ended
    }

    /// Validate token uniqueness and controller relationships in debug builds.
    pub fn validate(&self, permissions: &PermissionStore) -> Result<(), ResourceError> {
        for (id, loan) in &self.loans {
            if loan.holders.is_empty() && !self.has_children(*id) {
                return Err(ResourceError::new(
                    ResourceErrorKind::PermissionInvariant,
                    format!("loan {id} has no holders and no children"),
                ));
            }
            // An empty sequence has only address obligations.
            // A consumed parent can pass all of these obligations to its children.
            if loan.target.is_empty()
                && (loan.shape != LoanShape::Sequence
                    || (loan.is_live() && loan.address_requirements.is_empty()))
            {
                return Err(ResourceError::new(
                    ResourceErrorKind::PermissionInvariant,
                    format!("loan {id} has an empty target footprint"),
                ));
            }
            for parent in &loan.parents {
                if !self.loans.contains_key(parent) {
                    return Err(ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!("loan {id} names missing parent {parent}"),
                    ));
                }
            }
            permissions.validate_loan(*id, loan.mode, &loan.target)?;
        }
        Ok(())
    }
}

impl Default for LoanStore {
    fn default() -> Self {
        Self::new()
    }
}

/// The controller that delegated a loan's authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Controller {
    /// Authority delegated from a root storage token.
    Root(CellId),
    /// Authority delegated from a parent loan.
    Parent(LoanInstanceId),
}

/// Ownership and delegation bookkeeping.
#[derive(Debug, Default)]
pub struct PermissionStore {
    owners: BTreeMap<CellId, ValueOccurrenceId>,
    controllers: BTreeMap<LoanInstanceId, Controller>,
    delegated_read: BTreeMap<LoanInstanceId, Arc<BTreeSet<CellId>>>,
    delegated_write: BTreeMap<LoanInstanceId, Arc<BTreeSet<CellId>>>,
}

impl PermissionStore {
    /// Create an empty permission store.
    pub fn new() -> Self {
        Self::default()
    }

    /// Remove a root ownership token.
    pub fn release_owner(&mut self, cell: CellId) {
        self.owners.remove(&cell);
    }

    /// Record a newly delegated loan.
    pub fn grant(
        &mut self,
        loan: LoanInstanceId,
        mode: RefMode,
        controller: Controller,
        cells: &BTreeSet<CellId>,
    ) {
        self.grant_shared(loan, mode, controller, Arc::new(cells.clone()));
    }

    pub(crate) fn grant_shared(
        &mut self,
        loan: LoanInstanceId,
        mode: RefMode,
        controller: Controller,
        cells: Arc<BTreeSet<CellId>>,
    ) {
        self.controllers.insert(loan, controller);
        match mode {
            RefMode::Shared => {
                self.delegated_read.insert(loan, cells.clone());
            }
            RefMode::Exclusive => {
                self.delegated_write.insert(loan, cells.clone());
                self.delegated_read.insert(loan, cells.clone());
            }
        }
    }

    /// Widen a granted loan's delegated cells to cover newly installed
    /// components without changing its controller or mode.
    pub fn extend_delegation(&mut self, loan: LoanInstanceId, cells: &BTreeSet<CellId>) {
        if let Some(read) = self.delegated_read.get_mut(&loan) {
            Arc::make_mut(read).extend(cells.iter().copied());
        }
        if let Some(write) = self.delegated_write.get_mut(&loan) {
            Arc::make_mut(write).extend(cells.iter().copied());
        }
    }

    /// Revoke a loan's delegation.
    pub fn revoke(&mut self, loan: LoanInstanceId) {
        self.controllers.remove(&loan);
        self.delegated_read.remove(&loan);
        self.delegated_write.remove(&loan);
    }

    /// The ownership token for a cell.
    pub fn owner(&self, cell: CellId) -> Option<ValueOccurrenceId> {
        self.owners.get(&cell).copied()
    }

    /// The controller of a loan.
    pub fn controller(&self, loan: LoanInstanceId) -> Option<Controller> {
        self.controllers.get(&loan).copied()
    }

    /// Read authority cells for a loan.
    pub fn delegated_read(&self, loan: LoanInstanceId) -> Option<&BTreeSet<CellId>> {
        self.delegated_read.get(&loan).map(Arc::as_ref)
    }

    /// Write authority cells for a loan.
    pub fn delegated_write(&self, loan: LoanInstanceId) -> Option<&BTreeSet<CellId>> {
        self.delegated_write.get(&loan).map(Arc::as_ref)
    }

    /// Iterate ownership tokens in cell order.
    pub fn owners(&self) -> impl Iterator<Item = (CellId, ValueOccurrenceId)> + '_ {
        self.owners.iter().map(|(cell, holder)| (*cell, *holder))
    }

    fn validate_loan(
        &self,
        loan: LoanInstanceId,
        mode: RefMode,
        target: &ConcreteFootprint,
    ) -> Result<(), ResourceError> {
        if !self.controllers.contains_key(&loan) {
            return Ok(());
        }
        let read = self.delegated_read.get(&loan);
        let write = self.delegated_write.get(&loan);
        match mode {
            RefMode::Shared => {
                if write.is_some() {
                    return Err(ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!("shared loan {loan} has write delegation"),
                    ));
                }
                if let Some(read) = read {
                    if !Arc::ptr_eq(read, &target.cells) && !read.is_superset(target.cells()) {
                        return Err(ResourceError::new(
                            ResourceErrorKind::PermissionInvariant,
                            format!("shared loan {loan} delegation is narrower than its target"),
                        ));
                    }
                }
            }
            RefMode::Exclusive => {
                let Some(write) = write else {
                    return Err(ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!("exclusive loan {loan} has no write delegation"),
                    ));
                };
                if !Arc::ptr_eq(write, &target.cells) && !write.is_superset(target.cells()) {
                    return Err(ResourceError::new(
                        ResourceErrorKind::PermissionInvariant,
                        format!("exclusive loan {loan} delegation is narrower than its target"),
                    ));
                }
            }
        }
        Ok(())
    }
}
