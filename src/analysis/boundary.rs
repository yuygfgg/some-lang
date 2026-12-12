//! Interprocedural call-entry and exit mapping.
//!
//! Boundary mapping is pure: it transforms abstract states and records the
//! parameter/role relation in a [`CallMapping`]. It never mutates solver tables.
//! The implementation starts from the complete relevant connected component
//! and only removes facts that belong to prepared callee-local roles or that
//! the callee exit replaces.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::analysis::context::ExitLabel;
use crate::analysis::facts::{
    DependencyTarget, FamilyMemberKey, GroupMask, GroupRoleId, MayFact, MustFact,
};
use crate::analysis::prepare::PreparedBodyShape;
use crate::analysis::query::{
    definitely_full, has_access, AccessKind, ExitObligationKind, FactCheck,
};
use crate::analysis::shape::ContextShape;
use crate::analysis::state::{AbstractState, BaseState};
use crate::ids::{
    AllocationRoleId, BoundaryPortId, ConstantId, DomainPortId, LoanRoleId, LocalId, PlaceId,
    ProgramPoint, SlotId, Span, StorageRoleId, TypeId,
};
use crate::mir::{ArgumentConvention, CallArgument, Operand, TerminatorKind, TypedBody};
use crate::types::RefMode;

/// How the caller and callee boundary roles correspond.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallMapping {
    /// Reborrow roles projected onto external ancestors at a recursive entry.
    pub entry_loan_aliases: BTreeMap<LoanRoleId, LoanRoleId>,
    /// Ancestors that remain in the suspended activation during the call.
    pub suspended_ancestors: BTreeSet<LoanRoleId>,
    /// Caller argument slot to callee parameter slot, in argument order.
    pub parameter_pairs: Vec<(SlotId, SlotId)>,
    /// Caller reference targets reached by each argument, aligned with
    /// `parameter_pairs`. An empty set marks a non-reference argument.
    pub argument_targets: Vec<BTreeSet<SlotId>>,
    /// Caller storage roles imported into the callee boundary.
    pub shared_storage: BTreeSet<StorageRoleId>,
    /// Caller loan roles imported into the callee boundary.
    pub shared_loans: BTreeSet<LoanRoleId>,
    /// Declared reference mode for each imported caller loan role. The callee
    /// context shape must know that a shared parameter's loan is shared before
    /// any write through its referent is authorized.
    pub shared_loan_modes: BTreeMap<LoanRoleId, RefMode>,
    /// Caller argument slots that were passed by a local operand.
    pub argument_slots: Vec<SlotId>,
    /// Caller argument slots consumed by the call because they were not
    /// surviving shared-reference bindings. Their holder facts must not be
    /// resurrected from a callee summary on exit.
    pub consumed_argument_slots: BTreeSet<SlotId>,
    /// Callee parameter slots in declaration order.
    pub callee_parameter_slots: Vec<SlotId>,
    /// Callee return slot.
    pub callee_return_slot: SlotId,
    /// Caller destination slot.
    pub caller_destination_slot: SlotId,
    /// Callee slots that must be removed on exit.
    pub callee_local_roles: BTreeSet<SlotId>,
    /// Callee storage roles that must be removed on exit.
    pub callee_local_storage: BTreeSet<StorageRoleId>,
    /// Callee loan roles that must be removed unless reachable from the result.
    pub callee_local_loans: BTreeSet<LoanRoleId>,
    /// Callee allocation roles that must be removed on exit.
    pub callee_local_allocations: BTreeSet<AllocationRoleId>,
    /// Caller target slots reachable through incoming loans.
    pub shared_targets: BTreeSet<SlotId>,
    /// Nonzero or unknown view offsets by caller target. Omitted targets use zero.
    pub target_offsets: BTreeMap<SlotId, Option<u64>>,
    /// Absolute ranges of shared slice loans carried into this activation.
    pub shared_slices: BTreeMap<LoanRoleId, (u64, u64)>,
    /// Read-only views whose backing array has holes outside the view.
    pub partial_shared_views: BTreeSet<SlotId>,
    /// Caller targets passed through an explicit `vacant` argument.
    pub vacant_targets: BTreeSet<SlotId>,
    /// Caller targets passed through an ordinary reference argument.
    pub ordinary_targets: BTreeSet<SlotId>,
    /// Loans created by the callee that are reachable from its result.
    pub callee_created_loans: BTreeSet<LoanRoleId>,
    /// Caller-to-callee group-role relation for structural argument positions.
    ///
    /// The relation is not a bijection: several caller groups may fold into one
    /// callee family role, and one caller role may be represented by several
    /// callee positions. Pairs are sorted and deduplicated for determinism.
    pub caller_group_relations: Vec<(GroupRoleId, GroupRoleId)>,
    /// Callee-to-caller group-role relation for the return position.
    pub return_group_relations: Vec<(GroupRoleId, GroupRoleId)>,
    /// Caller group roles imported from each source port when entering.
    ///
    /// On exit these roles are the ones the callee took over. They are removed
    /// from the caller's surviving coverage mask before the returned roles are
    /// added, so groups that were never passed to the callee survive unchanged.
    pub imported_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>>,
}

impl CallMapping {
    /// Borrowed frames keep their caller slot IDs, including those inside
    /// borrowed records. Observation positions are local to each context.
    pub(super) fn borrowed_frames<'a>(
        &'a self,
        caller: &'a ContextShape,
    ) -> impl Iterator<Item = SlotId> + 'a {
        caller.frame_values().keys().copied().filter(|&slot| {
            std::iter::successors(Some(slot), |&field| caller.field_parent(field))
                .any(|root| self.shared_targets.contains(&root))
        })
    }
}

impl Default for CallMapping {
    fn default() -> Self {
        Self {
            entry_loan_aliases: BTreeMap::new(),
            suspended_ancestors: BTreeSet::new(),
            parameter_pairs: Vec::new(),
            argument_targets: Vec::new(),
            shared_storage: BTreeSet::new(),
            shared_loans: BTreeSet::new(),
            shared_loan_modes: BTreeMap::new(),
            argument_slots: Vec::new(),
            consumed_argument_slots: BTreeSet::new(),
            callee_parameter_slots: Vec::new(),
            callee_return_slot: SlotId::from_u32(0),
            caller_destination_slot: SlotId::from_u32(0),
            callee_local_roles: BTreeSet::new(),
            callee_local_storage: BTreeSet::new(),
            callee_local_loans: BTreeSet::new(),
            callee_local_allocations: BTreeSet::new(),
            shared_targets: BTreeSet::new(),
            target_offsets: BTreeMap::new(),
            shared_slices: BTreeMap::new(),
            partial_shared_views: BTreeSet::new(),
            vacant_targets: BTreeSet::new(),
            ordinary_targets: BTreeSet::new(),
            callee_created_loans: BTreeSet::new(),
            caller_group_relations: Vec::new(),
            return_group_relations: Vec::new(),
            imported_cover_roles: BTreeMap::new(),
        }
    }
}

/// Collect a sorted, deduplicated group-role relation from a structural slot
/// correspondence. Each pair is `(first slot, second slot)` and produces a
/// `(first role, second role)` relation.
fn role_relation_from_slots(
    first_shape: &ContextShape,
    second_shape: &ContextShape,
    pairs: impl IntoIterator<Item = (SlotId, SlotId)>,
) -> Vec<(GroupRoleId, GroupRoleId)> {
    let mut relation = BTreeSet::new();
    for (first, second) in pairs {
        if let (Some(first), Some(second)) = (
            first_shape.group_role(first),
            second_shape.group_role(second),
        ) {
            relation.insert((first, second));
        }
    }
    relation.into_iter().collect()
}

/// Translate a coverage mask through a role relation.
///
/// The relation is a set of pairs, so several `from` roles may collapse into a
/// single `to` role (many-to-one fold) and one `from` role may expand into
/// several `to` roles (one-to-many family return). Unrelated roles are dropped
/// because the receiving body has no slot that names them.
fn translate_group_mask(mask: GroupMask, relation: &[(GroupRoleId, GroupRoleId)]) -> GroupMask {
    let mut translated = GroupMask::empty();
    for (from, to) in relation {
        if mask.contains(from.raw()) {
            if let Ok(next) = translated.with(to.raw()) {
                translated = next;
            }
        }
    }
    translated
}

/// The caller roles that a coverage mask contributes to a relation.
fn imported_group_roles(mask: GroupMask, relation: &[(GroupRoleId, GroupRoleId)]) -> BTreeSet<u32> {
    relation
        .iter()
        .filter_map(|(from, _)| mask.contains(from.raw()).then_some(from.raw()))
        .collect()
}

fn cover_mask_in(base: &BaseState, port: DomainPortId) -> Option<GroupMask> {
    let BaseState::Reachable { must, .. } = base else {
        return None;
    };
    must.iter().find_map(|fact| match fact {
        MustFact::Covers(candidate, groups) if *candidate == port => Some(*groups),
        _ => None,
    })
}

fn set_cover_in(base: &mut BaseState, port: DomainPortId, groups: GroupMask) {
    let BaseState::Reachable { must, .. } = base else {
        return;
    };
    must.retain(|fact| !matches!(fact, MustFact::Covers(candidate, _) if *candidate == port));
    if !groups.is_empty() {
        must.insert(MustFact::covers(port, groups));
    }
}

/// A structured call-boundary failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallBoundaryError {
    /// Source span of the call site, when available.
    pub span: Span,
    /// The failed boundary feature.
    pub feature: CallBoundaryFeature,
}

impl CallBoundaryError {
    /// Construct a boundary error with the call-site span.
    pub const fn new(span: Span, feature: CallBoundaryFeature) -> Self {
        Self { span, feature }
    }
}

impl fmt::Display for CallBoundaryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "call boundary error: {}", self.feature)
    }
}

impl std::error::Error for CallBoundaryError {}

/// The structured reason a call boundary failed.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CallBoundaryFeature {
    /// The argument count does not match the callee parameter count.
    ArityMismatch {
        /// Expected argument count.
        expected: usize,
        /// Supplied argument count.
        found: usize,
    },
    /// The call type arguments do not match the callee's generic parameters.
    TypeArgumentArityMismatch {
        /// Expected type-argument count.
        expected: usize,
        /// Supplied type-argument count.
        found: usize,
    },
    /// The argument slot is not definitely full.
    MissingFull {
        /// The argument slot.
        slot: SlotId,
    },
    /// The argument slot lacks ownership or package-control authority.
    MissingAuthority {
        /// The argument slot.
        slot: SlotId,
    },
    /// A `vacant` marker was supplied for a parameter without the contract.
    VacancyNotPermitted {
        /// Parameter index.
        index: usize,
    },
    /// A vacancy-permitting parameter was called without the caller opt-in.
    MissingVacancyOptIn {
        /// Parameter index.
        index: usize,
    },
    /// A local operand does not map to a prepared caller slot.
    UnknownLocal {
        /// The caller local.
        local: LocalId,
    },
    /// A destination place does not map to a prepared caller slot.
    UnknownPlace {
        /// The caller place.
        place: PlaceId,
    },
    /// A reference argument has no incoming loan target in the caller state.
    MissingReferenceTarget {
        /// The reference argument slot.
        slot: SlotId,
    },
    /// A reference target is not definitely readable.
    MissingRead {
        /// The target slot.
        slot: SlotId,
    },
    /// An exclusive reference target is not definitely writable.
    MissingWrite {
        /// The target slot.
        slot: SlotId,
    },
    /// A constant was used with a passing convention it cannot represent.
    UnsupportedConstant {
        /// The constant operand.
        constant: ConstantId,
        /// The rejected convention.
        convention: ArgumentConvention,
    },
    /// The hidden callable-environment argument is malformed.
    UnsupportedCallableEnvironment,
    /// The callable environment reference targets more than one value.
    AmbiguousCallableTarget,
    /// The call point is not a `Call` terminator or is otherwise unusable.
    UnsupportedCallPoint,
    /// The caller state has no reachable partition at the call.
    UnreachableCaller,
}

impl fmt::Display for CallBoundaryFeature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CallBoundaryFeature::ArityMismatch { expected, found } => {
                write!(f, "expected {expected} argument(s), found {found}")
            }
            CallBoundaryFeature::TypeArgumentArityMismatch { expected, found } => {
                write!(f, "expected {expected} type argument(s), found {found}")
            }
            CallBoundaryFeature::MissingFull { .. } => {
                f.write_str("the argument may be uninitialized")
            }
            CallBoundaryFeature::MissingAuthority { .. } => {
                f.write_str("the caller lacks permission to transfer the argument")
            }
            CallBoundaryFeature::VacancyNotPermitted { index } => {
                write!(
                    f,
                    "argument {index} is marked vacant but the parameter does not permit vacancy"
                )
            }
            CallBoundaryFeature::MissingVacancyOptIn { index } => {
                write!(
                    f,
                    "parameter {index} permits error vacancy but the argument is not marked vacant"
                )
            }
            CallBoundaryFeature::UnknownLocal { .. } => {
                f.write_str("the argument storage cannot be resolved")
            }
            CallBoundaryFeature::UnknownPlace { .. } => {
                f.write_str("the result storage cannot be resolved")
            }
            CallBoundaryFeature::MissingReferenceTarget { .. } => {
                f.write_str("the reference has no available target")
            }
            CallBoundaryFeature::MissingRead { .. } => {
                f.write_str("the reference target may not be readable")
            }
            CallBoundaryFeature::MissingWrite { .. } => {
                f.write_str("the reference target may not be writable")
            }
            CallBoundaryFeature::UnsupportedConstant { .. } => {
                f.write_str("the parameter requires a storage location")
            }
            CallBoundaryFeature::UnsupportedCallableEnvironment => {
                f.write_str("hidden callable-environment argument is malformed")
            }
            CallBoundaryFeature::AmbiguousCallableTarget => {
                f.write_str("callable environment reference targets multiple values")
            }
            CallBoundaryFeature::UnsupportedCallPoint => {
                f.write_str("program point does not name a supported call terminator")
            }
            CallBoundaryFeature::UnreachableCaller => {
                f.write_str("caller state has no reachable partition")
            }
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Component {
    may: BTreeSet<MayFact>,
    must: BTreeSet<MustFact>,
    slots: BTreeSet<SlotId>,
    loans: BTreeSet<LoanRoleId>,
    storage: BTreeSet<StorageRoleId>,
    allocations: BTreeSet<AllocationRoleId>,
}

impl Component {
    fn seed(slots: &BTreeSet<SlotId>, loans: &BTreeSet<LoanRoleId>) -> Self {
        let mut component = Self::default();
        component.slots.extend(slots.iter().copied());
        component.loans.extend(loans.iter().copied());
        component
    }
}

fn target_selected(target: DependencyTarget, sets: &Component) -> bool {
    match target {
        DependencyTarget::Cell(storage) => sets.storage.contains(&storage),
        DependencyTarget::Allocation(allocation) => sets.allocations.contains(&allocation),
        DependencyTarget::Loan(loan) => sets.loans.contains(&loan),
        DependencyTarget::Input(_)
        | DependencyTarget::CurrentThread
        | DependencyTarget::ThreadLocalSharing => false,
    }
}

fn include_may(fact: &MayFact, sets: &Component) -> bool {
    match fact {
        MayFact::Depends(slot, target) => {
            sets.slots.contains(slot) || target_selected(*target, sets)
        }
        MayFact::LiveLoan(loan)
        | MayFact::DropGuard(loan, _)
        | MayFact::SuspendsExclusive(loan) => sets.loans.contains(loan),
        MayFact::HeldBy(loan, slot, _) => sets.loans.contains(loan) || sets.slots.contains(slot),
        MayFact::Targets(loan, slot) => sets.loans.contains(loan) || sets.slots.contains(slot),
        MayFact::Parent(child, parent) => sets.loans.contains(child) || sets.loans.contains(parent),
        MayFact::NeedsAddress(loan, storage) => {
            sets.loans.contains(loan) || sets.storage.contains(storage)
        }
        MayFact::NeedsLifetime(loan, allocation) => {
            sets.loans.contains(loan) || sets.allocations.contains(allocation)
        }
        MayFact::RestoreOnEnd(loan, _) => sets.loans.contains(loan),
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::Outstanding(slot, _)
        | MayFact::Implementation(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => sets.slots.contains(slot),
        MayFact::MayAlias(left, right) => {
            sets.storage.contains(left) || sets.storage.contains(right)
        }
    }
}

fn add_may_roles(fact: &MayFact, sets: &mut Component) {
    match fact {
        MayFact::Depends(slot, target) => {
            sets.slots.insert(*slot);
            match target {
                DependencyTarget::Cell(storage) => {
                    sets.storage.insert(*storage);
                }
                DependencyTarget::Allocation(allocation) => {
                    sets.allocations.insert(*allocation);
                }
                DependencyTarget::Loan(loan) => {
                    sets.loans.insert(*loan);
                }
                DependencyTarget::Input(_)
                | DependencyTarget::CurrentThread
                | DependencyTarget::ThreadLocalSharing => {}
            }
        }
        MayFact::LiveLoan(loan)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::DropGuard(loan, _)
        | MayFact::RestoreOnEnd(loan, _) => {
            sets.loans.insert(*loan);
        }
        MayFact::HeldBy(loan, slot, _) | MayFact::Targets(loan, slot) => {
            sets.loans.insert(*loan);
            sets.slots.insert(*slot);
        }
        MayFact::Parent(child, parent) => {
            sets.loans.insert(*child);
            sets.loans.insert(*parent);
        }
        MayFact::NeedsAddress(loan, storage) => {
            sets.loans.insert(*loan);
            sets.storage.insert(*storage);
        }
        MayFact::NeedsLifetime(loan, allocation) => {
            sets.loans.insert(*loan);
            sets.allocations.insert(*allocation);
        }
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::Outstanding(slot, _)
        | MayFact::Implementation(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => {
            sets.slots.insert(*slot);
        }
        MayFact::MayAlias(left, right) => {
            sets.storage.insert(*left);
            sets.storage.insert(*right);
        }
    }
}

fn include_must(fact: &MustFact, sets: &Component) -> bool {
    match fact {
        MustFact::ValidStorage(storage) => sets.storage.contains(storage),
        MustFact::Full(slot)
        | MustFact::EmptyArray(slot)
        | MustFact::BoolValue(slot, _)
        | MustFact::Vacant(slot)
        | MustFact::FieldFull(slot)
        | MustFact::FieldVacant(slot)
        | MustFact::FrameCompleted(slot)
        | MustFact::Owns(slot)
        | MustFact::ControlsPackage(slot)
        | MustFact::CanRead(slot)
        | MustFact::CanWrite(slot)
        | MustFact::BelongsTo(slot, _) => sets.slots.contains(slot),
        MustFact::Separate(left, right) | MustFact::SameSource(left, right) => {
            sets.slots.contains(left) || sets.slots.contains(right)
        }
        MustFact::Covers(_, _) => false,
    }
}

fn add_must_roles(fact: &MustFact, sets: &mut Component) {
    match fact {
        MustFact::ValidStorage(storage) => {
            sets.storage.insert(*storage);
        }
        MustFact::Full(slot)
        | MustFact::EmptyArray(slot)
        | MustFact::BoolValue(slot, _)
        | MustFact::Vacant(slot)
        | MustFact::FieldFull(slot)
        | MustFact::FieldVacant(slot)
        | MustFact::FrameCompleted(slot)
        | MustFact::Owns(slot)
        | MustFact::ControlsPackage(slot)
        | MustFact::CanRead(slot)
        | MustFact::CanWrite(slot)
        | MustFact::BelongsTo(slot, _) => {
            sets.slots.insert(*slot);
        }
        MustFact::Separate(left, right) | MustFact::SameSource(left, right) => {
            sets.slots.insert(*left);
            sets.slots.insert(*right);
        }
        MustFact::Covers(_, _) => {}
    }
}

/// Facts connected to an implicitly borrowed destructor receiver. Slot and
/// loan identities are global, just as for ordinary reference parameters.
pub(super) fn receiver_component(
    base: &BaseState,
    shape: &ContextShape,
    slot: SlotId,
) -> BaseState {
    let component = collect_component(base, shape, None, &BTreeSet::from([slot]), &BTreeSet::new());
    BaseState::reachable(component.may, component.must)
}

fn collect_component(
    base: &BaseState,
    shape: &ContextShape,
    fallback: Option<&ContextShape>,
    seed_slots: &BTreeSet<SlotId>,
    seed_loans: &BTreeSet<LoanRoleId>,
) -> Component {
    let BaseState::Reachable { may, must } = base else {
        return Component::default();
    };
    let mut component = Component::seed(seed_slots, seed_loans);
    let may_facts: Vec<MayFact> = may.iter().copied().collect();
    let must_facts: Vec<MustFact> = must.iter().copied().collect();

    loop {
        let mut changed = false;
        let slots: Vec<SlotId> = component.slots.iter().copied().collect();
        for slot in slots {
            for storage in shape.footprint(slot) {
                if component.storage.insert(*storage) {
                    changed = true;
                }
            }
            for field in shape.env_field_slots(slot) {
                if component.slots.insert(*field) {
                    changed = true;
                }
                for storage in shape.footprint(*field) {
                    if component.storage.insert(*storage) {
                        changed = true;
                    }
                }
            }
            for field in shape
                .field_descendants(slot)
                .into_iter()
                .chain(shape.frame_child_slots(slot).iter().copied())
            {
                if component.slots.insert(field) {
                    changed = true;
                }
                for storage in shape.footprint(field) {
                    if component.storage.insert(*storage) {
                        changed = true;
                    }
                }
            }
            if let Some(fallback) = fallback {
                for storage in fallback.footprint(slot) {
                    if component.storage.insert(*storage) {
                        changed = true;
                    }
                }
                for field in fallback.env_field_slots(slot) {
                    if component.slots.insert(*field) {
                        changed = true;
                    }
                    for storage in fallback.footprint(*field) {
                        if component.storage.insert(*storage) {
                            changed = true;
                        }
                    }
                }
                for field in fallback.field_descendants(slot) {
                    if component.slots.insert(field) {
                        changed = true;
                    }
                    for storage in fallback.footprint(field) {
                        if component.storage.insert(*storage) {
                            changed = true;
                        }
                    }
                }
            }
        }
        for fact in &may_facts {
            // A generator body has one static internal-loan role shared by
            // every live frame instance. The role alone does not identify a
            // holder, so it must not connect sibling frames: only the holder
            // already selected by this component may contribute its facts.
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if shape.is_generator_internal_loan(*loan) && !component.slots.contains(holder) {
                    continue;
                }
            }
            if include_may(fact, &component) {
                if component.may.insert(*fact) {
                    changed = true;
                }
                let before = component.clone();
                add_may_roles(fact, &mut component);
                if component != before {
                    changed = true;
                }
            }
        }
        for fact in &must_facts {
            if include_must(fact, &component) {
                if component.must.insert(*fact) {
                    changed = true;
                }
                let before = component.clone();
                add_must_roles(fact, &mut component);
                if component != before {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    component
}

fn rename_loan(fact: MayFact, roles: &BTreeMap<LoanRoleId, LoanRoleId>) -> MayFact {
    let role = |r| roles.get(&r).copied().unwrap_or(r);
    match fact {
        MayFact::LiveLoan(l) => MayFact::LiveLoan(role(l)),
        MayFact::SuspendsExclusive(l) => MayFact::SuspendsExclusive(role(l)),
        MayFact::DropGuard(l, kind) => MayFact::DropGuard(role(l), kind),
        MayFact::HeldBy(l, s, ty) => MayFact::HeldBy(role(l), s, ty),
        MayFact::Targets(l, s) => MayFact::Targets(role(l), s),
        MayFact::Parent(c, p) => MayFact::Parent(role(c), role(p)),
        MayFact::NeedsAddress(l, s) => MayFact::NeedsAddress(role(l), s),
        MayFact::NeedsLifetime(l, a) => MayFact::NeedsLifetime(role(l), a),
        MayFact::RestoreOnEnd(l, r) => MayFact::RestoreOnEnd(role(l), r),
        MayFact::Depends(s, DependencyTarget::Loan(l)) => {
            MayFact::Depends(s, DependencyTarget::Loan(role(l)))
        }
        other => other,
    }
}

fn rename_component_with_roles(
    component: &Component,
    slots: &BTreeMap<SlotId, SlotId>,
    storage: &BTreeMap<StorageRoleId, StorageRoleId>,
    allocations: &BTreeMap<AllocationRoleId, AllocationRoleId>,
) -> Component {
    let rename_slot = |slot: SlotId| slots.get(&slot).copied().unwrap_or(slot);
    let rename_storage = |role: StorageRoleId| storage.get(&role).copied().unwrap_or(role);
    let rename_allocation =
        |role: AllocationRoleId| allocations.get(&role).copied().unwrap_or(role);
    let rename_target = |target: DependencyTarget| match target {
        DependencyTarget::Cell(role) => DependencyTarget::Cell(rename_storage(role)),
        DependencyTarget::Allocation(role) => DependencyTarget::Allocation(rename_allocation(role)),
        DependencyTarget::Loan(role) => DependencyTarget::Loan(role),
        DependencyTarget::Input(port) => DependencyTarget::Input(port),
        DependencyTarget::CurrentThread | DependencyTarget::ThreadLocalSharing => target,
    };
    let may = component
        .may
        .iter()
        .copied()
        .map(|fact| match fact {
            MayFact::Depends(slot, target) => {
                MayFact::depends(rename_slot(slot), rename_target(target))
            }
            MayFact::HeldBy(loan, slot, covered) => {
                MayFact::HeldBy(loan, rename_slot(slot), covered)
            }
            MayFact::Targets(loan, slot) => MayFact::targets(loan, rename_slot(slot)),
            MayFact::NeedsAddress(loan, role) => MayFact::needs_address(loan, rename_storage(role)),
            MayFact::NeedsLifetime(loan, role) => {
                MayFact::needs_lifetime(loan, rename_allocation(role))
            }
            MayFact::Cardinality(slot, class) => MayFact::cardinality(rename_slot(slot), class),
            MayFact::Initialization(slot, alternative) => {
                MayFact::initialization(rename_slot(slot), alternative)
            }
            MayFact::FieldInitialization(slot, alternative) => {
                MayFact::field_initialization(rename_slot(slot), alternative)
            }
            MayFact::MayAlias(left, right) => {
                MayFact::may_alias(rename_storage(left), rename_storage(right))
            }
            MayFact::Outstanding(slot, obligation) => {
                MayFact::Outstanding(rename_slot(slot), obligation)
            }
            MayFact::Implementation(slot, implementation) => {
                MayFact::implementation(rename_slot(slot), implementation)
            }
            MayFact::FamilyMemberMoved(slot, key) => {
                MayFact::family_member_moved(rename_slot(slot), key)
            }
            MayFact::CursorMemberMoved(slot, cursor) => {
                MayFact::cursor_member_moved(rename_slot(slot), cursor)
            }
            other => other,
        })
        .collect();
    let must = component
        .must
        .iter()
        .copied()
        .map(|fact| match fact {
            MustFact::ValidStorage(role) => MustFact::valid_storage(rename_storage(role)),
            MustFact::Full(slot) => MustFact::full(rename_slot(slot)),
            MustFact::EmptyArray(slot) => MustFact::EmptyArray(rename_slot(slot)),
            MustFact::BoolValue(slot, value) => MustFact::BoolValue(rename_slot(slot), value),
            MustFact::Vacant(slot) => MustFact::vacant(rename_slot(slot)),
            MustFact::FieldFull(slot) => MustFact::field_full(rename_slot(slot)),
            MustFact::FieldVacant(slot) => MustFact::field_vacant(rename_slot(slot)),
            MustFact::FrameCompleted(slot) => MustFact::frame_completed(rename_slot(slot)),
            MustFact::Owns(slot) => MustFact::owns(rename_slot(slot)),
            MustFact::ControlsPackage(slot) => MustFact::controls_package(rename_slot(slot)),
            MustFact::CanRead(slot) => MustFact::can_read(rename_slot(slot)),
            MustFact::CanWrite(slot) => MustFact::can_write(rename_slot(slot)),
            MustFact::Separate(left, right) => {
                MustFact::separate(rename_slot(left), rename_slot(right))
            }
            MustFact::BelongsTo(slot, port) => MustFact::belongs_to(rename_slot(slot), port),
            MustFact::SameSource(left, right) => {
                MustFact::same_source(rename_slot(left), rename_slot(right))
            }
            other => other,
        })
        .collect();
    Component {
        may,
        must,
        slots: component
            .slots
            .iter()
            .map(|slot| rename_slot(*slot))
            .collect(),
        loans: component.loans.clone(),
        storage: component
            .storage
            .iter()
            .map(|role| rename_storage(*role))
            .collect(),
        allocations: component
            .allocations
            .iter()
            .map(|role| rename_allocation(*role))
            .collect(),
    }
}

fn may_mentions(
    fact: &MayFact,
    slots: &BTreeSet<SlotId>,
    loans: &BTreeSet<LoanRoleId>,
    storage: &BTreeSet<StorageRoleId>,
    allocations: &BTreeSet<AllocationRoleId>,
) -> bool {
    match fact {
        MayFact::Depends(slot, target) => {
            slots.contains(slot)
                || match target {
                    DependencyTarget::Cell(role) => storage.contains(role),
                    DependencyTarget::Allocation(role) => allocations.contains(role),
                    DependencyTarget::Loan(role) => loans.contains(role),
                    DependencyTarget::Input(_)
                    | DependencyTarget::CurrentThread
                    | DependencyTarget::ThreadLocalSharing => false,
                }
        }
        MayFact::LiveLoan(loan)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::DropGuard(loan, _)
        | MayFact::RestoreOnEnd(loan, _) => loans.contains(loan),
        MayFact::HeldBy(loan, slot, _) | MayFact::Targets(loan, slot) => {
            loans.contains(loan) || slots.contains(slot)
        }
        MayFact::Parent(child, parent) => loans.contains(child) || loans.contains(parent),
        MayFact::NeedsAddress(loan, role) => loans.contains(loan) || storage.contains(role),
        MayFact::NeedsLifetime(loan, role) => loans.contains(loan) || allocations.contains(role),
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::Outstanding(slot, _)
        | MayFact::Implementation(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => slots.contains(slot),
        MayFact::MayAlias(left, right) => storage.contains(left) || storage.contains(right),
    }
}

fn must_mentions(
    fact: &MustFact,
    slots: &BTreeSet<SlotId>,
    storage: &BTreeSet<StorageRoleId>,
) -> bool {
    match fact {
        MustFact::ValidStorage(role) => storage.contains(role),
        MustFact::Full(slot)
        | MustFact::EmptyArray(slot)
        | MustFact::BoolValue(slot, _)
        | MustFact::Vacant(slot)
        | MustFact::FieldFull(slot)
        | MustFact::FieldVacant(slot)
        | MustFact::FrameCompleted(slot)
        | MustFact::Owns(slot)
        | MustFact::ControlsPackage(slot)
        | MustFact::CanRead(slot)
        | MustFact::CanWrite(slot)
        | MustFact::BelongsTo(slot, _) => slots.contains(slot),
        MustFact::Separate(left, right) | MustFact::SameSource(left, right) => {
            slots.contains(left) || slots.contains(right)
        }
        MustFact::Covers(_, _) => false,
    }
}

fn remove_roles(
    state: &mut AbstractState,
    slots: &BTreeSet<SlotId>,
    loans: &BTreeSet<LoanRoleId>,
    storage: &BTreeSet<StorageRoleId>,
    allocations: &BTreeSet<AllocationRoleId>,
) {
    let keys: Vec<_> = state.iter().map(|(key, _)| key.clone()).collect();
    for key in keys {
        if let Some(BaseState::Reachable { may, must }) = state.get_mut(&key) {
            may.retain(|fact| !may_mentions(fact, slots, loans, storage, allocations));
            must.retain(|fact| !must_mentions(fact, slots, storage));
            let mut base = BaseState::reachable(std::mem::take(may), std::mem::take(must));
            base.normalize();
            if base.is_unreachable() {
                state.remove(&key);
            } else if let Some(slot) = state.get_mut(&key) {
                *slot = base;
            }
        }
    }
}

/// Follow an ended loan up to the nearest surviving ancestor loan.
///
/// A reborrow argument forms a child loan of the caller's reference loan. The
/// callee can return a fresh descendant of that argument loan; when the
/// argument loan ends with the call, the returned descendant must remain a
/// child of the caller's surviving parent so parent access stays suspended.
fn surviving_loan_ancestor(
    loan: LoanRoleId,
    ended_parent: &BTreeMap<LoanRoleId, LoanRoleId>,
) -> LoanRoleId {
    let mut current = loan;
    let mut seen = BTreeSet::new();
    while let Some(parent) = ended_parent.get(&current).copied() {
        if !seen.insert(current) {
            break;
        }
        current = parent;
    }
    current
}

fn filter_component(
    component: &Component,
    mapping: &CallMapping,
    return_loans: &BTreeSet<LoanRoleId>,
    ended_parent: &BTreeMap<LoanRoleId, LoanRoleId>,
    preserve_slots: &BTreeSet<SlotId>,
    preserve_storage: &BTreeSet<StorageRoleId>,
    preserve_allocations: &BTreeSet<AllocationRoleId>,
) -> Component {
    let remove_slots: BTreeSet<SlotId> = mapping
        .callee_local_roles
        .difference(preserve_slots)
        .copied()
        .collect();
    let remove_storage: BTreeSet<StorageRoleId> = mapping
        .callee_local_storage
        .difference(preserve_storage)
        .copied()
        .collect();
    let remove_allocations: BTreeSet<AllocationRoleId> = mapping
        .callee_local_allocations
        .difference(preserve_allocations)
        .copied()
        .collect();
    let remove_slots = &remove_slots;
    let remove_storage = &remove_storage;
    let remove_allocations = &remove_allocations;
    let no_loans = BTreeSet::new();
    let may = component
        .may
        .iter()
        .copied()
        .map(|fact| match fact {
            MayFact::Parent(child, parent) => {
                MayFact::Parent(child, surviving_loan_ancestor(parent, ended_parent))
            }
            other => other,
        })
        .filter(|fact| {
            if may_mentions(
                fact,
                remove_slots,
                &no_loans,
                remove_storage,
                remove_allocations,
            ) {
                return false;
            }
            match fact {
                MayFact::LiveLoan(loan)
                | MayFact::SuspendsExclusive(loan)
                | MayFact::DropGuard(loan, _)
                | MayFact::RestoreOnEnd(loan, _)
                | MayFact::HeldBy(loan, _, _)
                | MayFact::Targets(loan, _)
                | MayFact::NeedsAddress(loan, _)
                | MayFact::NeedsLifetime(loan, _) => {
                    !mapping.callee_local_loans.contains(loan) || return_loans.contains(loan)
                }
                MayFact::Parent(child, parent) => {
                    (!mapping.callee_local_loans.contains(child) || return_loans.contains(child))
                        && (!mapping.callee_local_loans.contains(parent)
                            || return_loans.contains(parent))
                }
                _ => true,
            }
        })
        .collect();
    let must = component
        .must
        .iter()
        .copied()
        .filter(|fact| !must_mentions(fact, remove_slots, remove_storage))
        .collect();
    Component {
        may,
        must,
        slots: component.slots.clone(),
        loans: component.loans.clone(),
        storage: component.storage.clone(),
        allocations: component.allocations.clone(),
    }
}

fn preserve_sets(
    caller_shape: &ContextShape,
    slots: impl IntoIterator<Item = SlotId>,
) -> (
    BTreeSet<SlotId>,
    BTreeSet<StorageRoleId>,
    BTreeSet<AllocationRoleId>,
) {
    let slots: BTreeSet<SlotId> = slots.into_iter().collect();
    let storage: BTreeSet<StorageRoleId> = slots
        .iter()
        .flat_map(|slot| caller_shape.footprint(*slot).iter().copied())
        .collect();
    let allocations: BTreeSet<AllocationRoleId> = storage
        .iter()
        .filter_map(|role| caller_shape.storage_allocation(*role))
        .collect();
    (slots, storage, allocations)
}

fn insert_component(
    state: &mut AbstractState,
    key: &crate::analysis::partitions::PartitionKey,
    component: &Component,
) {
    state.insert_reachable(key.clone());
    if let Some(base) = state.get_mut(key) {
        for fact in &component.may {
            base.insert_may(*fact);
        }
        for fact in &component.must {
            base.insert_must(*fact);
        }
    }
}

fn span_at(body: &TypedBody, point: ProgramPoint) -> Span {
    body.point_ref(point)
        .map(|point| match point {
            crate::mir::PointRef::Operation(operation) => operation.source.primary,
            crate::mir::PointRef::Terminator(terminator) => terminator.source.primary,
        })
        .unwrap_or_else(Span::synthetic)
}

fn call_destination(body: &TypedBody, point: ProgramPoint) -> Option<PlaceId> {
    match body.terminator_at(point)?.kind {
        TerminatorKind::Call { destination, .. } => Some(destination),
        _ => None,
    }
}

pub(super) fn reference_targets(state: &AbstractState, slot: SlotId) -> BTreeSet<SlotId> {
    let mut loans = BTreeSet::new();
    let mut targets = BTreeSet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if *holder == slot {
                    loans.insert(*loan);
                }
            }
        }
    }
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::Targets(loan, target) = fact {
                if loans.contains(loan) {
                    targets.insert(*target);
                }
            }
        }
    }
    targets
}

/// True when `slot` holds an exclusive loan that targets `target`.
fn exclusive_reference_target(state: &AbstractState, slot: SlotId, target: SlotId) -> bool {
    let mut exclusive_loans = BTreeSet::new();
    for (_, base) in state.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if *holder == slot {
                    exclusive_loans.insert(*loan);
                }
            }
        }
    }
    if exclusive_loans.is_empty() {
        return false;
    }
    state.iter().any(|(_, base)| {
        base.may().is_some_and(|may| {
            may.iter()
                .any(|fact| matches!(fact, MayFact::Targets(loan, slot) if exclusive_loans.contains(loan) && *slot == target))
        })
    })
}

fn guaranteed(check: FactCheck) -> bool {
    check.is_guaranteed()
}

fn target_definitely_full(shape: &ContextShape, state: &AbstractState, slot: SlotId) -> bool {
    if shape.is_field_slot(slot) {
        guaranteed(super::query::definitely_field_full(state, slot))
    } else {
        guaranteed(definitely_full(state, slot))
    }
}

fn callee_role_sets(
    callee: &PreparedBodyShape,
) -> (
    BTreeSet<SlotId>,
    BTreeSet<StorageRoleId>,
    BTreeSet<LoanRoleId>,
    BTreeSet<AllocationRoleId>,
) {
    let slots: BTreeSet<SlotId> = callee
        .local_slots
        .values()
        .copied()
        .chain(callee.parameter_slots.iter().copied())
        .chain(std::iter::once(callee.return_slot))
        .flat_map(|root| super::transfer::subtree_slots(&callee.shape, root))
        .collect();
    let mut storage: BTreeSet<StorageRoleId> = callee
        .shape
        .slot_footprints()
        .values()
        .flatten()
        .copied()
        .collect();
    let mut allocations: BTreeSet<AllocationRoleId> = callee
        .shape
        .storage_allocations()
        .values()
        .copied()
        .collect();
    let mut loans = BTreeSet::new();
    for roles in callee.shape.borrows().values() {
        loans.insert(roles.loan);
        storage.extend(roles.storage.iter().copied());
        allocations.insert(roles.allocation);
    }
    for roles in callee.shape.matrix_roles_map().values() {
        loans.extend(roles.domain_loans.iter().copied());
        loans.extend(roles.element_loans.iter().copied());
        storage.extend(roles.storage.iter().copied());
        allocations.insert(roles.allocation);
    }
    for roles in callee.shape.split_at_roles_map().values() {
        loans.insert(roles.prefix_loan);
        loans.insert(roles.suffix_loan);
        allocations.insert(roles.allocation);
    }
    // The prepared role for a literal names program-lifetime storage.
    for literal in callee
        .shape
        .borrows()
        .values()
        .filter(|roles| roles.static_target.is_some())
    {
        for role in &literal.storage {
            storage.remove(role);
        }
        allocations.remove(&literal.allocation);
    }
    (slots, storage, loans, allocations)
}

/// Whether one prepared parameter carries the explicit vacancy contract.
fn parameter_permits_vacancy(callee: &PreparedBodyShape, index: usize) -> bool {
    let port = BoundaryPortId::from_u32(u32::try_from(index).unwrap_or(u32::MAX));
    callee
        .shape
        .exit_obligations()
        .iter()
        .any(|obligation| obligation.port == port && obligation.kind == ExitObligationKind::Vacant)
}

/// Drop loans that are held only by a caller role outside the value being
/// passed. A by-value argument does not import a separate caller reference that
/// merely targets it; a reference field inside the moved value is held by a
/// descendant slot and therefore stays in the component.
fn prune_external_value_loans(
    component: &mut Component,
    caller_shape: &ContextShape,
    argument: SlotId,
) -> bool {
    let mut allowed: BTreeSet<SlotId> = BTreeSet::new();
    allowed.insert(argument);
    allowed.extend(caller_shape.frame_storage_subtree_slots(argument));
    allowed.extend(caller_shape.field_descendants(argument));
    allowed.extend(caller_shape.env_field_slots(argument).iter().copied());
    let mut external = BTreeSet::new();
    for fact in &component.may {
        if let MayFact::HeldBy(loan, holder, _) = fact {
            if allowed.contains(holder) {
                continue;
            }
            let held_inside = component.may.iter().any(|candidate| {
                matches!(candidate, MayFact::HeldBy(candidate_loan, holder, _)
                    if candidate_loan == loan && allowed.contains(holder))
            });
            let targets_argument = component.may.iter().any(|candidate| {
                matches!(candidate, MayFact::Targets(candidate_loan, target)
                    if candidate_loan == loan && *target == argument)
            });
            if !held_inside && component.may.iter().any(|fact| matches!(fact,
                MayFact::Targets(candidate, target) if *candidate == *loan
                    && allowed.contains(target)
                    && (caller_shape.is_owned_array_slot(argument) || caller_shape.is_box_slot(argument))
            )) {
                return false;
            }
            if !held_inside && targets_argument {
                external.insert(*loan);
            }
        }
    }
    if external.is_empty() {
        return true;
    }
    component
        .may
        .retain(|fact| !fact_mentions_loans(fact, &external));
    component.loans.retain(|loan| !external.contains(loan));
    true
}

/// Enter a direct call and produce the callee entry state plus its inverse map.
///
/// The caller state is transformed partition by partition. Every argument's
/// connected boundary component is copied, with only the mapped argument slot
/// renamed to the formal parameter slot. All other role IDs are shared verbatim.
#[allow(clippy::too_many_arguments)]
pub fn enter_call(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, CallMapping), CallBoundaryError> {
    let (callee_entry, _caller_suspended, mapping) = enter_call_with_suspended(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        arguments,
        type_args,
    )?;
    Ok((callee_entry, mapping))
}

/// Enter a direct call and return the callee entry state, the suspended caller
/// state, and the inverse mapping.
///
/// The suspended caller state has each argument slot's value and held-loan
/// facts removed while unrelated target access and restoration obligations stay
/// in place. The solver registers this state in a waiter and later replaces the
/// affected component with [`apply_exit`].
#[allow(clippy::too_many_arguments)]
pub fn enter_call_with_suspended(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping), CallBoundaryError> {
    let span = span_at(body, point);
    if arguments.len() != callee.parameter_slots.len() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::ArityMismatch {
                expected: callee.parameter_slots.len(),
                found: arguments.len(),
            },
        ));
    }
    if type_args.len() != callee.generic_params.len() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::TypeArgumentArityMismatch {
                expected: callee.generic_params.len(),
                found: type_args.len(),
            },
        ));
    }
    let destination = call_destination(body, point)
        .ok_or_else(|| CallBoundaryError::new(span, CallBoundaryFeature::UnsupportedCallPoint))?;
    let destination_slot = body
        .place(destination)
        .and_then(|place| caller_shape.slot_for_place(destination, place))
        .ok_or_else(|| {
            CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnknownPlace { place: destination },
            )
        })?;
    if caller_state.is_unreachable() {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::UnreachableCaller,
        ));
    }

    let (callee_slots, callee_storage, callee_loans, callee_allocations) = callee_role_sets(callee);
    let mut parameter_pairs = Vec::new();
    let mut argument_targets = Vec::new();
    let mut argument_slots = Vec::new();
    let mut consumed_argument_slots: BTreeSet<SlotId> = BTreeSet::new();
    let mut shared_storage = BTreeSet::new();
    let mut shared_loans = BTreeSet::new();
    let mut shared_loan_modes: BTreeMap<LoanRoleId, RefMode> = BTreeMap::new();
    let mut entry_loan_aliases = BTreeMap::new();
    let mut suspended_ancestors = BTreeSet::new();
    let mut shared_targets = BTreeSet::new();
    let mut target_offsets: BTreeMap<SlotId, Option<u64>> = BTreeMap::new();
    let mut vacant_targets = BTreeSet::new();
    let mut ordinary_targets = BTreeSet::new();
    let mut shared_slices = BTreeMap::new();
    let mut partial_shared_views = BTreeSet::new();
    let mut caller_group_relations: BTreeSet<(GroupRoleId, GroupRoleId)> = BTreeSet::new();
    let mut argument_ports: BTreeSet<DomainPortId> = BTreeSet::new();
    let mut reference_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>> = BTreeMap::new();
    let mut callee_entry = AbstractState::new();
    let mut caller_suspended = caller_state.clone();
    let keys: Vec<_> = caller_state.iter().map(|(key, _)| key.clone()).collect();
    // The callee sees incoming lengths, but retaining an old empty-array
    // guarantee in the suspended caller can hide subsequent iterations.
    // Closures and generator frames can also write through held references.
    for key in &keys {
        if let Some(BaseState::Reachable { may, must }) = caller_suspended.get_mut(key) {
            must.retain(|fact| match fact {
                MustFact::EmptyArray(slot) => !may
                    .iter()
                    .any(|f| matches!(f, MayFact::Targets(_, target) if target == slot)),
                _ => true,
            });
        }
        callee_entry.insert_reachable(key.clone());
    }

    for (index, argument) in arguments.iter().enumerate() {
        let parameter = callee.parameter_slots[index];
        let parameter_writable =
            callee.writable_slots.contains(&parameter) || callee.shape.slot_writable(parameter);
        let parameter_mode = callee.parameter_modes[index].or_else(|| {
            match callee.shape.slot_convention(parameter) {
                Some(crate::analysis::shape::OwnershipConvention::Reference) => {
                    Some(RefMode::Shared)
                }
                _ => None,
            }
        });
        let convention_mode = argument.convention.reference_mode().or(parameter_mode);
        let permits_vacancy = parameter_permits_vacancy(callee, index);
        if argument.convention.is_vacant() && !permits_vacancy {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::VacancyNotPermitted { index },
            ));
        }
        if !argument.convention.is_vacant() && permits_vacancy {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingVacancyOptIn { index },
            ));
        }
        let reference_mode = argument.convention.reference_mode().or_else(|| {
            argument
                .convention
                .is_vacant()
                .then_some(parameter_mode)
                .flatten()
        });

        let mut seed = BTreeSet::new();
        seed.insert(MustFact::full(parameter));
        seed.insert(MustFact::owns(parameter));
        seed.insert(MustFact::can_read(parameter));
        if parameter_writable || matches!(convention_mode, Some(RefMode::Exclusive)) {
            seed.insert(MustFact::can_write(parameter));
        }
        for key in &keys {
            callee_entry.insert_reachable(key.clone());
            if let Some(base) = callee_entry.get_mut(key) {
                for fact in &seed {
                    base.insert_must(*fact);
                }
                // The caller proved the whole argument full. A coarse caller
                // path may not have propagated every child field fact, so seed
                // the callee's declared inline fields from the callee shape.
                for field in callee.shape.field_descendants(parameter) {
                    // Only the active variant has payload storage. The argument
                    // component below supplies presence for its active payload.
                    if callee
                        .shape
                        .field_path(field)
                        .is_some_and(|path| path.steps.iter().any(|step| step.variant().is_some()))
                    {
                        continue;
                    }
                    base.insert_must(MustFact::field_full(field));
                    base.insert_must(MustFact::can_read(field));
                    for storage in callee.shape.footprint(field) {
                        base.insert_must(MustFact::valid_storage(*storage));
                    }
                }
            }
        }

        let operand = argument.operand;
        let local = match operand {
            Operand::Constant(constant) => {
                if argument.convention.reference_mode().is_some() {
                    return Err(CallBoundaryError::new(
                        span,
                        CallBoundaryFeature::UnsupportedConstant {
                            constant,
                            convention: argument.convention,
                        },
                    ));
                }
                continue;
            }
            Operand::Local(local) => local,
        };
        let argument_slot = caller_shape.direct_local_slot(local).ok_or_else(|| {
            CallBoundaryError::new(span, CallBoundaryFeature::UnknownLocal { local })
        })?;

        if !guaranteed(definitely_full(caller_state, argument_slot)) {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingFull {
                    slot: argument_slot,
                },
            ));
        }
        if !guaranteed(has_access(caller_state, argument_slot, AccessKind::Own))
            && !guaranteed(has_access(caller_state, argument_slot, AccessKind::Control))
        {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::MissingAuthority {
                    slot: argument_slot,
                },
            ));
        }

        let mut targets = reference_targets(caller_state, argument_slot);
        let mut partial_views = BTreeSet::new();
        if let Some(mode) = reference_mode {
            if targets.is_empty() && matches!(mode, RefMode::Exclusive) {
                return Err(CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::MissingReferenceTarget {
                        slot: argument_slot,
                    },
                ));
            }
            for target in &targets {
                if !target_definitely_full(caller_shape, caller_state, *target) {
                    let ranges = (mode == RefMode::Shared)
                        .then(|| {
                            shared_slice_ranges(
                                caller_shape,
                                body,
                                caller_state,
                                argument_slot,
                                *target,
                            )
                        })
                        .flatten();
                    if let Some(ranges) = ranges {
                        shared_slices.extend(ranges);
                        partial_views.insert(*target);
                    } else {
                        return Err(CallBoundaryError::new(
                            span,
                            CallBoundaryFeature::MissingFull { slot: *target },
                        ));
                    }
                }
                match mode {
                    RefMode::Shared => {
                        if !guaranteed(has_access(caller_state, *target, AccessKind::Read))
                            && !exclusive_reference_target(caller_state, argument_slot, *target)
                        {
                            return Err(CallBoundaryError::new(
                                span,
                                CallBoundaryFeature::MissingRead { slot: *target },
                            ));
                        }
                    }
                    RefMode::Exclusive => {
                        // An exclusive reference argument holds the target's
                        // write authority itself: forming `&mut x` removed the
                        // caller's direct `CanWrite(x)`. The incoming loan is
                        // the capability being passed, so requiring direct
                        // target write access here would reject every valid
                        // `&mut` argument. The loan and target-full checks above
                        // already establish the capability.
                        if !guaranteed(has_access(caller_state, *target, AccessKind::Write))
                            && !exclusive_reference_target(caller_state, argument_slot, *target)
                        {
                            return Err(CallBoundaryError::new(
                                span,
                                CallBoundaryFeature::MissingWrite { slot: *target },
                            ));
                        }
                    }
                }
            }
        } else {
            targets = caller_shape
                .field_descendants(argument_slot)
                .into_iter()
                .filter(|field| {
                    caller_shape.slot_convention(*field)
                        == Some(super::shape::OwnershipConvention::Reference)
                })
                .flat_map(|field| reference_targets(caller_state, field))
                .collect();
        }

        parameter_pairs.push((argument_slot, parameter));
        argument_targets.push(targets.clone());
        argument_slots.push(argument_slot);
        shared_targets.extend(targets.iter().copied());
        if reference_mode == Some(RefMode::Exclusive) {
            let offset = super::shape::common_view_offset(
                caller_state
                    .iter()
                    .filter_map(|(_, base)| base.may())
                    .map(|may| caller_shape.view_offset(body, argument_slot, may)),
            );
            for target in &targets {
                target_offsets
                    .entry(*target)
                    .and_modify(|previous| {
                        if *previous != offset {
                            *previous = None;
                        }
                    })
                    .or_insert(offset);
            }
        }
        if argument.convention.is_vacant() {
            vacant_targets.extend(targets.iter().copied());
        } else {
            ordinary_targets.extend(targets.difference(&partial_views).copied());
        }
        partial_shared_views.extend(partial_views);
        let mut rename: BTreeMap<SlotId, SlotId> = BTreeMap::from([(argument_slot, parameter)]);
        let mut storage_rename: BTreeMap<StorageRoleId, StorageRoleId> = BTreeMap::new();
        let mut allocation_rename: BTreeMap<AllocationRoleId, AllocationRoleId> = BTreeMap::new();
        for (index, caller_field) in caller_shape
            .env_field_slots(argument_slot)
            .iter()
            .copied()
            .enumerate()
        {
            let Some(callee_field) = callee.shape.env_field_slots(parameter).get(index).copied()
            else {
                break;
            };
            rename.insert(caller_field, callee_field);
            if let (Some(caller_storage), Some(callee_storage)) = (
                caller_shape
                    .env_field_storage(argument_slot)
                    .get(index)
                    .copied(),
                callee
                    .shape
                    .env_field_storage(parameter)
                    .get(index)
                    .copied(),
            ) {
                storage_rename.insert(caller_storage, callee_storage);
                if let (Some(caller_allocation), Some(callee_allocation)) = (
                    caller_shape
                        .env_field_allocations(argument_slot)
                        .get(index)
                        .copied(),
                    callee
                        .shape
                        .env_field_allocations(parameter)
                        .get(index)
                        .copied(),
                ) {
                    allocation_rename.insert(caller_allocation, callee_allocation);
                }
            }
        }

        map_env_field_pair(
            caller_shape,
            argument_slot,
            &callee.shape,
            parameter,
            &mut rename,
            &mut storage_rename,
            &mut allocation_rename,
        );
        for (caller_field, callee_field) in
            field_pairs_between(caller_shape, argument_slot, &callee.shape, parameter)
        {
            if caller_field == argument_slot {
                continue;
            }
            rename.insert(caller_field, callee_field);
            for (caller_storage, callee_storage) in caller_shape
                .footprint(caller_field)
                .iter()
                .copied()
                .zip(callee.shape.footprint(callee_field).iter().copied())
            {
                storage_rename.insert(caller_storage, callee_storage);
                if let (Some(caller_allocation), Some(callee_allocation)) = (
                    caller_shape.storage_allocation(caller_storage),
                    callee.shape.storage_allocation(callee_storage),
                ) {
                    allocation_rename.insert(caller_allocation, callee_allocation);
                }
            }
            map_env_field_pair(
                caller_shape,
                caller_field,
                &callee.shape,
                callee_field,
                &mut rename,
                &mut storage_rename,
                &mut allocation_rename,
            );
        }

        // Structural argument positions establish the caller/callee group-role
        // relation. Many caller groups may fold into one callee family role and
        // one caller role may be witnessed at several callee positions, so the
        // relation is kept as a sorted set of pairs rather than a bijection.
        caller_group_relations.extend(role_relation_from_slots(
            caller_shape,
            &callee.shape,
            rename.iter().map(|(caller, callee)| (*caller, *callee)),
        ));
        // Many-to-one fold: a caller argument may carry several prepared
        // groups while the callee formal is a single family slot. Fold the
        // caller groups that have no structural callee counterpart into the
        // parameter's own group role.
        if let Some(family) = callee.shape.group_role(parameter) {
            let mapped: BTreeSet<GroupRoleId> = caller_group_relations
                .iter()
                .map(|(caller, _)| *caller)
                .collect();
            let mut folded = Vec::new();
            for caller_slot in rename.keys() {
                if let Some(role) = caller_shape.group_role(*caller_slot) {
                    if !mapped.contains(&role) {
                        folded.push((role, family));
                    }
                }
            }
            caller_group_relations.extend(folded);
        }

        for key in &keys {
            let Some(base) = caller_state.get(key) else {
                continue;
            };
            let seed_slots: BTreeSet<SlotId> = std::iter::once(argument_slot).collect();
            let seed_loans: BTreeSet<LoanRoleId> = BTreeSet::new();
            let mut component =
                collect_component(base, caller_shape, None, &seed_slots, &seed_loans);
            // Matrix coverage requires one domain for every possible choice
            // of a parameter. Keep scalar parameters abstract in these bodies.
            if !callee.shape.matrix_roles_map().is_empty() {
                component.must.retain(
                    |fact| !matches!(fact, MustFact::BoolValue(slot, _) if *slot == argument_slot),
                );
            }
            if reference_mode.is_none()
                && !prune_external_value_loans(&mut component, caller_shape, argument_slot)
            {
                return Err(CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::MissingAuthority {
                        slot: argument_slot,
                    },
                ));
            }
            let mut entry_rename = BTreeMap::new();
            if reference_mode == Some(RefMode::Exclusive) {
                let incoming: Vec<_> = component
                    .may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::HeldBy(loan, holder, _) if *holder == argument_slot => Some(*loan),
                        _ => None,
                    })
                    .collect();
                if let [child] = incoming.as_slice() {
                    let mut ancestors = BTreeSet::new();
                    let mut root = *child;
                    while let Some(parent) = component.may.iter().find_map(|fact| match fact {
                        MayFact::Parent(c, p) if *c == root => Some(*p),
                        _ => None,
                    }) {
                        if parent == *child || !ancestors.insert(parent) {
                            break;
                        }
                        root = parent;
                    }
                    let overlaps_activation = component.may.iter().any(|fact| {
                        matches!(fact,
                        MayFact::HeldBy(l, h, _) if ancestors.contains(l) && callee_slots.contains(h))
                    });
                    if overlaps_activation && !callee_loans.contains(&root) {
                        // The parent holders belong to earlier activations. The
                        // callee sees the grant passed through this argument.
                        let requirements: Vec<_> = component
                            .may
                            .iter()
                            .filter_map(|fact| match fact {
                                MayFact::NeedsAddress(loan, role) if *loan == root => {
                                    Some(MayFact::needs_address(*child, *role))
                                }
                                MayFact::NeedsLifetime(loan, role) if *loan == root => {
                                    Some(MayFact::needs_lifetime(*child, *role))
                                }
                                _ => None,
                            })
                            .collect();
                        component
                            .may
                            .retain(|f| !fact_mentions_loans(f, &ancestors)
                                && !matches!(f, MayFact::NeedsAddress(loan, _) | MayFact::NeedsLifetime(loan, _) if loan == child));
                        component.may.extend(requirements);
                        // Recompute reachability after removing the parent
                        // chain. Its local holders belong to the suspended call.
                        component = collect_component(
                            &BaseState::reachable(component.may, component.must),
                            caller_shape,
                            None,
                            &seed_slots,
                            &seed_loans,
                        );
                        suspended_ancestors.extend(ancestors);
                        entry_rename.insert(*child, root);
                        entry_loan_aliases.insert(root, *child);
                        shared_loan_modes.insert(root, RefMode::Exclusive);
                    }
                }
            }
            for fact in &component.must {
                if let MustFact::BelongsTo(_, port) = fact {
                    argument_ports.insert(*port);
                }
            }
            // A reference argument transfers a referent whose group role lives
            // in the caller vocabulary. The callee may re-derive a view of it,
            // so the role is recorded for exit bookkeeping even when there is
            // no callee slot that structurally names the same group.
            if reference_mode.is_some() {
                for fact in &component.must {
                    if let MustFact::BelongsTo(slot, port) = fact {
                        if let Some(role) = caller_shape.group_role(*slot) {
                            reference_cover_roles
                                .entry(*port)
                                .or_default()
                                .insert(role.raw());
                        }
                    }
                }
            }
            shared_storage.extend(component.storage.iter().copied());
            shared_loans.extend(component.loans.iter().copied());
            if let Some(mode) = reference_mode {
                // A connected component can reach other arguments through
                // stored references. Only the argument's own grants have
                // its mode. Preserve the modes of unrelated loans.
                for fact in &component.may {
                    if let MayFact::HeldBy(loan, holder, _) = fact {
                        if *holder == argument_slot {
                            shared_loan_modes.insert(*loan, mode);
                        } else if let Some(known) = caller_shape.loan_mode(*loan) {
                            shared_loan_modes.entry(*loan).or_insert(known);
                        }
                    }
                }
            }
            let mut renamed = rename_component_with_roles(
                &component,
                &rename,
                &storage_rename,
                &allocation_rename,
            );
            summarize_unmapped_fields(caller_shape, base, &rename, &mut renamed.may);
            if !entry_rename.is_empty() {
                renamed.may = renamed
                    .may
                    .into_iter()
                    .map(|f| rename_loan(f, &entry_rename))
                    .collect();
            }
            insert_component(&mut callee_entry, key, &renamed);
        }

        // A shared reference passed from a caller binding is copied: the
        // binding survives the call. A shared reference passed from a
        // compiler temporary is consumed with the call and must not survive as
        // a phantom holder. Exclusive references and ordinary values are moved
        // out of the caller in both cases.
        let shared_binding = matches!(argument.convention.reference_mode(), Some(RefMode::Shared))
            && !caller_shape.slot_is_temporary(argument_slot);
        if !shared_binding {
            let mut remove_slots: BTreeSet<SlotId> =
                super::transfer::subtree_slots(caller_shape, argument_slot)
                    .into_iter()
                    .collect();
            if reference_mode.is_none() {
                remove_slots.extend(caller_shape.frame_storage_subtree_slots(argument_slot));
            }
            consumed_argument_slots.extend(remove_slots.iter().copied());
            remove_roles(
                &mut caller_suspended,
                &remove_slots,
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
            );
            for key in &keys {
                if let Some(BaseState::Reachable { may, .. }) = caller_suspended.get_mut(key) {
                    may.retain(
                        |fact| !matches!(fact, MayFact::HeldBy(_, holder, _) if *holder == argument_slot),
                    );
                }
            }
        }
    }

    let caller_group_relations: Vec<(GroupRoleId, GroupRoleId)> =
        caller_group_relations.into_iter().collect();
    // Import complete coverage for every argument package port. The mask is
    // translated into the callee's own group-role vocabulary; roles that were
    // not provided by an argument are left out because the callee has no slot
    // that names them. The caller roles actually handed over are remembered so
    // the exit mapping can replace exactly that part of the caller's mask.
    let mut imported_cover_roles: BTreeMap<DomainPortId, BTreeSet<u32>> = BTreeMap::new();
    for port in &argument_ports {
        for key in &keys {
            let Some(base) = caller_state.get(key) else {
                continue;
            };
            let Some(mask) = cover_mask_in(base, *port) else {
                continue;
            };
            let mut imported = imported_group_roles(mask, &caller_group_relations);
            if let Some(roles) = reference_cover_roles.get(port) {
                for role in roles {
                    if mask.contains(*role) {
                        imported.insert(*role);
                    }
                }
            }
            if imported.is_empty() {
                continue;
            }
            imported_cover_roles
                .entry(*port)
                .or_default()
                .extend(imported);
            let translated = translate_group_mask(mask, &caller_group_relations);
            if translated.is_empty() {
                continue;
            }
            callee_entry.insert_reachable(key.clone());
            if let Some(target) = callee_entry.get_mut(key) {
                set_cover_in(target, *port, translated);
            }
        }
    }

    // The return relation maps the callee's returned groups back onto the
    // caller destination aggregate, including returned closure environments.
    let mut return_group_relations: BTreeSet<(GroupRoleId, GroupRoleId)> = BTreeSet::new();
    return_group_relations.extend(role_relation_from_slots(
        &callee.shape,
        caller_shape,
        field_pairs_between(
            &callee.shape,
            callee.return_slot,
            caller_shape,
            destination_slot,
        ),
    ));
    let callee_return_fields = callee.shape.env_field_slots(callee.return_slot).to_vec();
    let caller_destination_fields = caller_shape.env_field_slots(destination_slot).to_vec();
    return_group_relations.extend(role_relation_from_slots(
        &callee.shape,
        caller_shape,
        callee_return_fields
            .iter()
            .copied()
            .zip(caller_destination_fields.iter().copied()),
    ));
    let return_group_relations: Vec<(GroupRoleId, GroupRoleId)> =
        return_group_relations.into_iter().collect();

    let argument_storage: BTreeSet<StorageRoleId> = argument_slots
        .iter()
        .flat_map(|slot| caller_shape.footprint(*slot).iter().copied())
        .collect();
    for key in callee_entry.entries().keys().cloned().collect::<Vec<_>>() {
        if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(&key) {
            for storage in &argument_storage {
                must.remove(&MustFact::valid_storage(*storage));
            }
        }
    }

    caller_suspended.normalize();
    callee_entry.normalize();
    let keep_write: BTreeSet<SlotId> = callee
        .parameter_slots
        .iter()
        .copied()
        .enumerate()
        .filter(|(index, slot)| {
            callee.writable_slots.contains(slot)
                || callee.shape.is_row_view_slot(*slot)
                || matches!(
                    callee.parameter_modes.get(*index),
                    Some(Some(RefMode::Exclusive))
                )
        })
        .map(|(_, slot)| slot)
        .collect();
    let parameter_slots: BTreeSet<SlotId> = callee.parameter_slots.iter().copied().collect();
    for key in callee_entry.entries().keys().cloned().collect::<Vec<_>>() {
        if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(&key) {
            for slot in parameter_slots.difference(&keep_write) {
                must.remove(&MustFact::can_write(*slot));
            }
        }
    }
    callee_entry.normalize();
    let callee_created_loans = callee_loans.clone();
    target_offsets.retain(|_, offset| *offset != Some(0));
    Ok((
        callee_entry,
        caller_suspended,
        CallMapping {
            entry_loan_aliases,
            suspended_ancestors,
            parameter_pairs,
            argument_targets,
            shared_storage,
            shared_loans,
            shared_loan_modes,
            argument_slots,
            consumed_argument_slots,
            callee_parameter_slots: callee.parameter_slots.clone(),
            callee_return_slot: callee.return_slot,
            caller_destination_slot: destination_slot,
            callee_local_roles: callee_slots,
            callee_local_storage: callee_storage,
            callee_local_loans: callee_loans,
            callee_local_allocations: callee_allocations,
            shared_targets,
            target_offsets,
            shared_slices,
            partial_shared_views,
            vacant_targets,
            ordinary_targets,
            callee_created_loans,
            caller_group_relations,
            return_group_relations,
            imported_cover_roles,
        },
    ))
}

fn fact_mentions_loans(fact: &MayFact, loans: &BTreeSet<LoanRoleId>) -> bool {
    match fact {
        MayFact::LiveLoan(loan)
        | MayFact::SuspendsExclusive(loan)
        | MayFact::DropGuard(loan, _)
        | MayFact::HeldBy(loan, _, _)
        | MayFact::Targets(loan, _)
        | MayFact::NeedsAddress(loan, _)
        | MayFact::NeedsLifetime(loan, _)
        | MayFact::RestoreOnEnd(loan, _) => loans.contains(loan),
        MayFact::Parent(child, parent) => loans.contains(child) || loans.contains(parent),
        _ => false,
    }
}

/// Enter a callable call. The first argument is the hidden exclusive reference
/// to the callable value; the remaining arguments are ordinary explicit
/// parameters of the dispatched closure body.
#[allow(clippy::too_many_arguments)]
pub fn enter_callable_call_with_suspended(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable_place: PlaceId,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping, SlotId), CallBoundaryError> {
    let span = span_at(body, point);
    if arguments.is_empty() || arguments.len() != callee.parameter_slots.len() + 1 {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::ArityMismatch {
                expected: callee.parameter_slots.len() + 1,
                found: arguments.len(),
            },
        ));
    }
    let environment = &arguments[0];
    if environment.convention != ArgumentConvention::CallableEnvironment {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::UnsupportedCallableEnvironment,
        ));
    }
    let environment_local = match environment.operand {
        Operand::Local(local) => local,
        Operand::Constant(constant) => {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnsupportedConstant {
                    constant,
                    convention: environment.convention,
                },
            ))
        }
    };
    let environment_slot = caller_shape
        .direct_local_slot(environment_local)
        .ok_or_else(|| {
            CallBoundaryError::new(
                span,
                CallBoundaryFeature::UnknownLocal {
                    local: environment_local,
                },
            )
        })?;
    let targets = reference_targets(caller_state, environment_slot);
    let callable_slot = match targets.len() {
        0 => {
            let place = body.place(callable_place).ok_or_else(|| {
                CallBoundaryError::new(
                    span,
                    CallBoundaryFeature::UnknownPlace {
                        place: callable_place,
                    },
                )
            })?;
            caller_shape
                .slot_for_place(callable_place, place)
                .ok_or_else(|| {
                    CallBoundaryError::new(
                        span,
                        CallBoundaryFeature::UnknownPlace {
                            place: callable_place,
                        },
                    )
                })?
        }
        1 => targets.into_iter().next().unwrap_or(environment_slot),
        _ => {
            return Err(CallBoundaryError::new(
                span,
                CallBoundaryFeature::AmbiguousCallableTarget,
            ))
        }
    };
    enter_environment_call(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        callable_slot,
        Some(environment_slot),
        &arguments[1..],
        type_args,
    )
}

/// A spawned worker owns its callable. An ordinary indirect call borrows it.
#[allow(clippy::too_many_arguments)]
pub(super) fn enter_environment_call(
    caller_state: &AbstractState,
    caller_shape: &ContextShape,
    callee: &PreparedBodyShape,
    body: &TypedBody,
    point: ProgramPoint,
    callable_slot: SlotId,
    environment_holder: Option<SlotId>,
    arguments: &[CallArgument],
    type_args: &[TypeId],
) -> Result<(AbstractState, AbstractState, CallMapping, SlotId), CallBoundaryError> {
    let span = span_at(body, point);
    let callee_environment = callee.shape.env_parameter().ok_or_else(|| {
        CallBoundaryError::new(span, CallBoundaryFeature::UnsupportedCallableEnvironment)
    })?;

    // A callable call forms an exclusive environment borrow. If another live
    // environment borrow already targets the same callable (for example a
    // nested `f(f(x))` whose lowering keeps both hidden borrows alive), the
    // concrete machine rejects the second borrow. Do not accept a program that
    // can only reach a runtime access conflict.
    let captured_fields = caller_shape.env_field_slots(callable_slot);
    let has_captured_state = caller_state.iter().any(|(_, base)| {
        let Some(must) = base.must() else {
            return false;
        };
        captured_fields.iter().any(|field| {
            must.contains(&MustFact::full(*field)) || must.contains(&MustFact::field_full(*field))
        })
    });
    let conflicting_environment_loan = !has_captured_state
        && caller_state.iter().any(|(_, base)| {
            let Some(may) = base.may() else {
                return false;
            };
            let live: BTreeSet<LoanRoleId> = may
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::LiveLoan(loan) => Some(*loan),
                    _ => None,
                })
                .collect();
            may.iter().any(|fact| match fact {
                MayFact::HeldBy(loan, holder, _) => {
                    live.contains(loan)
                        && Some(*holder) != environment_holder
                        && may.iter().any(|target| {
                            matches!(
                                target,
                                MayFact::Targets(candidate, slot)
                                    if candidate == loan && *slot == callable_slot
                            )
                        })
                }
                _ => false,
            })
        });
    if conflicting_environment_loan {
        return Err(CallBoundaryError::new(
            span,
            CallBoundaryFeature::AmbiguousCallableTarget,
        ));
    }

    let (mut callee_entry, mut caller_suspended, mut mapping) = enter_call_with_suspended(
        caller_state,
        caller_shape,
        callee,
        body,
        point,
        arguments,
        type_args,
    )?;

    // The hidden environment argument is an exclusive reference. Its loan is
    // consumed by the call and must end when the callee returns. The reference
    // holder itself is a compiler temporary and does not survive.
    let environment_loans: BTreeSet<LoanRoleId> = caller_state
        .iter()
        .filter_map(|(_, base)| base.may())
        .flat_map(|may| may.iter())
        .filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _) if Some(*holder) == environment_holder => Some(*loan),
            _ => None,
        })
        .collect();
    mapping
        .shared_loans
        .extend(environment_loans.iter().copied());
    let mut remove_slots = BTreeSet::new();
    remove_slots.extend(environment_holder);
    remove_roles(
        &mut caller_suspended,
        &remove_slots,
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
    );

    let caller_fields = caller_shape.env_field_slots(callable_slot);
    let callee_fields = callee.shape.env_field_slots(callee_environment);
    let mut slot_map: BTreeMap<SlotId, SlotId> =
        BTreeMap::from([(callable_slot, callee_environment)]);
    let mut storage_map: BTreeMap<StorageRoleId, StorageRoleId> = BTreeMap::new();
    let mut allocation_map: BTreeMap<AllocationRoleId, AllocationRoleId> = BTreeMap::new();
    for index in 0..caller_fields.len().min(callee_fields.len()) {
        slot_map.insert(caller_fields[index], callee_fields[index]);
        if let (Some(caller_storage), Some(callee_storage)) = (
            caller_shape
                .env_field_storage(callable_slot)
                .get(index)
                .copied(),
            callee
                .shape
                .env_field_storage(callee_environment)
                .get(index)
                .copied(),
        ) {
            storage_map.insert(caller_storage, callee_storage);
            if let (Some(caller_allocation), Some(callee_allocation)) = (
                caller_shape
                    .env_field_allocations(callable_slot)
                    .get(index)
                    .copied(),
                callee
                    .shape
                    .env_field_allocations(callee_environment)
                    .get(index)
                    .copied(),
            ) {
                allocation_map.insert(caller_allocation, callee_allocation);
            }
        }
    }
    for index in 0..caller_fields.len().min(callee_fields.len()) {
        map_env_field_pair(
            caller_shape,
            caller_fields[index],
            &callee.shape,
            callee_fields[index],
            &mut slot_map,
            &mut storage_map,
            &mut allocation_map,
        );
    }

    let keys: Vec<_> = caller_state.iter().map(|(key, _)| key.clone()).collect();
    for key in &keys {
        callee_entry.insert_reachable(key.clone());
        if let Some(base) = callee_entry.get_mut(key) {
            for fact in [
                MustFact::full(callee_environment),
                MustFact::owns(callee_environment),
                MustFact::can_read(callee_environment),
                MustFact::can_write(callee_environment),
            ] {
                base.insert_must(fact);
            }
        }
        let Some(base) = caller_state.get(key) else {
            continue;
        };
        let seed_slots: BTreeSet<SlotId> = std::iter::once(callable_slot).collect();
        let mut component =
            collect_component(base, caller_shape, None, &seed_slots, &BTreeSet::new());
        // The hidden environment reference loan is consumed by the call. It is
        // not part of the capture package passed to the closure body; leaving
        // it in the callee entry would make the exit think the callee retained
        // the loan and keep the callable borrowed forever.
        component
            .may
            .retain(|fact| !fact_mentions_loans(fact, &environment_loans));
        component
            .loans
            .retain(|loan| !environment_loans.contains(loan));
        let renamed =
            rename_component_with_roles(&component, &slot_map, &storage_map, &allocation_map);
        insert_component(&mut callee_entry, key, &renamed);
        // A callable's capture fields are initialized by construction. The
        // package collection above may keep the caller observation as a field
        // fact, so seed the corresponding callee capture fields directly when
        // the caller proves them present. A genuinely vacant capture has no
        // such fact and remains unavailable to the callee.
        if let Some(BaseState::Reachable {
            must: caller_must, ..
        }) = caller_state.get(key)
        {
            for (caller_field, callee_field) in caller_fields
                .iter()
                .copied()
                .zip(callee_fields.iter().copied())
            {
                let present = caller_must.contains(&MustFact::full(caller_field))
                    || caller_must.contains(&MustFact::field_full(caller_field));
                if !present {
                    continue;
                }
                if let Some(BaseState::Reachable { must, .. }) = callee_entry.get_mut(key) {
                    must.insert(MustFact::full(callee_field));
                    must.insert(MustFact::owns(callee_field));
                    must.insert(MustFact::can_read(callee_field));
                    // The hidden exclusive argument grants access to each present capture.
                    must.insert(MustFact::can_write(callee_field));
                }
            }
        }
    }
    callee_entry.normalize();
    caller_suspended.normalize();
    Ok((callee_entry, caller_suspended, mapping, callable_slot))
}

/// Map callable environment fields positionally below one related slot pair.
///
/// Structural field pairs carry callable values through aggregates. Each such
/// value has its own positional capture package, which is not a structural
/// child, so it must be renamed explicitly. Nested callable captures are mapped
/// recursively.
fn map_env_field_pair(
    source_shape: &ContextShape,
    source_root: SlotId,
    destination_shape: &ContextShape,
    destination_root: SlotId,
    slot_map: &mut BTreeMap<SlotId, SlotId>,
    storage_map: &mut BTreeMap<StorageRoleId, StorageRoleId>,
    allocation_map: &mut BTreeMap<AllocationRoleId, AllocationRoleId>,
) {
    let mut queue = vec![(source_root, destination_root)];
    while let Some((source, destination)) = queue.pop() {
        let captures = source_shape.env_field_slots(source).iter().copied().zip(
            destination_shape
                .env_field_slots(destination)
                .iter()
                .copied(),
        );
        let fields = source_shape
            .field_children(source)
            .iter()
            .filter_map(|field| {
                let steps = source_shape.relative_field_steps(source, *field)?;
                let peer = steps.into_iter().try_fold(destination, |parent, step| {
                    destination_shape.field_child(parent, step)
                })?;
                Some((*field, peer))
            });
        for (source_field, destination_field) in captures.chain(fields) {
            if source_field == destination_field {
                continue;
            }
            slot_map.entry(source_field).or_insert(destination_field);
            if let (Some(source_storage), Some(destination_storage)) = (
                source_shape.footprint(source_field).first().copied(),
                destination_shape
                    .footprint(destination_field)
                    .first()
                    .copied(),
            ) {
                storage_map
                    .entry(source_storage)
                    .or_insert(destination_storage);
                if let (Some(source_allocation), Some(destination_allocation)) = (
                    source_shape.storage_allocation(source_storage),
                    destination_shape.storage_allocation(destination_storage),
                ) {
                    allocation_map
                        .entry(source_allocation)
                        .or_insert(destination_allocation);
                }
            }
            queue.push((source_field, destination_field));
        }
    }
}

/// A call can erase prepared array indices. Retain the public restrictions
/// of each unmapped subtree on its nearest mapped ancestor.
fn summarize_unmapped_fields(
    shape: &ContextShape,
    base: &BaseState,
    mapping: &BTreeMap<SlotId, SlotId>,
    output: &mut BTreeSet<MayFact>,
) {
    let BaseState::Reachable { may, must } = base else {
        return;
    };
    for (&source, &target) in mapping {
        for &field in shape.field_children(source) {
            if !mapping.contains_key(&field) {
                super::thread::summary(shape, may, must, field).introduce(target, output);
            }
        }
    }
}

/// Match the structural field slots below two aggregate roots, which may come
/// from different prepared shapes.
fn field_pairs_between(
    source_shape: &ContextShape,
    source_root: SlotId,
    destination_shape: &ContextShape,
    destination_root: SlotId,
) -> Vec<(SlotId, SlotId)> {
    let mut result = Vec::new();
    collect_field_pairs_between(
        source_shape,
        source_root,
        destination_shape,
        destination_root,
        &mut result,
    );
    result
}

/// Match enum and frame observations using the same field and capture layout as the
/// values that contain them. Observation positions belong to one context.
pub(super) fn observation_pairs(
    source: &ContextShape,
    destination: &ContextShape,
    roots: impl IntoIterator<Item = (SlotId, SlotId)>,
) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    let mut pending: Vec<_> = roots.into_iter().collect();
    let mut seen = BTreeSet::new();
    while let Some((left, right)) = pending.pop() {
        for (left, right) in field_pairs_between(source, left, destination, right) {
            if !seen.insert((left, right)) {
                continue;
            }
            if let (Some(a), Some(b)) = (source.frame_value(left), destination.frame_value(right)) {
                if a.body == b.body {
                    pairs.push((a.position, b.position));
                }
            } else if let (Some(a), Some(b)) = (
                source.variant_position_for_slot(left),
                destination.variant_position_for_slot(right),
            ) {
                let labels = source.variant_labels(a);
                if labels
                    .iter()
                    .any(|l| matches!(l, super::partitions::ObservationLabel::Tag(_)))
                    && labels == destination.variant_labels(b)
                {
                    pairs.push((a, b));
                }
            }
            pending.extend(
                source
                    .env_field_slots(left)
                    .iter()
                    .copied()
                    .zip(destination.env_field_slots(right).iter().copied()),
            );
        }
    }
    pairs
}

fn collect_field_pairs_between(
    source_shape: &ContextShape,
    source: SlotId,
    destination_shape: &ContextShape,
    destination: SlotId,
    result: &mut Vec<(SlotId, SlotId)>,
) {
    result.push((source, destination));
    for child in source_shape.field_children(source) {
        let Some(steps) = source_shape.relative_field_steps(source, *child) else {
            continue;
        };
        let mut destination_child = destination;
        let mut found = true;
        for step in steps {
            match destination_shape.field_child(destination_child, step) {
                Some(child) => destination_child = child,
                None => {
                    found = false;
                    break;
                }
            }
        }
        if found {
            collect_field_pairs_between(
                source_shape,
                *child,
                destination_shape,
                destination_child,
                result,
            );
        }
    }
}

fn field_may_fact(
    fact: &MayFact,
    slots: &BTreeMap<SlotId, SlotId>,
    storage: &BTreeMap<StorageRoleId, StorageRoleId>,
    allocations: &BTreeMap<AllocationRoleId, AllocationRoleId>,
) -> Option<MayFact> {
    let maps_target = |target: DependencyTarget| match target {
        DependencyTarget::Cell(role) => storage.contains_key(&role),
        DependencyTarget::Allocation(role) => allocations.contains_key(&role),
        DependencyTarget::Loan(_)
        | DependencyTarget::Input(_)
        | DependencyTarget::CurrentThread
        | DependencyTarget::ThreadLocalSharing => false,
    };
    let mentions = match fact {
        MayFact::Depends(slot, target) => slots.contains_key(slot) || maps_target(*target),
        MayFact::HeldBy(_, slot, _) | MayFact::Targets(_, slot) => slots.contains_key(slot),
        MayFact::Cardinality(slot, _)
        | MayFact::Initialization(slot, _)
        | MayFact::FieldInitialization(slot, _)
        | MayFact::Outstanding(slot, _)
        | MayFact::Implementation(slot, _)
        | MayFact::FamilyMemberMoved(slot, _)
        | MayFact::CursorMemberMoved(slot, _) => slots.contains_key(slot),
        MayFact::NeedsAddress(_, role) => storage.contains_key(role),
        MayFact::NeedsLifetime(_, role) => allocations.contains_key(role),
        MayFact::MayAlias(left, right) => storage.contains_key(left) || storage.contains_key(right),
        _ => false,
    };
    if !mentions {
        return None;
    }
    let rename_slot = |slot: SlotId| slots.get(&slot).copied().unwrap_or(slot);
    let rename_storage = |role: StorageRoleId| storage.get(&role).copied().unwrap_or(role);
    let rename_allocation =
        |role: AllocationRoleId| allocations.get(&role).copied().unwrap_or(role);
    Some(match *fact {
        MayFact::Depends(slot, target) => {
            let target = match target {
                DependencyTarget::Cell(role) => DependencyTarget::Cell(rename_storage(role)),
                DependencyTarget::Allocation(role) => {
                    DependencyTarget::Allocation(rename_allocation(role))
                }
                other => other,
            };
            MayFact::depends(rename_slot(slot), target)
        }
        MayFact::HeldBy(loan, slot, covered) => MayFact::HeldBy(loan, rename_slot(slot), covered),
        MayFact::Targets(loan, slot) => MayFact::targets(loan, rename_slot(slot)),
        MayFact::Cardinality(slot, class) => MayFact::cardinality(rename_slot(slot), class),
        MayFact::Initialization(slot, alternative) => {
            MayFact::initialization(rename_slot(slot), alternative)
        }
        MayFact::FieldInitialization(slot, alternative) => {
            MayFact::field_initialization(rename_slot(slot), alternative)
        }
        MayFact::Outstanding(slot, obligation) => {
            MayFact::Outstanding(rename_slot(slot), obligation)
        }
        MayFact::Implementation(slot, implementation) => {
            MayFact::implementation(rename_slot(slot), implementation)
        }
        MayFact::FamilyMemberMoved(slot, key) => {
            MayFact::family_member_moved(rename_slot(slot), key)
        }
        MayFact::CursorMemberMoved(slot, cursor) => {
            MayFact::cursor_member_moved(rename_slot(slot), cursor)
        }
        MayFact::NeedsAddress(loan, role) => MayFact::needs_address(loan, rename_storage(role)),
        MayFact::NeedsLifetime(loan, role) => {
            MayFact::needs_lifetime(loan, rename_allocation(role))
        }
        MayFact::MayAlias(left, right) => {
            MayFact::may_alias(rename_storage(left), rename_storage(right))
        }
        other => other,
    })
}

fn field_must_fact(
    fact: &MustFact,
    slots: &BTreeMap<SlotId, SlotId>,
    storage: &BTreeMap<StorageRoleId, StorageRoleId>,
) -> Option<MustFact> {
    let mentions = match fact {
        MustFact::ValidStorage(role) => storage.contains_key(role),
        MustFact::Full(slot)
        | MustFact::EmptyArray(slot)
        | MustFact::BoolValue(slot, _)
        | MustFact::Vacant(slot)
        | MustFact::FieldFull(slot)
        | MustFact::FieldVacant(slot)
        | MustFact::FrameCompleted(slot)
        | MustFact::Owns(slot)
        | MustFact::ControlsPackage(slot)
        | MustFact::CanRead(slot)
        | MustFact::CanWrite(slot)
        | MustFact::BelongsTo(slot, _) => slots.contains_key(slot),
        MustFact::Separate(left, right) | MustFact::SameSource(left, right) => {
            slots.contains_key(left) || slots.contains_key(right)
        }
        MustFact::Covers(_, _) => false,
    };
    if !mentions {
        return None;
    }
    let rename_slot = |slot: SlotId| slots.get(&slot).copied().unwrap_or(slot);
    let rename_storage = |role: StorageRoleId| storage.get(&role).copied().unwrap_or(role);
    Some(match *fact {
        MustFact::ValidStorage(role) => MustFact::valid_storage(rename_storage(role)),
        MustFact::Full(slot) => MustFact::full(rename_slot(slot)),
        MustFact::EmptyArray(slot) => MustFact::EmptyArray(rename_slot(slot)),
        MustFact::BoolValue(slot, value) => MustFact::BoolValue(rename_slot(slot), value),
        MustFact::Vacant(slot) => MustFact::vacant(rename_slot(slot)),
        MustFact::FieldFull(slot) => MustFact::field_full(rename_slot(slot)),
        MustFact::FieldVacant(slot) => MustFact::field_vacant(rename_slot(slot)),
        MustFact::FrameCompleted(slot) => MustFact::frame_completed(rename_slot(slot)),
        MustFact::Owns(slot) => MustFact::owns(rename_slot(slot)),
        MustFact::ControlsPackage(slot) => MustFact::controls_package(rename_slot(slot)),
        MustFact::CanRead(slot) => MustFact::can_read(rename_slot(slot)),
        MustFact::CanWrite(slot) => MustFact::can_write(rename_slot(slot)),
        MustFact::Separate(left, right) => {
            MustFact::separate(rename_slot(left), rename_slot(right))
        }
        MustFact::BelongsTo(slot, port) => MustFact::belongs_to(rename_slot(slot), port),
        MustFact::SameSource(left, right) => {
            MustFact::same_source(rename_slot(left), rename_slot(right))
        }
        other => other,
    })
}

/// Apply a callable callee exit and map its environment fields back onto the
/// caller's callable value.
pub fn apply_callable_exit(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    caller_callable_slot: SlotId,
    label: ExitLabel,
) -> AbstractState {
    let mut result = apply_exit_labeled(
        callee_exit,
        callee,
        mapping,
        caller_suspended,
        caller_shape,
        label,
    );
    let Some(callee_environment) = callee.shape.env_parameter() else {
        return result;
    };
    let caller_fields = caller_shape.env_field_slots(caller_callable_slot).to_vec();
    let callee_fields = callee.shape.env_field_slots(callee_environment).to_vec();
    let mut slot_map: BTreeMap<SlotId, SlotId> = BTreeMap::new();
    let mut storage_map: BTreeMap<StorageRoleId, StorageRoleId> = BTreeMap::new();
    let mut allocation_map: BTreeMap<AllocationRoleId, AllocationRoleId> = BTreeMap::new();
    for index in 0..caller_fields.len().min(callee_fields.len()) {
        slot_map.insert(callee_fields[index], caller_fields[index]);
        if let (Some(callee_storage), Some(caller_storage)) = (
            callee
                .shape
                .env_field_storage(callee_environment)
                .get(index)
                .copied(),
            caller_shape
                .env_field_storage(caller_callable_slot)
                .get(index)
                .copied(),
        ) {
            storage_map.insert(callee_storage, caller_storage);
            if let (Some(callee_allocation), Some(caller_allocation)) = (
                callee
                    .shape
                    .env_field_allocations(callee_environment)
                    .get(index)
                    .copied(),
                caller_shape
                    .env_field_allocations(caller_callable_slot)
                    .get(index)
                    .copied(),
            ) {
                allocation_map.insert(callee_allocation, caller_allocation);
            }
        }
    }
    for index in 0..caller_fields.len().min(callee_fields.len()) {
        map_env_field_pair(
            &callee.shape,
            callee_fields[index],
            caller_shape,
            caller_fields[index],
            &mut slot_map,
            &mut storage_map,
            &mut allocation_map,
        );
    }
    if slot_map.is_empty() {
        return result;
    }
    // Captured frames own their suspended locals. These use generator-body
    // roles in both contexts, so their slot and storage identities are stable.
    let frame_locals: BTreeSet<_> = slot_map
        .keys()
        .flat_map(|slot| callee.shape.frame_child_slots(*slot).iter().copied())
        .collect();
    for slot in &frame_locals {
        slot_map.insert(*slot, *slot);
        for storage in callee.shape.footprint(*slot) {
            storage_map.insert(*storage, *storage);
            if let Some(allocation) = callee.shape.storage_allocation(*storage) {
                allocation_map.insert(allocation, allocation);
            }
        }
    }
    // Only the caller fields actually bound to this implementation are replaced.
    // A sibling implementation may use a longer capture layout; keeping the
    // unmapped fields preserves its outstanding capture loans across the join.
    let mapped = caller_fields.len().min(callee_fields.len());
    let mapped_caller_fields = &caller_fields[..mapped];
    let caller_field_set: BTreeSet<SlotId> = mapped_caller_fields.iter().copied().collect();
    let caller_storage_set: BTreeSet<StorageRoleId> = mapped_caller_fields
        .iter()
        .flat_map(|slot| caller_shape.footprint(*slot).iter().copied())
        .collect();
    let caller_allocation_set: BTreeSet<AllocationRoleId> = caller_storage_set
        .iter()
        .filter_map(|role| caller_shape.storage_allocation(*role))
        .collect();

    // A capture field that the callee left initialized still belongs to the
    // closure, including any loan it holds. The callee summary describes the
    // environment through a reference parameter, so it normally carries only
    // the field's value state, not the caller's holder facts for a captured
    // reference. Preserve those surviving loan facts across the field
    // replacement. A field the callee consumed is definitely vacant and must
    // keep propagating that vacancy instead.
    let mut preserved_loans: BTreeSet<LoanRoleId> = BTreeSet::new();
    for index in 0..mapped {
        let callee_field = callee_fields[index];
        if !callee_field_preserved(callee_exit, callee_field) {
            continue;
        }
        let caller_field = caller_fields[index];
        for (_, base) in result.iter() {
            let Some(may) = base.may() else {
                continue;
            };
            for fact in may {
                if let MayFact::HeldBy(loan, holder, _) = fact {
                    if *holder == caller_field {
                        preserved_loans.insert(*loan);
                    }
                }
            }
        }
    }
    let mut preserved_facts: BTreeMap<crate::analysis::partitions::PartitionKey, Vec<MayFact>> =
        BTreeMap::new();
    if !preserved_loans.is_empty() {
        for (key, base) in result.iter() {
            let Some(may) = base.may() else {
                continue;
            };
            let facts: Vec<MayFact> = may
                .iter()
                .copied()
                .filter(|fact| fact_mentions_loans(fact, &preserved_loans))
                .collect();
            if !facts.is_empty() {
                preserved_facts.insert(key.clone(), facts);
            }
        }
    }

    remove_roles(
        &mut result,
        &caller_field_set,
        &BTreeSet::new(),
        &caller_storage_set,
        &caller_allocation_set,
    );

    for (key, base) in callee_exit.iter() {
        let Some(may) = base.may() else {
            continue;
        };
        let Some(must) = base.must() else {
            continue;
        };
        result.insert_reachable(key.clone());
        let Some(target) = result.get_mut(key) else {
            continue;
        };
        let frame_loans = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::HeldBy(loan, holder, _) if frame_locals.contains(holder) => Some(*loan),
                _ => None,
            })
            .collect();
        for fact in may {
            if let Some(renamed) = field_may_fact(fact, &slot_map, &storage_map, &allocation_map) {
                target.insert_may(renamed);
            } else if fact_mentions_loans(fact, &frame_loans) {
                target.insert_may(*fact);
            }
        }
        for fact in must {
            if let Some(renamed) = field_must_fact(fact, &slot_map, &storage_map) {
                target.insert_must(renamed);
            }
        }
    }
    for (key, facts) in preserved_facts {
        let Some(base) = result.get_mut(&key) else {
            continue;
        };
        for fact in facts {
            base.insert_may(fact);
        }
    }
    for (key, exit) in callee_exit.iter() {
        let Some(before) = caller_suspended.get(key).and_then(BaseState::may) else {
            continue;
        };
        let Some(after) = exit.may() else { continue };
        let Some(BaseState::Reachable { may, must }) = result.get_mut(key) else {
            continue;
        };
        // Replacing the capture fields removed the holder. The loan can end
        // only when the callee ended it and no remaining caller holder or
        // child needs it. Its external target then regains access.
        let ended: BTreeSet<_> = before.iter().filter_map(|fact| match fact {
            MayFact::HeldBy(loan, holder, _) if caller_field_set.contains(holder)
                && !after.contains(&MayFact::live_loan(*loan))
                && !may.iter().any(|f| matches!(f, MayFact::HeldBy(l, _, _) | MayFact::Parent(_, l) if l == loan)) => Some(*loan),
            _ => None,
        }).collect();
        if !ended.is_empty() {
            let targets = before
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if ended.contains(loan) => Some(*target),
                    _ => None,
                })
                .collect();
            may.retain(|fact| !fact_mentions_loans(fact, &ended));
            super::transfer::restore_after_ending_loans(caller_shape, may, must, &targets);
        }
    }
    result.normalize();
    result
}

fn callee_field_preserved(callee_exit: &AbstractState, field: SlotId) -> bool {
    let mut reachable = false;
    for (_, base) in callee_exit.iter() {
        let Some(must) = base.must() else {
            continue;
        };
        reachable = true;
        if must.contains(&MustFact::vacant(field)) || must.contains(&MustFact::field_vacant(field))
        {
            return false;
        }
        if !must.contains(&MustFact::full(field)) && !must.contains(&MustFact::field_full(field)) {
            return false;
        }
    }
    reachable
}

/// Whether a loan has a holder that survives the callee return.
///
/// Holders in `removed` are callee locals that do not flow into the result and
/// are destroyed by the return boundary. A loan with only such holders ends at
/// the call even though the callee summary still contains its parameter local.
fn loan_retained_outside(base: &BaseState, loan: LoanRoleId, removed: &BTreeSet<SlotId>) -> bool {
    let BaseState::Reachable { may, .. } = base else {
        return false;
    };
    may.iter().any(|fact| match fact {
        MayFact::HeldBy(candidate, holder, _) => *candidate == loan && !removed.contains(holder),
        MayFact::Targets(candidate, _) => *candidate == loan && false,
        _ => false,
    })
}

fn state_holds_loan(
    state: &AbstractState,
    loan: LoanRoleId,
    excluded_holders: &BTreeSet<SlotId>,
) -> bool {
    state.iter().any(|(_, base)| {
        base.may().is_some_and(|may| {
            may.iter().any(|fact| {
                matches!(
                    fact,
                    MayFact::HeldBy(candidate, holder, _)
                        if *candidate == loan && !excluded_holders.contains(holder)
                )
            })
        })
    })
}

fn any_loan_targets(base: &BaseState, target: SlotId) -> bool {
    let BaseState::Reachable { may, .. } = base else {
        return false;
    };
    let live: BTreeSet<LoanRoleId> = may
        .iter()
        .filter_map(|fact| match fact {
            MayFact::LiveLoan(loan) => Some(*loan),
            _ => None,
        })
        .collect();
    may.iter().any(|fact| {
        matches!(fact, MayFact::Targets(loan, slot) if live.contains(loan) && *slot == target)
    })
}

/// Apply a callee exit to one suspended caller.
///
/// The pre-call destination component is replaced, not unioned. Incoming loans
/// that the callee ended restore target access when no other live loan targets
/// the same slot. Loans reachable from the callee result are retained; other
/// callee-local roles are removed. Callee `Bad` status is intentionally not
/// handled here; the caller propagates status independently.
fn preserved_domain_component(
    caller_suspended: &AbstractState,
    targets: &BTreeSet<SlotId>,
) -> Component {
    let mut component = Component::default();
    for (_, base) in caller_suspended.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let mut loans = BTreeSet::new();
        for fact in may {
            if let MayFact::HeldBy(loan, holder, _) = fact {
                if targets.contains(holder) {
                    let targets_elsewhere = may.iter().any(|target| {
                        matches!(target, MayFact::Targets(candidate, slot) if candidate == loan && !targets.contains(slot))
                    });
                    if targets_elsewhere {
                        loans.insert(*loan);
                    }
                }
            }
        }
        for fact in may {
            let include = match fact {
                MayFact::LiveLoan(loan)
                | MayFact::Targets(loan, _)
                | MayFact::NeedsAddress(loan, _)
                | MayFact::NeedsLifetime(loan, _) => loans.contains(loan),
                MayFact::Parent(child, parent) => loans.contains(child) || loans.contains(parent),
                MayFact::HeldBy(loan, holder, _) => {
                    loans.contains(loan) || targets.contains(holder)
                }
                _ => false,
            };
            if include {
                component.may.insert(*fact);
            }
        }
        let target_ports: BTreeSet<DomainPortId> = must
            .iter()
            .filter_map(|fact| match fact {
                MustFact::BelongsTo(slot, port) if targets.contains(slot) => Some(*port),
                _ => None,
            })
            .collect();
        for fact in must {
            let include = match fact {
                MustFact::BelongsTo(slot, _) if targets.contains(slot) => true,
                MustFact::SameSource(left, right) => {
                    targets.contains(left) || targets.contains(right)
                }
                MustFact::Separate(left, right) => {
                    targets.contains(left) || targets.contains(right)
                }
                MustFact::Covers(port, _) => target_ports.contains(port),
                _ => false,
            };
            if include {
                component.must.insert(*fact);
            }
        }
    }
    component
}

/// Returned child loans that descend from an incoming lender loan, mapped to
/// the lender target they must inherit. The caller's argument loan itself ends
/// at the call, so the returned child carries the whole-lender access
/// constraint (including its address/lifetime requirements) until the result
/// is dropped.
fn returned_lender_targets(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_shape: &ContextShape,
) -> BTreeMap<
    LoanRoleId,
    (
        LoanRoleId,
        SlotId,
        BTreeSet<StorageRoleId>,
        BTreeSet<AllocationRoleId>,
    ),
> {
    if mapping.shared_loans.is_empty() {
        return BTreeMap::new();
    }
    let mut return_slots: BTreeSet<SlotId> = std::iter::once(mapping.callee_return_slot).collect();
    return_slots.extend(callee.shape.field_descendants(mapping.callee_return_slot));
    return_slots.extend(
        callee
            .shape
            .env_field_slots(mapping.callee_return_slot)
            .iter()
            .copied(),
    );
    let mut retargeted = BTreeMap::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        let returned_loans: BTreeSet<LoanRoleId> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::HeldBy(loan, holder, _) if return_slots.contains(holder) => Some(*loan),
                _ => None,
            })
            .collect();
        let returned_targets: BTreeSet<(LoanRoleId, SlotId)> = may
            .iter()
            .filter_map(|fact| match fact {
                MayFact::Targets(loan, target) if returned_loans.contains(loan) => {
                    Some((*loan, *target))
                }
                _ => None,
            })
            .collect();
        for lender in &mapping.shared_loans {
            let lender_targets: Vec<SlotId> = may
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if loan == lender => Some(*target),
                    _ => None,
                })
                .collect();
            for (returned, returned_target) in &returned_targets {
                // A forwarded frame can keep the original loan while its
                // yielded child is still held by the caller. Their targets
                // coincide, but reversing that existing parent edge would
                // make them suspend each other.
                if returned == lender
                    || super::transfer::loan_descends_from(may, *lender, *returned)
                {
                    continue;
                }
                let Some(lender_target) = lender_targets.iter().copied().find(|lender_target| {
                    caller_shape.is_in_storage_subtree(*returned_target, *lender_target)
                }) else {
                    continue;
                };
                let storage: BTreeSet<StorageRoleId> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::NeedsAddress(loan, storage) if loan == lender => Some(*storage),
                        _ => None,
                    })
                    .collect();
                let allocations: BTreeSet<AllocationRoleId> = may
                    .iter()
                    .filter_map(|fact| match fact {
                        MayFact::NeedsLifetime(loan, allocation) if loan == lender => {
                            Some(*allocation)
                        }
                        _ => None,
                    })
                    .collect();
                let lender_target = if caller_shape.is_owned_array_slot(lender_target) {
                    callee
                        .shape
                        .array_payload_index(*returned)
                        .flatten()
                        .and_then(|index| caller_shape.element_child(lender_target, index))
                        .unwrap_or(lender_target)
                } else {
                    lender_target
                };
                retargeted.entry(*returned).or_insert_with(|| {
                    (*lender, lender_target, storage.clone(), allocations.clone())
                });
            }
        }
    }
    retargeted
}

pub fn apply_exit(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
) -> AbstractState {
    apply_exit_labeled(
        callee_exit,
        callee,
        mapping,
        caller_suspended,
        caller_shape,
        ExitLabel::Ordinary,
    )
}

/// Apply one labelled callee exit to a suspended caller.
///
/// On `Err`, only the targets that came from explicit `vacant` arguments may
/// adopt the callee-reported vacancy. Targets also reached by an ordinary
/// reference keep their ordinary `Full` requirement. Other independently
/// existing caller obligations are left in place.
pub fn apply_exit_labeled(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    caller_suspended: &AbstractState,
    caller_shape: &ContextShape,
    label: ExitLabel,
) -> AbstractState {
    let mut result = caller_suspended.clone();
    for (key, _) in caller_suspended.iter() {
        if let Some(BaseState::Reachable { may, must }) = result.get_mut(key) {
            // A loan imported with an aggregate can reach past the immediate
            // parameter target (for example through a stored &mut bool).
            let targets = may
                .iter()
                .filter_map(|fact| match fact {
                    MayFact::Targets(loan, target) if mapping.shared_loans.contains(loan) => {
                        Some(*target)
                    }
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            must.retain(|fact| {
                !matches!(fact, MustFact::BoolValue(slot, _)
                if mapping.shared_targets.contains(slot) || targets.contains(slot))
            });
        }
    }
    let translated;
    let callee_exit = if mapping.entry_loan_aliases.is_empty() {
        callee_exit
    } else {
        let mut state = AbstractState::new();
        for (key, base) in callee_exit.iter() {
            let base = match base {
                BaseState::Reachable { may, must } => BaseState::reachable(
                    may.iter()
                        .map(|f| rename_loan(*f, &mapping.entry_loan_aliases))
                        .collect(),
                    must.clone(),
                ),
                BaseState::Unreachable => BaseState::Unreachable,
            };
            state.insert(key.clone(), base);
        }
        translated = state;
        &translated
    };
    let preserved_domain = preserved_domain_component(caller_suspended, &mapping.shared_targets);
    // An incoming loan ends at the call only when the callee no longer retains
    // it *and* the caller has no surviving holder of its own. A shared
    // reference is copied into the argument temporary, so dropping the callee's
    // parameter copy must not end the caller's original loan.
    // A callee parameter holder is destroyed when the call returns. Only a
    // holder that survives in the return subtree (or that already lives
    // outside the callee's local storage) keeps an incoming loan alive. Without
    // this distinction an ordinary `fn f(a: &mut T, b: &mut U)` helper leaves
    // its argument loans on the caller's dead temporary slots and poisons every
    // later borrow of the targets.
    let callee_preserved: BTreeSet<SlotId> =
        super::transfer::subtree_slots(&callee.shape, mapping.callee_return_slot)
            .into_iter()
            .collect();
    let mut callee_removed: BTreeSet<SlotId> = mapping
        .callee_local_roles
        .difference(&callee_preserved)
        .copied()
        .collect();
    // The caller's argument temporaries are consumed by the call. Their
    // holder facts may be echoed in the callee summary under the original
    // caller slot identity; they must not count as surviving retention.
    callee_removed.extend(mapping.argument_slots.iter().copied());
    callee_removed.extend(&mapping.consumed_argument_slots);
    let returned_lender_targets =
        returned_lender_targets(callee_exit, callee, mapping, caller_shape);
    let ended: BTreeSet<LoanRoleId> = mapping
        .shared_loans
        .iter()
        .copied()
        .filter(|loan| {
            !callee_exit
                .iter()
                .any(|(_, base)| loan_retained_outside(base, *loan, &callee_removed))
                && !state_holds_loan(caller_suspended, *loan, &mapping.shared_targets)
        })
        .collect();
    let retained_loans: BTreeSet<LoanRoleId> =
        mapping.shared_loans.difference(&ended).copied().collect();
    let mut ended_parent: BTreeMap<LoanRoleId, LoanRoleId> = BTreeMap::new();
    for loan in &ended {
        for (_, base) in caller_suspended.iter() {
            let BaseState::Reachable { may, .. } = base else {
                continue;
            };
            for fact in may {
                if let MayFact::Parent(child, parent) = fact {
                    if child == loan {
                        ended_parent.insert(*loan, *parent);
                    }
                }
            }
        }
    }
    let mut retained_target_slots: BTreeSet<SlotId> = BTreeSet::new();
    for (_, base) in result.iter().chain(callee_exit.iter()) {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        for fact in may {
            if let MayFact::Targets(loan, target) = fact {
                if retained_loans.contains(loan) {
                    retained_target_slots.insert(*target);
                }
            }
        }
    }

    let mut ended_targets: BTreeMap<LoanRoleId, BTreeSet<SlotId>> = BTreeMap::new();
    for (_, base) in result.iter() {
        let BaseState::Reachable { may, .. } = base else {
            continue;
        };
        for fact in may {
            if let MayFact::Targets(loan, target) = fact {
                if ended.contains(loan) {
                    ended_targets.entry(*loan).or_default().insert(*target);
                }
            }
        }
    }

    let mut merged: BTreeMap<crate::analysis::partitions::PartitionKey, Component> =
        BTreeMap::new();
    let mut boundary_slots = BTreeSet::new();
    let mut boundary_storage = BTreeSet::new();
    let mut boundary_allocations = BTreeSet::new();

    for (key, base) in callee_exit.iter() {
        let mut seed_slots: BTreeSet<SlotId> =
            std::iter::once(mapping.callee_return_slot).collect();
        seed_slots.extend(retained_target_slots.iter().copied());
        // Completion can release every loan of a borrowed frame. Its updated
        // state must still replace the caller's pre-call suspension.
        seed_slots.extend(mapping.borrowed_frames(caller_shape));
        let component = collect_component(
            base,
            &callee.shape,
            Some(caller_shape),
            &seed_slots,
            &retained_loans,
        );
        let return_seed: BTreeSet<SlotId> = std::iter::once(mapping.callee_return_slot).collect();
        let return_loans: BTreeSet<LoanRoleId> = collect_component(
            base,
            &callee.shape,
            Some(caller_shape),
            &return_seed,
            &BTreeSet::new(),
        )
        .loans;
        let field_pairs = field_pairs_between(
            &callee.shape,
            mapping.callee_return_slot,
            caller_shape,
            mapping.caller_destination_slot,
        );
        let mut slot_map: BTreeMap<SlotId, SlotId> = BTreeMap::new();
        let mut storage_map: BTreeMap<StorageRoleId, StorageRoleId> = BTreeMap::new();
        let mut allocation_map: BTreeMap<AllocationRoleId, AllocationRoleId> = BTreeMap::new();
        for (callee_field, caller_field) in field_pairs {
            slot_map.insert(callee_field, caller_field);
            if callee_field == mapping.callee_return_slot {
                continue;
            }
            for (callee_storage, caller_storage) in callee
                .shape
                .footprint(callee_field)
                .iter()
                .copied()
                .zip(caller_shape.footprint(caller_field).iter().copied())
            {
                storage_map.insert(callee_storage, caller_storage);
                if let (Some(callee_allocation), Some(caller_allocation)) = (
                    callee.shape.storage_allocation(callee_storage),
                    caller_shape.storage_allocation(caller_storage),
                ) {
                    allocation_map.insert(callee_allocation, caller_allocation);
                }
            }
            map_env_field_pair(
                &callee.shape,
                callee_field,
                caller_shape,
                caller_field,
                &mut slot_map,
                &mut storage_map,
                &mut allocation_map,
            );
        }
        // A returned callable value carries its capture package in environment
        // fields, which are not structural children. Map those fields positionally
        // so a closure returned across a boundary keeps its captures and loans.
        let callee_return_fields = callee
            .shape
            .env_field_slots(mapping.callee_return_slot)
            .to_vec();
        let caller_destination_fields = caller_shape
            .env_field_slots(mapping.caller_destination_slot)
            .to_vec();
        for index in 0..callee_return_fields
            .len()
            .min(caller_destination_fields.len())
        {
            let callee_field = callee_return_fields[index];
            let caller_field = caller_destination_fields[index];
            slot_map.insert(callee_field, caller_field);
            if let (Some(callee_storage), Some(caller_storage)) = (
                callee.shape.footprint(callee_field).first().copied(),
                caller_shape.footprint(caller_field).first().copied(),
            ) {
                storage_map.insert(callee_storage, caller_storage);
                if let (Some(callee_allocation), Some(caller_allocation)) = (
                    callee.shape.storage_allocation(callee_storage),
                    caller_shape.storage_allocation(caller_storage),
                ) {
                    allocation_map.insert(callee_allocation, caller_allocation);
                }
            }
        }
        let mut renamed =
            rename_component_with_roles(&component, &slot_map, &storage_map, &allocation_map);
        summarize_unmapped_fields(&callee.shape, base, &slot_map, &mut renamed.may);
        let (preserve_slots, preserve_storage, mut preserve_allocations) = preserve_sets(
            caller_shape,
            super::transfer::subtree_slots(caller_shape, mapping.caller_destination_slot)
                .into_iter()
                .chain(mapping.shared_targets.iter().copied()),
        );
        // A returned view keeps its domain allocation alive across the call.
        // The allocation role belongs to the creation site in the callee.
        for roles in callee.shape.matrix_roles_map().values() {
            if roles
                .domain_loans
                .iter()
                .chain(&roles.element_loans)
                .any(|loan| return_loans.contains(loan))
            {
                preserve_allocations.insert(roles.allocation);
            }
        }
        let mut filtered = filter_component(
            &renamed,
            mapping,
            &return_loans,
            &ended_parent,
            &preserve_slots,
            &preserve_storage,
            &preserve_allocations,
        );
        shift_component_family_keys(&mut filtered, &mapping.target_offsets, caller_shape);
        boundary_slots.extend(
            component
                .slots
                .iter()
                .copied()
                .filter(|slot| !mapping.callee_local_roles.contains(slot)),
        );
        boundary_storage.extend(
            component
                .storage
                .iter()
                .copied()
                .filter(|role| !mapping.callee_local_storage.contains(role)),
        );
        boundary_allocations.extend(
            component
                .allocations
                .iter()
                .copied()
                .filter(|role| !mapping.callee_local_allocations.contains(role)),
        );
        merged.insert(key.clone(), filtered);
    }

    // Only slots that the call actually replaces are removed from the
    // suspended caller: the destination subtree and the shared reference
    // targets. A callee summary can mention unrelated caller bindings that
    // were imported merely because they hold a loan into the returned frame;
    // removing those bindings would lose their independent presence facts.
    let mut replaced_slots: BTreeSet<SlotId> = std::iter::once(mapping.caller_destination_slot)
        .chain(caller_shape.field_descendants(mapping.caller_destination_slot))
        .chain(mapping.shared_targets.iter().copied())
        .collect();
    for target in &mapping.shared_targets {
        replaced_slots.extend(caller_shape.field_descendants(*target));
    }
    let mut remove_slots: BTreeSet<SlotId> = boundary_slots
        .intersection(&replaced_slots)
        .copied()
        .collect();
    remove_slots.insert(mapping.caller_destination_slot);
    remove_slots.extend(caller_shape.field_descendants(mapping.caller_destination_slot));
    // Retained incoming loans keep the caller's surviving holder facts. Only
    // ended loans are removed below; replacing them wholesale here would drop
    // a caller binding that was passed by shared-reference copy.
    remove_roles(
        &mut result,
        &remove_slots,
        &BTreeSet::new(),
        &boundary_storage,
        &boundary_allocations,
    );
    remove_roles(
        &mut result,
        &BTreeSet::new(),
        &ended,
        &BTreeSet::new(),
        &BTreeSet::new(),
    );

    for (key, component) in merged {
        insert_component(&mut result, &key, &component);
    }
    // The callee summary can still mention an incoming loan under a caller
    // temporary holder after the callee-local roles are filtered. An ended
    // loan must not be re-imported by that merge.
    remove_roles(
        &mut result,
        &BTreeSet::new(),
        &ended,
        &BTreeSet::new(),
        &BTreeSet::new(),
    );
    let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
    for key in keys {
        insert_component(&mut result, &key, &preserved_domain);
        if let (Some(original), Some(after)) = (
            caller_suspended.get(&key).and_then(BaseState::may),
            result.get_mut(&key),
        ) {
            for fact in original {
                if fact_mentions_loans(fact, &mapping.suspended_ancestors)
                    && !matches!(fact, MayFact::Parent(child, _) if ended.contains(child))
                {
                    after.insert_may(*fact);
                }
            }
        }
    }

    for (loan, targets) in ended_targets {
        let mode = caller_shape
            .loan_mode(loan)
            .or_else(|| callee.shape.loan_mode(loan))
            .or_else(|| {
                (caller_shape.is_matrix_element_loan(loan)
                    || callee.shape.is_matrix_element_loan(loan))
                .then_some(RefMode::Exclusive)
            });
        for target in targets {
            if matches!(mode, Some(RefMode::Exclusive)) {
                let clobbers_children =
                    mapping
                        .parameter_pairs
                        .iter()
                        .enumerate()
                        .any(|(index, (argument, _))| {
                            callee
                                .shape
                                .parameter_clears_children()
                                .get(index)
                                .copied()
                                .unwrap_or(false)
                                && (*argument == target
                                    || mapping.shared_targets.contains(&target)
                                    || reference_targets(caller_suspended, *argument)
                                        .contains(&target))
                        });
                transport_exclusive_target_fields(
                    callee_exit,
                    callee,
                    mapping,
                    &mut result,
                    caller_shape,
                    target,
                    clobbers_children,
                );
            }
            let still_targeted = result
                .iter()
                .any(|(_, base)| any_loan_targets(base, target));
            if still_targeted {
                continue;
            }
            let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
            for key in &keys {
                if let Some(base) = result.get_mut(key) {
                    base.insert_must(MustFact::can_read(target));
                    base.insert_must(MustFact::can_write(target));
                }
            }
            // An element borrow suspends its array family at family
            // granularity. Once the last loan targeting any member has ended,
            // restore the family base's access as well.
            if caller_shape.is_element_slot(target) {
                let Some(parent) = caller_shape.field_parent(target) else {
                    continue;
                };
                let family: BTreeSet<SlotId> = std::iter::once(parent)
                    .chain(caller_shape.field_descendants(parent))
                    .collect();
                let family_borrowed = result
                    .iter()
                    .any(|(_, base)| family.iter().any(|slot| any_loan_targets(base, *slot)));
                if !family_borrowed {
                    for key in &keys {
                        if let Some(base) = result.get_mut(key) {
                            base.insert_must(MustFact::can_read(parent));
                            base.insert_must(MustFact::can_write(parent));
                        }
                    }
                }
            }
        }
    }

    // On the error edge, an explicitly vacant argument may report its target as
    // vacant. Ordinary argument targets stay subject to the Full contract and
    // were already validated by the caller. Mixed partition evidence removes
    // the stale Full guarantee without inventing a definite vacancy.
    if matches!(label, ExitLabel::Err) {
        let vacant_only: BTreeSet<SlotId> = mapping
            .vacant_targets
            .difference(&mapping.ordinary_targets)
            .copied()
            .collect();
        for target in vacant_only {
            let is_field = caller_shape.is_field_slot(target);
            let full = if is_field {
                exit_guarantees(callee_exit, MustFact::field_full(target))
            } else {
                exit_guarantees(callee_exit, MustFact::full(target))
            };
            let vacant = if is_field {
                exit_guarantees(callee_exit, MustFact::field_vacant(target))
            } else {
                exit_guarantees(callee_exit, MustFact::vacant(target))
            };
            if full {
                continue;
            }
            // Keep the per-field state of a partially moved component on return.
            if !is_field
                && callee_exit
                    .iter()
                    .all(|(_, base)| fields_have_known_presence(base, caller_shape, target))
            {
                continue;
            }
            let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
            for key in keys {
                if let Some(base) = result.get_mut(&key) {
                    if is_field {
                        base.remove_must(MustFact::field_full(target));
                        base.remove_must(MustFact::can_read(target));
                        base.remove_must(MustFact::can_write(target));
                        if vacant {
                            base.insert_must(MustFact::field_vacant(target));
                        }
                    } else {
                        base.remove_must(MustFact::full(target));
                        base.remove_must(MustFact::owns(target));
                        base.remove_must(MustFact::can_read(target));
                        base.remove_must(MustFact::can_write(target));
                        if vacant {
                            base.insert_must(MustFact::vacant(target));
                        }
                    }
                }
            }
        }
    }

    // Transport coverage back through the same relation. Only the roles that
    // still belong to the returned component are exported: a callee may hold
    // additional live groups, but they are callee-local and must not reappear
    // in the caller. The caller's surviving mask loses exactly the roles the
    // callee took over and gains the translated returned roles, so a group the
    // caller never passed keeps blocking recombination.
    let mut return_relation = mapping.return_group_relations.clone();
    let mut returned_callee_roles: BTreeSet<GroupRoleId> = BTreeSet::new();
    let return_root = mapping.callee_return_slot;
    if let Some(role) = callee.shape.group_role(return_root) {
        returned_callee_roles.insert(role);
    }
    for slot in callee.shape.field_descendants(return_root) {
        if let Some(role) = callee.shape.group_role(slot) {
            returned_callee_roles.insert(role);
        }
    }
    for slot in callee.shape.env_field_slots(return_root) {
        if let Some(role) = callee.shape.group_role(*slot) {
            returned_callee_roles.insert(role);
        }
    }
    // Family fold on the return side: several callee groups may correspond to
    // one caller destination role.
    if let Some(destination_role) = caller_shape.group_role(mapping.caller_destination_slot) {
        let mapped: BTreeSet<GroupRoleId> =
            return_relation.iter().map(|(callee, _)| *callee).collect();
        let mut folded = Vec::new();
        for role in &returned_callee_roles {
            if !mapped.contains(role) {
                folded.push((*role, destination_role));
            }
        }
        return_relation.extend(folded);
    }
    let mut returned_callee_mask = GroupMask::empty();
    for role in &returned_callee_roles {
        if let Ok(next) = returned_callee_mask.with(role.raw()) {
            returned_callee_mask = next;
        }
    }
    let mut returned_covers: BTreeMap<DomainPortId, (GroupMask, bool)> = BTreeMap::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable { must, .. } = base else {
            continue;
        };
        for fact in must {
            let MustFact::Covers(port, mask) = *fact else {
                continue;
            };
            let filtered = mask.intersect(returned_callee_mask);
            if filtered.is_empty() {
                continue;
            }
            // Any covered role the callee did not return keeps a live group
            // that the caller cannot name. The caller's original coverage
            // requirement is then preserved so a recombination of only the
            // returned groups stays rejected, matching the intra-body rule for
            // a released-but-unexhausted group.
            let leftover = mask.intersect(returned_callee_mask) != mask;
            let translated = translate_group_mask(filtered, &return_relation);
            returned_covers
                .entry(port)
                .and_modify(|(existing, any_leftover)| {
                    *existing = existing.union(translated);
                    *any_leftover |= leftover;
                })
                .or_insert((translated, leftover));
        }
    }
    if !returned_covers.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for (port, (translated, leftover)) in returned_covers {
            let imported = mapping
                .imported_cover_roles
                .get(&port)
                .cloned()
                .unwrap_or_default();
            for key in &keys {
                if let Some(base) = result.get_mut(key) {
                    let mut next = cover_mask_in(base, port).unwrap_or_default();
                    if !leftover {
                        for role in &imported {
                            next.remove(*role);
                        }
                    }
                    next = next.union(translated);
                    set_cover_in(base, port, next);
                }
            }
        }
    }

    // A consumed argument temporary may be echoed in the callee summary under
    // its original caller-slot identity. That echo must not resurrect a
    // holder that the call already destroyed; otherwise a shared reference
    // copied into two temporaries would keep its loan alive after both
    // temporaries ended, blocking the lender after the surviving binding was
    // dropped.
    if !mapping.consumed_argument_slots.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for key in keys {
            if let Some(BaseState::Reachable { may, .. }) = result.get_mut(&key) {
                may.retain(|fact| {
                    !matches!(fact, MayFact::HeldBy(_, holder, _)
                        if mapping.consumed_argument_slots.contains(holder))
                });
            }
        }
    }
    // The caller's argument loan ends at the call, but a returned child loan
    // derived from it must keep the lender itself suspended. Retarget that
    // child at the lender target and inherit the lender's address/lifetime
    // requirements, so moving the lender or accessing a sibling stays blocked
    // until the result is dropped. The child remains the only loan held by the
    // result, keeping its dereference target unambiguous.
    if !returned_lender_targets.is_empty() {
        let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
        for key in keys {
            if let Some(BaseState::Reachable { may, .. }) = result.get_mut(&key) {
                for (child, (lender, target, storage, allocations)) in &returned_lender_targets {
                    let old_targets: Vec<SlotId> = may
                        .iter()
                        .filter_map(|fact| match fact {
                            MayFact::Targets(loan, slot) if loan == child => Some(*slot),
                            _ => None,
                        })
                        .collect();
                    for slot in old_targets {
                        may.remove(&MayFact::targets(*child, slot));
                    }
                    may.insert(MayFact::targets(*child, *target));
                    if caller_shape.loan_mode(*lender) == Some(RefMode::Exclusive)
                        || caller_suspended.iter().any(|(_, state)| {
                            state.may().is_some_and(|facts| {
                                facts.contains(&MayFact::SuspendsExclusive(*lender))
                            })
                        })
                    {
                        may.insert(MayFact::SuspendsExclusive(*child));
                    }
                    for storage in storage {
                        may.insert(MayFact::needs_address(*child, *storage));
                    }
                    for allocation in allocations {
                        may.insert(MayFact::needs_lifetime(*child, *allocation));
                    }
                    let parent = surviving_loan_ancestor(*lender, &ended_parent);
                    if ended.contains(lender) {
                        may.remove(&MayFact::parent(*child, *lender));
                    }
                    if parent != *child && !ended.contains(&parent) {
                        may.insert(MayFact::parent(*child, parent));
                    }
                }
            }
        }
    }
    result.normalize();
    result
}

fn shift_component_family_keys(
    component: &mut Component,
    offsets: &BTreeMap<SlotId, Option<u64>>,
    caller_shape: &ContextShape,
) {
    if offsets.is_empty() {
        return;
    }
    // Element-child facts from a subslice callee use view-relative indices.
    // The shifted family key below carries the hole at the correct caller
    // index; stale view-relative child vacancies would otherwise mark the
    // wrong caller element.
    let mut view_children: BTreeSet<SlotId> = BTreeSet::new();
    for root in offsets.keys() {
        view_children.extend(
            caller_shape
                .element_slots()
                .iter()
                .filter_map(|((base, _), child)| (*base == *root).then_some(*child)),
        );
    }
    let shifted: BTreeSet<MayFact> = component
        .may
        .iter()
        .copied()
        .filter(|fact| {
            !matches!(fact,
                MayFact::FieldInitialization(slot, _) if view_children.contains(slot))
        })
        .map(|fact| match fact {
            MayFact::FamilyMemberMoved(slot, key) => {
                let offset = offsets.get(&slot).copied().unwrap_or(Some(0));
                MayFact::family_member_moved(slot, key.shifted(offset))
            }
            other => other,
        })
        .collect();
    component.may = shifted;
    component.must.retain(|fact| match fact {
        MustFact::FieldFull(slot) | MustFact::FieldVacant(slot) => !view_children.contains(slot),
        _ => true,
    });
}

/// Known shared subslices that exclude every hole in the target.
fn shared_slice_ranges(
    shape: &ContextShape,
    body: &TypedBody,
    state: &AbstractState,
    holder: SlotId,
    target: SlotId,
) -> Option<BTreeMap<LoanRoleId, (u64, u64)>> {
    let mut ranges = BTreeMap::new();
    for (_, base) in state.iter() {
        let BaseState::Reachable { may, must } = base else {
            continue;
        };
        let mut covered = false;
        for fact in may {
            let MayFact::HeldBy(loan, slot, _) = fact else {
                continue;
            };
            if *slot != holder || !may.contains(&MayFact::targets(*loan, target)) {
                continue;
            }
            let range = if let Some(range) = shape.shared_slices.get(loan) {
                *range
            } else {
                let origin = shape.loan_origin(*loan)?;
                let super::shape::LoanOriginSite::Borrow(point) = shape.loan_origin_site(origin)?
                else {
                    return None;
                };
                let crate::mir::OperationKind::Borrow { source, .. } =
                    body.operation_at(*point)?.kind
                else {
                    return None;
                };
                let place = body.place(source)?;
                let [crate::mir::Projection::Subslice { start, end }] =
                    place.projections.as_slice()
                else {
                    return None;
                };
                if shape.direct_local_slot(place.base) != Some(target) {
                    return None;
                }
                let start = match start {
                    Some(local) => shape.constant_local(*local)?,
                    None => 0,
                };
                (start, shape.constant_local((*end)?)?)
            };
            if !super::transfer::range_excludes_holes(shape, must, may, target, range.0, range.1) {
                return None;
            }
            ranges.insert(*loan, range);
            covered = true;
        }
        if !covered {
            return None;
        }
    }
    Some(ranges)
}

/// Replace caller child/element facts with the callee's post-call subtree
/// state for one exclusive reference target.
///
/// A reference target is a shared slot identity across the boundary: the
/// callee's `Targets` facts name the same caller slot, not a renamed callee
/// parameter. Its declared descendants therefore also keep their caller slot
/// identities. The callee entry seeds those descendants as full, so anything
/// no longer definitely full after the call was moved out or destroyed by the
/// callee (including a length-changing intrinsic). Such descendants are
/// conservatively marked vacant rather than falling back to the caller's stale
/// whole-target `Full` guarantee.
fn transport_exclusive_target_fields(
    callee_exit: &AbstractState,
    callee: &PreparedBodyShape,
    mapping: &CallMapping,
    result: &mut AbstractState,
    caller_shape: &ContextShape,
    caller_root: SlotId,
    clobbers_children: bool,
) {
    let mut caller_slots: BTreeSet<SlotId> = BTreeSet::new();
    let mut stack = vec![caller_root];
    while let Some(slot) = stack.pop() {
        if !caller_slots.insert(slot) {
            continue;
        }
        stack.extend(caller_shape.field_children(slot).iter().copied());
        // Capture and generator-frame packages are not structural fields.
        // Callable dispatch and frame resumption map them through their own
        // boundary vocabulary, so an exclusive ordinary call must not guess
        // them vacant here.
    }

    // Map the caller target subtree onto the callee parameter subtree through
    // the same structural relation used on entry. The callee's facts are in
    // its own slot vocabulary; comparing caller slot ids directly would never
    // see a moved nested child.
    let mut caller_to_callee: BTreeMap<SlotId, SlotId> = BTreeMap::new();
    for (index, (argument, parameter)) in mapping.parameter_pairs.iter().enumerate() {
        let targets = mapping.argument_targets.get(index);
        let names_root = targets.is_some_and(|targets| targets.contains(&caller_root))
            || *argument == caller_root;
        if !names_root {
            continue;
        }
        let pairs = field_pairs_between(caller_shape, caller_root, &callee.shape, *parameter);
        for (caller_field, callee_field) in pairs {
            caller_to_callee.entry(caller_field).or_insert(callee_field);
        }
    }

    // A moved family member or cursor on a mapped callee slot means the callee
    // changed some element below it. Facts in a callee exit may mention either
    // that mapped callee slot or a caller target slot that crossed the boundary
    // as part of the referent component; both vocabulary domains are
    // authoritative here.
    // caller target slot that crossed the boundary as part of the referent
    // component. Both vocabularies are authoritative here.
    let mut caller_changed: BTreeSet<SlotId> = BTreeSet::new();
    for (_, base) in callee_exit.iter() {
        let BaseState::Reachable {
            may: callee_may, ..
        } = base
        else {
            continue;
        };
        for fact in callee_may {
            let changed = match *fact {
                MayFact::FamilyMemberMoved(slot, _) | MayFact::CursorMemberMoved(slot, _) => slot,
                _ => continue,
            };
            if caller_slots.contains(&changed) {
                caller_changed.insert(changed);
            }
            for (caller, callee_slot) in &caller_to_callee {
                if *callee_slot == changed {
                    caller_changed.insert(*caller);
                }
            }
        }
    }
    let subtree_changed = |root: SlotId| {
        caller_changed.iter().any(|slot| {
            *slot == root
                || caller_shape.field_parent(*slot) == Some(root)
                || caller_shape.field_base(*slot) == Some(root)
        })
    };
    // Ordinary field updates that leave no element-family mutation need no
    // descendant rewrite. Preserve the caller's per-field facts exactly as
    // before; only a moved family member, cursor, or a length-changing child
    // clear requires the conservative replacement below.
    if !clobbers_children && caller_changed.is_empty() {
        return;
    }

    let mut full: BTreeSet<SlotId> = BTreeSet::new();
    let mut vacant: BTreeSet<SlotId> = BTreeSet::new();
    let mut may: BTreeSet<MayFact> = BTreeSet::new();
    let mut moved_children: BTreeSet<SlotId> = BTreeSet::new();
    let mut unknown_children: BTreeSet<SlotId> = BTreeSet::new();
    let mut view_children: BTreeSet<SlotId> = BTreeSet::new();
    for root in mapping.target_offsets.keys() {
        view_children.extend(
            caller_shape
                .element_slots()
                .iter()
                .filter_map(|((base, _), child)| (*base == *root).then_some(*child)),
        );
    }
    for slot in &caller_slots {
        if view_children.contains(slot) {
            continue;
        }
        let mapped = caller_to_callee.get(slot).copied();
        // An unmapped child must not silently inherit a stale caller fact.
        // Preserve it only when the nearest mapped ancestor is unchanged: the
        // callee still guarantees that whole field full and recorded no
        // family-level mutation below it. Otherwise the child is
        // conservatively treated as not provably present.
        if mapped.is_none() {
            if *slot == caller_root {
                continue;
            }
            let mut ancestor = caller_shape.field_parent(*slot);
            let mut preserve = !clobbers_children;
            if preserve {
                while let Some(candidate) = ancestor {
                    if let Some(mapped) = caller_to_callee.get(&candidate).copied() {
                        preserve = (exit_guarantees(callee_exit, MustFact::field_full(mapped))
                            || exit_guarantees(callee_exit, MustFact::full(mapped)))
                            && !subtree_changed(candidate);
                        break;
                    }
                    ancestor = caller_shape.field_parent(candidate);
                }
            }
            if !preserve {
                unknown_children.insert(*slot);
            }
            // The caller slot itself may still carry direct field facts from
            // the boundary component even without a structural callee slot.
        }

        let mut fact_keys: BTreeSet<SlotId> = BTreeSet::new();
        if let Some(callee_slot) = mapped {
            fact_keys.insert(callee_slot);
        }
        fact_keys.insert(*slot);
        if fact_keys
            .iter()
            .any(|key| exit_guarantees(callee_exit, MustFact::field_full(*key)))
        {
            full.insert(*slot);
        } else if fact_keys
            .iter()
            .any(|key| exit_guarantees(callee_exit, MustFact::field_vacant(*key)))
        {
            vacant.insert(*slot);
        }
        for (_, base) in callee_exit.iter() {
            let BaseState::Reachable {
                may: callee_may, ..
            } = base
            else {
                continue;
            };
            for fact in callee_may {
                let key = match fact {
                    MayFact::FieldInitialization(candidate, _)
                    | MayFact::FamilyMemberMoved(candidate, _)
                    | MayFact::CursorMemberMoved(candidate, _)
                        if fact_keys.contains(candidate) =>
                    {
                        *candidate
                    }
                    _ => continue,
                };
                match *fact {
                    MayFact::FieldInitialization(_, alternative) => {
                        may.insert(MayFact::field_initialization(*slot, alternative));
                    }
                    MayFact::FamilyMemberMoved(_, key) => {
                        let offset = mapping.target_offsets.get(slot).copied().unwrap_or(Some(0));
                        let shifted = key.shifted(offset);
                        may.insert(MayFact::family_member_moved(*slot, shifted));
                        match shifted {
                            FamilyMemberKey::Constant(index) => {
                                if let Some(child) = caller_shape.element_child(*slot, index) {
                                    moved_children.insert(child);
                                }
                            }
                            FamilyMemberKey::Dynamic(_) | FamilyMemberKey::Unknown => {
                                moved_children.extend(
                                    caller_shape.element_slots().iter().filter_map(
                                        |((base, _), child)| (*base == *slot).then_some(*child),
                                    ),
                                );
                            }
                        }
                    }
                    MayFact::CursorMemberMoved(_, cursor) => {
                        may.insert(MayFact::cursor_member_moved(*slot, cursor));
                        moved_children.extend(
                            caller_shape
                                .element_slots()
                                .iter()
                                .filter_map(|((base, _), child)| {
                                    (*base == *slot).then_some(*child)
                                }),
                        );
                    }
                    _ => {}
                }
                let _ = key;
            }
        }
    }
    // A read-only or field-only helper may leave no per-child facts because
    // the referent is not a callee local. In that case the caller's subtree is
    // unchanged. A length-changing clear needs the conservative vacancy pass
    // even without per-child facts.
    if !clobbers_children
        && full.is_empty()
        && vacant.is_empty()
        && may.is_empty()
        && unknown_children.is_empty()
    {
        return;
    }
    let mut replaced: BTreeSet<SlotId> = full
        .iter()
        .chain(vacant.iter())
        .chain(moved_children.iter())
        .chain(unknown_children.iter())
        .copied()
        .collect();
    if clobbers_children {
        replaced.extend(
            caller_slots
                .iter()
                .copied()
                .filter(|slot| *slot != caller_root),
        );
    }
    if replaced.is_empty() && may.is_empty() {
        return;
    }
    let mut may_touched = replaced.clone();
    may_touched.insert(caller_root);
    let keys: Vec<_> = result.iter().map(|(key, _)| key.clone()).collect();
    for key in keys {
        let Some(base) = result.get_mut(&key) else {
            continue;
        };
        let stale_may: Vec<MayFact> = base
            .may()
            .map(|may| {
                may.iter()
                    .copied()
                    .filter(|fact| match fact {
                        MayFact::FieldInitialization(slot, _)
                        | MayFact::FamilyMemberMoved(slot, _)
                        | MayFact::CursorMemberMoved(slot, _) => may_touched.contains(slot),
                        _ => false,
                    })
                    .collect()
            })
            .unwrap_or_default();
        for slot in &replaced {
            base.remove_must(MustFact::field_full(*slot));
            base.remove_must(MustFact::field_vacant(*slot));
            base.remove_must(MustFact::can_read(*slot));
            base.remove_must(MustFact::can_write(*slot));
        }
        for fact in stale_may {
            base.remove_may(fact);
        }
        for slot in &replaced {
            if full.contains(slot) && !moved_children.contains(slot) {
                base.insert_must(MustFact::field_full(*slot));
                base.insert_must(MustFact::can_read(*slot));
            } else {
                base.insert_must(MustFact::field_vacant(*slot));
            }
        }
        for fact in &may {
            base.insert_may(*fact);
        }
    }
}

pub(super) fn fields_have_known_presence(
    base: &BaseState,
    caller_shape: &ContextShape,
    target: SlotId,
) -> bool {
    let Some(must) = base.must() else {
        return false;
    };
    let fields = caller_shape.field_descendants(target);
    !must.contains(&MustFact::vacant(target))
        && fields
            .iter()
            .any(|field| must.contains(&MustFact::field_full(*field)))
        && fields.iter().all(|field| {
            must.contains(&MustFact::field_full(*field))
                || must.contains(&MustFact::field_vacant(*field))
        })
}

/// Whether every reachable partition in an exit state guarantees `fact`.
fn exit_guarantees(state: &AbstractState, fact: MustFact) -> bool {
    let mut reachable = false;
    for (_, base) in state.iter() {
        let BaseState::Reachable { must, .. } = base else {
            continue;
        };
        reachable = true;
        if !must.contains(&fact) {
            return false;
        }
    }
    reachable
}
