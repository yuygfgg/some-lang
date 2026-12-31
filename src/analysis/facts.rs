//! Typed atomic facts for the abstract may/must domain.
//!
//! Every predicate has a fixed argument vocabulary taken from [`crate::ids`].
//! There are no string payloads, so equality, ordering, hashing, and dumps are
//! structural and deterministic.
//!
//! Symmetric relations (`MayAlias`, `Separate`, and `SameSource`) are
//! canonicalized by their convenience constructors and again on insertion into
//! an abstract state. The canonical spelling orders the two roles ascending.

use std::collections::BTreeSet;
use std::fmt;

use crate::ids::{
    AllocationRoleId, BoundaryPortId, DomainPortId, ImplementationId, LoanRoleId, LocalId, SlotId,
    StorageRoleId, TypeId,
};

/// An affine value carries its protocol obligation across moves and calls.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CompletionObligation {
    Join(crate::ids::BodyId, crate::ids::ProgramPoint),
    /// A task group must be drained before its creating activation returns.
    Drain(crate::ids::BodyId, crate::ids::ProgramPoint),
    /// A child context supplies a delayed outcome. One handle selects one
    /// outcome. A group combines the outcomes of its enrolled members.
    Child(
        crate::ids::ContextId,
        crate::ids::BodyId,
        crate::ids::ProgramPoint,
    ),
    Publish,
}

/// Resource whose exact field is hidden by an erased callable signature.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CapturedResource {
    Loan(LoanRoleId),
    Completion(CompletionObligation),
}

/// The target of a value-to-storage, value-to-loan, or value-to-input dependency.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum DependencyTarget {
    /// A storage cell or role.
    Cell(StorageRoleId),
    /// An allocation lifetime.
    Allocation(AllocationRoleId),
    /// A loan or borrowed capability.
    Loan(LoanRoleId),
    /// This frame saves a reference to its own storage. The role names the
    /// borrow site. Its body-local holder can be reused by another frame.
    SavedBorrow(LoanRoleId),
    /// The implementation saved in a callable local of this frame instance.
    /// The local slot alone is shared by every frame of the same body.
    FrameCallback(SlotId, ImplementationId),
    /// A formal input-capability port.
    Input(BoundaryPortId),
    /// Ownership of this value cannot cross a thread boundary.
    CurrentThread,
    /// Shared access to this value cannot cross a thread boundary.
    ThreadLocalSharing,
}

impl fmt::Display for DependencyTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DependencyTarget::Cell(role) => write!(f, "Cell({role})"),
            DependencyTarget::Allocation(role) => write!(f, "Allocation({role})"),
            DependencyTarget::Loan(role) => write!(f, "Loan({role})"),
            DependencyTarget::SavedBorrow(role) => write!(f, "SavedBorrow({role})"),
            DependencyTarget::FrameCallback(slot, id) => write!(f, "FrameCallback({slot}, {id})"),
            DependencyTarget::Input(port) => write!(f, "Input({port})"),
            DependencyTarget::CurrentThread => f.write_str("CurrentThread"),
            DependencyTarget::ThreadLocalSharing => f.write_str("ThreadLocalSharing"),
        }
    }
}

/// Possible cardinality classes for a represented occurrence.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CardinalityClass {
    /// The occurrence is known to be absent in this class.
    Zero,
    /// The occurrence may be present exactly once.
    One,
    /// The occurrence may be present more than once.
    Many,
}

impl fmt::Display for CardinalityClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CardinalityClass::Zero => f.write_str("Zero"),
            CardinalityClass::One => f.write_str("One"),
            CardinalityClass::Many => f.write_str("Many"),
        }
    }
}

/// A possible initialization alternative for a slot.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum InitAlternative {
    /// The slot may be initialized.
    Full,
    /// The slot may be vacant.
    Vacant,
}

impl fmt::Display for InitAlternative {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InitAlternative::Full => f.write_str("Full"),
            InitAlternative::Vacant => f.write_str("Vacant"),
        }
    }
}

/// Prepared restoration target/convention metadata.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RestorationContractId(u32);

impl RestorationContractId {
    /// Construct from a raw contract index.
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Alias for [`RestorationContractId::new`].
    pub const fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the raw contract index.
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Usize index for dense tables.
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for RestorationContractId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RestorationContractId({})", self.0)
    }
}

/// Number of machine words in a [`GroupMask`].
pub const GROUP_MASK_WORDS: usize = 8;

/// Number of addressable group-role indices in a [`GroupMask`].
pub const GROUP_MASK_BITS: u32 = (GROUP_MASK_WORDS as u32) * 64;

/// Error returned when a group-role index is outside the fixed mask universe.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct GroupMaskIndexError {
    index: u32,
}

impl GroupMaskIndexError {
    /// The rejected index.
    pub const fn index(self) -> u32 {
        self.index
    }
}

impl fmt::Display for GroupMaskIndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "group-role index {} exceeds the fixed mask maximum {}",
            self.index,
            GroupMask::max_index()
        )
    }
}

impl std::error::Error for GroupMaskIndexError {}

/// A fixed group-role index used by [`GroupMask`] coverage facts.
///
/// Preparation reserves these indices per prepared body. They name the
/// abstract groups produced by a source-domain partition operation: a full
/// matrix/row source, a split prefix or suffix, a taken selection, an append
/// destination, or a recombined whole. The index is stable for the lifetime of
/// the prepared shape and never names a runtime instance.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct GroupRoleId(u32);

impl GroupRoleId {
    /// Construct a group-role index without checking the mask width.
    ///
    /// Preparation uses [`GroupRoleId::checked`] so an out-of-universe index
    /// becomes a structured preparation error rather than a silently truncated
    /// mask member.
    pub const fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    /// Construct a group-role index when it fits the fixed mask universe.
    pub const fn checked(raw: u32) -> Option<Self> {
        if raw < GROUP_MASK_BITS {
            Some(Self(raw))
        } else {
            None
        }
    }

    /// The raw index used by [`GroupMask`].
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Alias for [`GroupRoleId::raw`].
    pub const fn index(self) -> u32 {
        self.0
    }
}

impl fmt::Display for GroupRoleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "GroupRoleId({})", self.0)
    }
}

/// A sorted deterministic bitmask over fixed group-role indices.
///
/// The mask is a copyable fixed-size bit set covering indices
/// `0..GROUP_MASK_BITS`. Iteration is always ascending, and the derived ordering
/// is the lexicographic order of its backing words, which is deterministic and
/// independent of insertion order.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct GroupMask {
    words: [u64; GROUP_MASK_WORDS],
}

impl GroupMask {
    /// The empty mask.
    pub const fn empty() -> Self {
        Self {
            words: [0; GROUP_MASK_WORDS],
        }
    }

    /// The largest group-role index that can be stored.
    pub const fn max_index() -> u32 {
        GROUP_MASK_BITS - 1
    }

    /// Build a mask containing exactly `index`.
    pub fn singleton(index: u32) -> Result<Self, GroupMaskIndexError> {
        let mut mask = Self::empty();
        mask.insert(index)?;
        Ok(mask)
    }

    /// Build a mask from an iterator of group-role indices.
    pub fn from_indices<I>(indices: I) -> Result<Self, GroupMaskIndexError>
    where
        I: IntoIterator<Item = u32>,
    {
        let mut mask = Self::empty();
        for index in indices {
            mask.insert(index)?;
        }
        Ok(mask)
    }

    /// Insert an index, returning whether the mask changed.
    ///
    /// Indices outside the fixed universe are rejected rather than silently
    /// truncated.
    pub fn insert(&mut self, index: u32) -> Result<bool, GroupMaskIndexError> {
        let (word, bit) = Self::position(index)?;
        let flag = 1_u64 << bit;
        let old = self.words[word];
        self.words[word] = old | flag;
        Ok(old & flag == 0)
    }

    /// Return a copy with `index` inserted.
    pub fn with(self, index: u32) -> Result<Self, GroupMaskIndexError> {
        let mut mask = self;
        mask.insert(index)?;
        Ok(mask)
    }

    /// Remove an index. Out-of-universe indices are ignored.
    pub fn remove(&mut self, index: u32) -> bool {
        let Some((word, bit)) = Self::position_opt(index) else {
            return false;
        };
        let flag = 1_u64 << bit;
        let old = self.words[word];
        self.words[word] = old & !flag;
        old & flag != 0
    }

    /// Test membership. Out-of-universe indices are not members.
    pub fn contains(self, index: u32) -> bool {
        let Some((word, bit)) = Self::position_opt(index) else {
            return false;
        };
        self.words[word] & (1_u64 << bit) != 0
    }

    /// Set union.
    pub fn union(self, other: Self) -> Self {
        let mut words = [0_u64; GROUP_MASK_WORDS];
        for (slot, (left, right)) in words.iter_mut().zip(self.words.iter().zip(&other.words)) {
            *slot = left | right;
        }
        Self { words }
    }

    /// Set intersection.
    pub fn intersect(self, other: Self) -> Self {
        let mut words = [0_u64; GROUP_MASK_WORDS];
        for (slot, (left, right)) in words.iter_mut().zip(self.words.iter().zip(&other.words)) {
            *slot = left & right;
        }
        Self { words }
    }

    /// True when every member of `self` is also a member of `other`.
    pub fn is_subset(self, other: Self) -> bool {
        self.words
            .iter()
            .zip(&other.words)
            .all(|(left, right)| left & !right == 0)
    }

    /// Number of set indices.
    pub fn len(self) -> usize {
        self.words
            .iter()
            .map(|word| word.count_ones() as usize)
            .sum()
    }

    /// True when no index is set.
    pub fn is_empty(self) -> bool {
        self.words.iter().all(|word| *word == 0)
    }

    /// Iterate set indices in ascending order.
    pub fn iter(self) -> impl Iterator<Item = u32> {
        (0..GROUP_MASK_BITS).filter(move |index| self.contains(*index))
    }

    /// Collect set indices in ascending order.
    pub fn indices(self) -> Vec<u32> {
        self.iter().collect()
    }

    fn position(index: u32) -> Result<(usize, u32), GroupMaskIndexError> {
        Self::position_opt(index).ok_or(GroupMaskIndexError { index })
    }

    fn position_opt(index: u32) -> Option<(usize, u32)> {
        if index >= GROUP_MASK_BITS {
            return None;
        }
        Some(((index / 64) as usize, index % 64))
    }
}

impl fmt::Display for GroupMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (position, index) in self.iter().enumerate() {
            if position > 0 {
                f.write_str(",")?;
            }
            write!(f, "{index}")?;
        }
        f.write_str("}")
    }
}

/// The identity of one element-family member consumed by a dynamic index move.
///
/// Constants identify absolute or view-relative indices. A dynamic key
/// identifies the evaluated index only within the current body.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum FamilyMemberKey {
    /// A provably constant element index.
    Constant(u64),
    /// A constant index relative to an immutable slice parameter.
    Relative(SlotId, u64),
    /// An index supplied by one body local.
    Dynamic(LocalId),
    /// An exclusive grant fixes one element for the lifetime of the loan.
    /// The place identifies a structural path inside that element.
    Borrowed(LoanRoleId, crate::ids::BodyId, crate::ids::PlaceId),
    /// The position in the parent array is unknown after a view or layout change.
    Unknown,
}

impl FamilyMemberKey {
    pub(super) fn from_index(index: Option<u64>, local: LocalId) -> Self {
        index.map_or(Self::Dynamic(local), Self::Constant)
    }

    /// A boundary cannot transport a body-local index or descriptor identity.
    pub(super) fn outside_body(self) -> Self {
        match self {
            Self::Dynamic(_) | Self::Relative(..) | Self::Borrowed(..) => Self::Unknown,
            other => other,
        }
    }

    pub(super) fn shifted(self, offset: Option<u64>) -> Self {
        match (self, offset) {
            // Parameter identities are local to one activation.
            (Self::Relative(..) | Self::Borrowed(..), _) => Self::Unknown,
            (_, Some(0)) => self,
            (Self::Constant(index), Some(start)) => index
                .checked_add(start)
                .map_or(Self::Unknown, Self::Constant),
            _ => Self::Unknown,
        }
    }
}

impl fmt::Display for FamilyMemberKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FamilyMemberKey::Constant(index) => write!(f, "Constant({index})"),
            FamilyMemberKey::Relative(view, index) => write!(f, "Relative({view}, {index})"),
            FamilyMemberKey::Dynamic(local) => write!(f, "Dynamic({local})"),
            FamilyMemberKey::Borrowed(loan, body, place) => {
                write!(f, "Borrowed({loan}, {body}, {place})")
            }
            FamilyMemberKey::Unknown => f.write_str("Unknown"),
        }
    }
}

/// Objects currently being destroyed must stay in place. Their owned fields
/// can be replaced but cannot be left vacant.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum DropGuard {
    Receiver,
    Field,
}

/// Public guarantees that enclosed a loan before its field layout was erased.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SharedLoanSummary {
    /// Type of the complete value that received the erased fields.
    pub container: TypeId,
    /// The public Send contract covers this shared loan.
    pub send: bool,
    /// The public Sync contract covers this shared loan.
    pub sync: bool,
}

/// A possible fact. `may` sets are not guarantees.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum MayFact {
    /// A value depends on a storage, allocation, loan, or input target.
    Depends(SlotId, DependencyTarget),
    /// A loan may be live.
    LiveLoan(LoanRoleId),
    /// A returned reborrow keeps its exclusive lender suspended.
    SuspendsExclusive(LoanRoleId),
    /// A returned field reference keeps the argument borrowed at its
    /// original extent, while Targets identifies the precise referent.
    Suspends(LoanRoleId, SlotId),
    /// A loan to an inner array or callback keeps its member path after
    /// the parent holder dies. The index belongs to the lender's layout.
    MemberPath(LoanRoleId, Option<(TypeId, u32)>),
    /// A descriptor keeps its own origin even when several live slices
    /// share a borrow site. A missing index represents an unknown start.
    ViewOffset(LoanRoleId, SlotId, crate::ids::BodyId, Option<u64>),
    /// Protection on an exclusive access path, including a forwarded reborrow.
    DropGuard(LoanRoleId, DropGuard),
    /// A slot retains a loan. An optional summary describes the public
    /// thread guarantees that cover the loan while the value stays whole.
    HeldBy(LoanRoleId, SlotId, Option<SharedLoanSummary>),
    /// A loan may target a slot.
    Targets(LoanRoleId, SlotId),
    /// A loan may have a parent loan.
    Parent(LoanRoleId, LoanRoleId),
    /// A loan may require the address of a storage role.
    NeedsAddress(LoanRoleId, StorageRoleId),
    /// A loan may require an allocation lifetime.
    NeedsLifetime(LoanRoleId, AllocationRoleId),
    /// A loan may carry a restoration obligation.
    RestoreOnEnd(LoanRoleId, RestorationContractId),
    /// A slot may have the given cardinality.
    Cardinality(SlotId, CardinalityClass),
    /// A slot may have the given initialization alternative.
    Initialization(SlotId, InitAlternative),
    /// A prepared aggregate field slot may have the given initialization
    /// alternative. Field facts are kept separate from whole-slot facts so a
    /// partially moved aggregate keeps its parent usable.
    FieldInitialization(SlotId, InitAlternative),
    /// Two storage roles may alias. Canonicalized ascending.
    MayAlias(StorageRoleId, StorageRoleId),
    /// A slot may carry the given implementation label.
    Implementation(SlotId, ImplementationId),
    /// Destroying an outstanding task or claim would lose its protocol obligation.
    Outstanding(SlotId, CompletionObligation),
    /// The capture slot temporarily holds a resource from an inline field.
    /// The source slot identifies the field path, not live storage.
    CapturedField(SlotId, SlotId, CapturedResource),
    /// One dynamic member of a prepared element family was moved.
    ///
    /// `SlotId` is the aggregate family base and [`FamilyMemberKey`] identifies
    /// the selected member. A second ordinary dynamic move is rejected unless
    /// its key is provably distinct from every recorded key.
    FamilyMemberMoved(SlotId, FamilyMemberKey),
    /// The advancing cursor of one sequence `for` loop consumed a member.
    ///
    /// The local is the loop's prepared cursor role. Repeated cursor moves
    /// across a backedge carry the same fixed fact, so the loop reaches a fixed
    /// point without allocating new roles.
    CursorMemberMoved(SlotId, LocalId),
}

impl MayFact {
    /// The holder of a restriction that survives erasure of a nested value.
    /// An implementation or initialization state applies only to its own slot.
    pub(super) fn retained_holder(self) -> Option<SlotId> {
        match self {
            Self::Depends(slot, _)
            | Self::HeldBy(_, slot, _)
            | Self::Outstanding(slot, _)
            | Self::CapturedField(slot, ..) => Some(slot),
            _ => None,
        }
    }

    pub(super) fn captured_resource(self) -> Option<(SlotId, CapturedResource)> {
        match self {
            Self::HeldBy(loan, slot, _) => Some((slot, CapturedResource::Loan(loan))),
            Self::Outstanding(slot, obligation) => {
                Some((slot, CapturedResource::Completion(obligation)))
            }
            _ => None,
        }
    }

    pub(super) fn ends_with_loans(&self, ending: &BTreeSet<LoanRoleId>) -> bool {
        match self {
            Self::LiveLoan(loan)
            | Self::HeldBy(loan, _, _)
            | Self::Targets(loan, _)
            | Self::Suspends(loan, _)
            | Self::NeedsAddress(loan, _)
            | Self::NeedsLifetime(loan, _)
            | Self::SuspendsExclusive(loan)
            | Self::MemberPath(loan, _)
            | Self::ViewOffset(loan, ..)
            | Self::DropGuard(loan, _)
            | Self::RestoreOnEnd(loan, _) => ending.contains(loan),
            Self::Parent(child, parent) => ending.contains(child) || ending.contains(parent),
            Self::CapturedField(_, _, CapturedResource::Loan(loan)) => ending.contains(loan),
            Self::Depends(_, _)
            | Self::Cardinality(_, _)
            | Self::Initialization(_, _)
            | Self::FieldInitialization(_, _)
            | Self::MayAlias(_, _)
            | Self::CapturedField(_, _, CapturedResource::Completion(_))
            | Self::Outstanding(_, _)
            | Self::Implementation(_, _)
            | Self::FamilyMemberMoved(_, _)
            | Self::CursorMemberMoved(_, _) => false,
        }
    }

    /// Construct a dependency fact.
    pub const fn depends(slot: SlotId, target: DependencyTarget) -> Self {
        Self::Depends(slot, target)
    }

    /// Construct a live-loan fact.
    pub const fn live_loan(loan: LoanRoleId) -> Self {
        Self::LiveLoan(loan)
    }

    /// Construct a holder fact.
    pub const fn held_by(loan: LoanRoleId, slot: SlotId) -> Self {
        Self::HeldBy(loan, slot, None)
    }

    /// Construct a target fact.
    pub const fn targets(loan: LoanRoleId, slot: SlotId) -> Self {
        Self::Targets(loan, slot)
    }

    /// Construct a parent-loan fact.
    pub const fn parent(loan: LoanRoleId, parent: LoanRoleId) -> Self {
        Self::Parent(loan, parent)
    }

    /// Construct an address-requirement fact.
    pub const fn needs_address(loan: LoanRoleId, storage: StorageRoleId) -> Self {
        Self::NeedsAddress(loan, storage)
    }

    /// Construct a lifetime-requirement fact.
    pub const fn needs_lifetime(loan: LoanRoleId, allocation: AllocationRoleId) -> Self {
        Self::NeedsLifetime(loan, allocation)
    }

    /// Construct a restoration-obligation fact.
    pub const fn restore_on_end(loan: LoanRoleId, contract: RestorationContractId) -> Self {
        Self::RestoreOnEnd(loan, contract)
    }

    /// Construct a cardinality fact.
    pub const fn cardinality(slot: SlotId, class: CardinalityClass) -> Self {
        Self::Cardinality(slot, class)
    }

    /// Construct an initialization fact.
    pub const fn initialization(slot: SlotId, alternative: InitAlternative) -> Self {
        Self::Initialization(slot, alternative)
    }

    /// Construct a field-initialization fact.
    pub const fn field_initialization(slot: SlotId, alternative: InitAlternative) -> Self {
        Self::FieldInitialization(slot, alternative)
    }

    /// Construct a canonical may-alias fact.
    pub fn may_alias(left: StorageRoleId, right: StorageRoleId) -> Self {
        let (left, right) = ordered_pair(left, right);
        Self::MayAlias(left, right)
    }

    /// Construct an implementation fact.
    pub const fn implementation(slot: SlotId, implementation: ImplementationId) -> Self {
        Self::Implementation(slot, implementation)
    }

    /// Construct a dynamic family-member move fact.
    pub const fn family_member_moved(slot: SlotId, key: FamilyMemberKey) -> Self {
        Self::FamilyMemberMoved(slot, key)
    }

    /// Construct a sequence cursor move fact.
    pub const fn cursor_member_moved(slot: SlotId, cursor: LocalId) -> Self {
        Self::CursorMemberMoved(slot, cursor)
    }

    /// Canonicalize symmetric payloads.
    pub fn canonicalize(self) -> Self {
        match self {
            MayFact::MayAlias(left, right) => MayFact::may_alias(left, right),
            other => other,
        }
    }
}

impl fmt::Display for MayFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MayFact::Depends(slot, target) => write!(f, "Depends({slot}, {target})"),
            MayFact::LiveLoan(loan) => write!(f, "LiveLoan({loan})"),
            MayFact::Suspends(loan, slot) => write!(f, "Suspends({loan}, {slot})"),
            MayFact::SuspendsExclusive(loan) => write!(f, "SuspendsExclusive({loan})"),
            MayFact::MemberPath(loan, path) => write!(f, "MemberPath({loan}, {path:?})"),
            MayFact::ViewOffset(loan, holder, scope, offset) => {
                write!(f, "ViewOffset({loan}, {holder}, {scope}, {offset:?})")
            }
            MayFact::DropGuard(loan, guard) => write!(f, "DropGuard({loan}, {guard:?})"),
            MayFact::HeldBy(loan, slot, None) => write!(f, "HeldBy({loan}, {slot})"),
            MayFact::HeldBy(loan, slot, Some(summary)) => {
                write!(f, "HeldBy({loan}, {slot}, {summary:?})")
            }
            MayFact::Targets(loan, slot) => write!(f, "Targets({loan}, {slot})"),
            MayFact::Parent(loan, parent) => write!(f, "Parent({loan}, {parent})"),
            MayFact::NeedsAddress(loan, storage) => {
                write!(f, "NeedsAddress({loan}, {storage})")
            }
            MayFact::NeedsLifetime(loan, allocation) => {
                write!(f, "NeedsLifetime({loan}, {allocation})")
            }
            MayFact::RestoreOnEnd(loan, contract) => {
                write!(f, "RestoreOnEnd({loan}, {contract})")
            }
            MayFact::Cardinality(slot, class) => write!(f, "Cardinality({slot}, {class})"),
            MayFact::Initialization(slot, alternative) => {
                write!(f, "Initialization({slot}, {alternative})")
            }
            MayFact::FieldInitialization(slot, alternative) => {
                write!(f, "FieldInitialization({slot}, {alternative})")
            }
            MayFact::MayAlias(left, right) => write!(f, "MayAlias({left}, {right})"),
            MayFact::Implementation(slot, implementation) => {
                write!(f, "Implementation({slot}, {implementation})")
            }
            MayFact::CapturedField(slot, field, resource) => {
                write!(f, "CapturedField({slot}, {field}, {resource:?})")
            }
            MayFact::Outstanding(slot, obligation) => {
                write!(f, "Outstanding({slot}, {obligation:?})")
            }
            MayFact::FamilyMemberMoved(slot, key) => {
                write!(f, "FamilyMemberMoved({slot}, {key})")
            }
            MayFact::CursorMemberMoved(slot, cursor) => {
                write!(f, "CursorMemberMoved({slot}, {cursor})")
            }
        }
    }
}

/// A guaranteed fact. `must` sets are definite guarantees.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum MustFact {
    /// A storage role is valid.
    ValidStorage(StorageRoleId),
    /// A slot is definitely initialized.
    Full(SlotId),
    /// A whole owned array is known to contain no elements.
    EmptyArray(SlotId),
    /// The next insertion lies in or just past the prepared prefix.
    /// The finite prefix bounds this exact length observation.
    AppendPosition(SlotId, u64),
    /// Every member's array at this prepared path is empty.
    /// The path number is one-based and bounded by the element type.
    EmptyArraysAt(SlotId, u32),
    /// Every path enrolled a child at this site in the given task group.
    /// Different implementations of the same site remain alternatives.
    Enrolled(SlotId, crate::ids::BodyId, crate::ids::ProgramPoint),
    /// This particular child summary is present on every path to the drain.
    EnrolledChild(
        SlotId,
        crate::ids::BodyId,
        crate::ids::ProgramPoint,
        crate::ids::ContextId,
    ),
    /// No possible member selects the variant that owns this payload.
    /// A selected value can retain this proof after it leaves its array.
    InactivePayload(SlotId),
    /// The current Boolean value in this slot.
    BoolValue(SlotId, bool),
    /// A slot is definitely vacant.
    Vacant(SlotId),
    /// The owned box chain ends at a vacant cell of this type.
    VacantPayload(SlotId, TypeId),
    /// A prepared aggregate field slot is definitely initialized.
    FieldFull(SlotId),
    /// A prepared aggregate field slot is definitely vacant.
    FieldVacant(SlotId),
    /// A generator frame slot has reached the completed state.
    ///
    /// This is a fixed, monotone observation: once a frame is completed, a
    /// later resume produces `Option::None` without running generator cleanup
    /// again. It is compatible with `Full`/`Owns`; a completed frame is still a
    /// present owned value that can be moved or destroyed.
    FrameCompleted(SlotId),
    /// Every path gives this shared handle or claim the same allocation origin.
    SharedOrigin(SlotId, crate::ids::GroupOriginId),
    /// Every implementation that has this capture supplies its value.
    /// This does not guarantee the capture exists in all implementations.
    CaptureReady(SlotId),
    /// A slot owns its resource.
    Owns(SlotId),
    /// A slot controls a package.
    ControlsPackage(SlotId),
    /// A slot is readable.
    CanRead(SlotId),
    /// A slot is writable.
    CanWrite(SlotId),
    /// Two slots are separate. Canonicalized ascending.
    Separate(SlotId, SlotId),
    /// A slot belongs to a domain port.
    BelongsTo(SlotId, DomainPortId),
    /// Two slots have the same source. Canonicalized ascending.
    SameSource(SlotId, SlotId),
    /// The descriptor in this slot selects elements of one known array.
    /// Different live instances of the same loan role can have different roots.
    ViewRoot(SlotId, SlotId),
    /// A domain port exactly covers a fixed group mask.
    Covers(DomainPortId, GroupMask),
}

impl MustFact {
    /// Construct a valid-storage fact.
    pub const fn valid_storage(storage: StorageRoleId) -> Self {
        Self::ValidStorage(storage)
    }

    /// Construct a definite-full fact.
    pub const fn full(slot: SlotId) -> Self {
        Self::Full(slot)
    }

    /// Construct a definite-vacancy fact.
    pub const fn vacant(slot: SlotId) -> Self {
        Self::Vacant(slot)
    }

    /// Construct a definite field-full fact.
    pub const fn field_full(slot: SlotId) -> Self {
        Self::FieldFull(slot)
    }

    /// Construct a definite field-vacancy fact.
    pub const fn field_vacant(slot: SlotId) -> Self {
        Self::FieldVacant(slot)
    }

    /// Construct a frame-completed fact.
    pub const fn frame_completed(slot: SlotId) -> Self {
        Self::FrameCompleted(slot)
    }

    /// Construct an ownership fact.
    pub const fn owns(slot: SlotId) -> Self {
        Self::Owns(slot)
    }

    /// Construct a package-control fact.
    pub const fn controls_package(slot: SlotId) -> Self {
        Self::ControlsPackage(slot)
    }

    /// Construct a readable fact.
    pub const fn can_read(slot: SlotId) -> Self {
        Self::CanRead(slot)
    }

    /// Construct a writable fact.
    pub const fn can_write(slot: SlotId) -> Self {
        Self::CanWrite(slot)
    }

    /// Construct a canonical separation fact.
    pub fn separate(left: SlotId, right: SlotId) -> Self {
        let (left, right) = ordered_pair(left, right);
        Self::Separate(left, right)
    }

    /// Construct a domain-membership fact.
    pub const fn belongs_to(slot: SlotId, port: DomainPortId) -> Self {
        Self::BelongsTo(slot, port)
    }

    /// Construct a canonical same-source fact.
    pub fn same_source(left: SlotId, right: SlotId) -> Self {
        let (left, right) = ordered_pair(left, right);
        Self::SameSource(left, right)
    }

    /// Construct a coverage fact.
    pub const fn covers(port: DomainPortId, groups: GroupMask) -> Self {
        Self::Covers(port, groups)
    }

    /// Canonicalize symmetric payloads.
    pub fn canonicalize(self) -> Self {
        match self {
            MustFact::Separate(left, right) => MustFact::separate(left, right),
            MustFact::SameSource(left, right) => MustFact::same_source(left, right),
            other => other,
        }
    }
}

impl fmt::Display for MustFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MustFact::ValidStorage(storage) => write!(f, "ValidStorage({storage})"),
            MustFact::Full(slot) => write!(f, "Full({slot})"),
            MustFact::EmptyArray(slot) => write!(f, "EmptyArray({slot})"),
            MustFact::AppendPosition(slot, i) => write!(f, "AppendPosition({slot}, {i})"),
            MustFact::EmptyArraysAt(slot, depth) => write!(f, "EmptyArraysAt({slot}, {depth})"),
            MustFact::InactivePayload(slot) => write!(f, "InactivePayload({slot})"),
            MustFact::Enrolled(slot, body, point) => {
                write!(f, "Enrolled({slot}, {body}, {point:?})")
            }
            MustFact::EnrolledChild(slot, body, point, child) => {
                write!(f, "EnrolledChild({slot}, {body}, {point:?}, {child})")
            }
            MustFact::BoolValue(slot, value) => write!(f, "BoolValue({slot}, {value})"),
            MustFact::Vacant(slot) => write!(f, "Vacant({slot})"),
            MustFact::VacantPayload(slot, ty) => write!(f, "VacantPayload({slot}, {ty})"),
            MustFact::FieldFull(slot) => write!(f, "FieldFull({slot})"),
            MustFact::FieldVacant(slot) => write!(f, "FieldVacant({slot})"),
            MustFact::CaptureReady(slot) => write!(f, "CaptureReady({slot})"),
            MustFact::SharedOrigin(slot, group) => write!(f, "SharedOrigin({slot}, {group})"),
            MustFact::FrameCompleted(slot) => write!(f, "FrameCompleted({slot})"),
            MustFact::Owns(slot) => write!(f, "Owns({slot})"),
            MustFact::ControlsPackage(slot) => write!(f, "ControlsPackage({slot})"),
            MustFact::CanRead(slot) => write!(f, "CanRead({slot})"),
            MustFact::CanWrite(slot) => write!(f, "CanWrite({slot})"),
            MustFact::Separate(left, right) => write!(f, "Separate({left}, {right})"),
            MustFact::BelongsTo(slot, port) => write!(f, "BelongsTo({slot}, {port})"),
            MustFact::SameSource(left, right) => write!(f, "SameSource({left}, {right})"),
            MustFact::ViewRoot(view, root) => write!(f, "ViewRoot({view}, {root})"),
            MustFact::Covers(port, groups) => write!(f, "Covers({port}, {groups})"),
        }
    }
}

fn ordered_pair<T: Ord>(left: T, right: T) -> (T, T) {
    if left <= right {
        (left, right)
    } else {
        (right, left)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symmetric_constructors_are_canonical() {
        let a = StorageRoleId::from_u32(1);
        let b = StorageRoleId::from_u32(9);
        assert_eq!(MayFact::may_alias(a, b), MayFact::may_alias(b, a));

        let x = SlotId::from_u32(1);
        let y = SlotId::from_u32(9);
        assert_eq!(MustFact::separate(x, y), MustFact::separate(y, x));
        assert_eq!(MustFact::same_source(x, y), MustFact::same_source(y, x));
    }

    #[test]
    fn frame_completed_has_a_fixed_spelling_and_order() {
        let slot = SlotId::from_u32(3);
        let fact = MustFact::frame_completed(slot);
        assert_eq!(fact, MustFact::FrameCompleted(slot));
        assert_eq!(fact.to_string(), "FrameCompleted(SlotId(3))");
        let facts: std::collections::BTreeSet<MustFact> =
            [fact, MustFact::full(slot)].into_iter().collect();
        let ordered: Vec<String> = facts.iter().map(ToString::to_string).collect();
        assert_eq!(
            ordered,
            vec![
                "Full(SlotId(3))".to_owned(),
                "FrameCompleted(SlotId(3))".to_owned()
            ]
        );
    }

    #[test]
    fn group_masks_are_sorted_and_support_set_operations() {
        let left = GroupMask::from_indices([5, 1, 5]).unwrap();
        let right = GroupMask::from_indices([1, 7]).unwrap();
        assert_eq!(left.indices(), vec![1, 5]);
        assert_eq!(left.union(right).indices(), vec![1, 5, 7]);
        assert_eq!(left.intersect(right).indices(), vec![1]);
        assert!(GroupMask::singleton(1).unwrap().is_subset(left));
        assert!(!left.is_subset(right));
        assert!(left.contains(5));
        assert!(!left.contains(6));
        assert!(GroupMask::from_indices([GROUP_MASK_BITS]).is_err());
    }
}
