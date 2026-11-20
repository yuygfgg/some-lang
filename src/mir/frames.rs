//! Generator frame layout data types.
//!
//! This milestone defines the prepared layout vocabulary only. The algorithm
//! that computes layouts, assigns frame states, and validates initialization is
//! part of later frame-preparation work and does not live here.

use std::collections::BTreeMap;

use crate::ids::{BlockId, BodyId, CleanupSetId, FrameStateId, LocalId, ScopeId, TypeId};

/// Prepared frame layouts keyed by generator body.
pub type FrameLayouts = BTreeMap<BodyId, FrameLayout>;

/// The prepared layout of one generator body.
///
/// The first implementation places every generator local in its frame. This
/// keeps frame identities stable and exposes all initialized fields to
/// suspension cleanup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameLayout {
    /// The generator body this layout belongs to.
    pub generator: BodyId,
    /// Frame slots in deterministic layout order.
    pub slots: Vec<FrameSlot>,
    /// States in deterministic preparation order.
    pub states: Vec<FrameState>,
    /// The constructor entry state.
    pub constructor_entry: FrameStateId,
    /// The completed state installed after generator cleanup.
    pub completed_state: FrameStateId,
}

impl FrameLayout {
    /// Create a layout with the required identities and no slots or states.
    pub fn new(
        generator: BodyId,
        constructor_entry: FrameStateId,
        completed_state: FrameStateId,
    ) -> Self {
        Self {
            generator,
            slots: Vec::new(),
            states: Vec::new(),
            constructor_entry,
            completed_state,
        }
    }

    /// Find the slot for one generator local.
    pub fn slot_for(&self, local: LocalId) -> Option<&FrameSlot> {
        self.slots.iter().find(|slot| slot.local == local)
    }

    /// Resolve a state by its deterministic preparation index.
    pub fn state_at(&self, index: usize) -> Option<&FrameState> {
        self.states.get(index)
    }
}

/// One generator local placed in the frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FrameSlot {
    /// The body-scoped local stored in this slot.
    pub local: LocalId,
    /// The resolved type of the slot.
    pub ty: TypeId,
}

impl FrameSlot {
    /// Construct a frame slot.
    pub const fn new(local: LocalId, ty: TypeId) -> Self {
        Self { local, ty }
    }
}

/// One suspension state: where to resume and which scopes and cleanup set are
/// active there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameState {
    /// The block to resume at, or `None` for the initial/completed state.
    pub resume_block: Option<BlockId>,
    /// Active lexical scopes in deterministic order.
    pub active_scopes: Vec<ScopeId>,
    /// The cleanup set that owns suspension-time cleanup.
    pub cleanup_set: CleanupSetId,
}

impl FrameState {
    /// Construct a frame state.
    pub fn new(
        resume_block: Option<BlockId>,
        active_scopes: Vec<ScopeId>,
        cleanup_set: CleanupSetId,
    ) -> Self {
        Self {
            resume_block,
            active_scopes,
            cleanup_set,
        }
    }
}
