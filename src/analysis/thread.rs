//! Thread restrictions belong to live values. A loan transmits the access mode
//! of its referent; it does not transfer ownership of all connected storage.

use std::collections::{BTreeMap, BTreeSet};

use super::facts::{DependencyTarget, MayFact, MustFact, SharedLoanSummary};
use super::shape::ContextShape;
use super::state::AbstractState;
use crate::ids::{SlotId, TypeId};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::markers::{marker_property, nominal_contract, Marker};
use crate::types::{RefMode, TypeInterner, TypeKind};

fn dependency(slot: SlotId, marker: Marker) -> MayFact {
    let target = match marker {
        Marker::Send => DependencyTarget::CurrentThread,
        Marker::Sync => DependencyTarget::ThreadLocalSharing,
        Marker::Copy => unreachable!("only Send and Sync constrain thread access"),
    };
    MayFact::depends(slot, target)
}

/// A nominal declaration can override structural traversal at its own boundary.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Contract {
    send: Option<bool>,
    sync: Option<bool>,
    // The lifetime handle admits exclusive access to its payload.
    handoff: bool,
    // A loan summary applies only to the complete value that received it.
    container: Option<TypeId>,
}

impl SharedLoanSummary {
    fn covers(self, contract: Contract, access: Marker) -> bool {
        Some(self.container) == contract.container
            && match access {
                Marker::Send => self.send,
                Marker::Sync => self.sync,
                Marker::Copy => unreachable!("only Send and Sync constrain thread access"),
            }
    }
}

impl Contract {
    pub(super) fn is_shared_handle(self) -> bool {
        self.handoff
    }

    fn get(self, access: Marker) -> Option<bool> {
        match access {
            Marker::Send => self.send,
            Marker::Sync => self.sync,
            Marker::Copy => None,
        }
    }

    fn of(defs: &Definitions, types: &TypeInterner, ty: TypeId) -> Self {
        let mut result = match types.get(ty) {
            Some(TypeKind::Nominal { definition, .. }) => {
                let Some(def) = defs.type_def(*definition) else {
                    return Self::default();
                };
                if def.builtin() == Some(BuiltinType::TaskGroup) {
                    return Self {
                        send: Some(false),
                        sync: Some(false),
                        ..Self::default()
                    };
                }
                Self {
                    send: nominal_contract(defs, *definition, Marker::Send),
                    sync: nominal_contract(defs, *definition, Marker::Sync),
                    handoff: def.builtin() == Some(BuiltinType::Shared),
                    container: Some(ty),
                }
            }
            Some(TypeKind::Reference { mode, target }) => {
                let referent = Self::of(defs, types, *target);
                // A projected reference can share its coarse loan target with
                // other fields. Keep the restriction of the selected field.
                Self {
                    send: referent
                        .get(Marker::Send.through_reference(*mode))
                        .filter(|v| !*v),
                    sync: referent.sync.filter(|v| !*v),
                    ..Self::default()
                }
            }
            Some(TypeKind::Tuple(_) | TypeKind::InlineArray { .. } | TypeKind::Closure { .. }) => {
                Self {
                    container: Some(ty),
                    ..Self::default()
                }
            }
            _ => Self::default(),
        };
        // A uniform guarantee also covers an opaque container whose slots
        // coalesce its payload and its representation. A failed structural
        // proof leaves the checker free to inspect the live variant instead.
        let proven = |marker| marker_property(defs, types, ty, marker).filter(|v| *v);
        result.send = result.send.or_else(|| proven(Marker::Send));
        result.sync = result.sync.or_else(|| proven(Marker::Sync));
        result
    }

    /// Retained handles expose their payload only through an exclusive claim.
    pub(super) fn shared_payload(can_send: bool) -> Self {
        Self {
            send: Some(can_send),
            sync: Some(can_send),
            handoff: true,
            ..Self::default()
        }
    }

    pub(super) fn replace_restrictions(self, slot: SlotId, may: &mut BTreeSet<MayFact>) {
        clear_restrictions(slot, may);
        self.introduce(slot, may);
    }

    fn has_restriction(self) -> bool {
        self.send == Some(false) || self.sync == Some(false)
    }

    pub(super) fn introduce(self, slot: SlotId, may: &mut BTreeSet<MayFact>) {
        for access in [Marker::Send, Marker::Sync] {
            if self.get(access) == Some(false) {
                may.insert(dependency(slot, access));
            }
        }
    }
}

pub(super) fn clear_restrictions(slot: SlotId, may: &mut BTreeSet<MayFact>) {
    for marker in [Marker::Send, Marker::Sync] {
        may.remove(&dependency(slot, marker));
    }
}

/// A private field's restriction need not cross an erased value boundary
/// when the complete enclosing value already guarantees that access.
pub(super) fn covered_restriction(
    shape: &ContextShape,
    mut slot: SlotId,
    root: SlotId,
    restriction: DependencyTarget,
) -> bool {
    let access = match restriction {
        DependencyTarget::CurrentThread => Marker::Send,
        DependencyTarget::ThreadLocalSharing => Marker::Sync,
        _ => return false,
    };
    while slot != root {
        let Some(parent) = shape.member_parent(slot) else {
            return false;
        };
        if shape.thread_contract(parent).get(access) == Some(true) {
            return true;
        }
        slot = parent;
    }
    false
}

pub(super) fn prepare(
    shape: &mut ContextShape,
    locals: impl Iterator<Item = (SlotId, TypeId)>,
    defs: &Definitions,
    types: &TypeInterner,
) {
    let mut cache = BTreeMap::new();
    let mut contract_of = |ty| {
        *cache
            .entry(ty)
            .or_insert_with(|| Contract::of(defs, types, ty))
    };
    shape.thread_slots = locals
        .chain(shape.field_value_types().iter().map(|(&s, &t)| (s, t)))
        .filter_map(|(slot, ty)| {
            let contract = contract_of(ty);
            (contract != Contract::default()).then_some((slot, contract))
        })
        .collect();
    shape.thread_places = shape
        .place_value_types()
        .iter()
        .filter_map(|(&place, &ty)| {
            let contract = contract_of(ty);
            contract.has_restriction().then_some((place, contract))
        })
        .collect();
}

/// Summarize only the public guarantees on the path from the moved value to
/// the holder. An exposed reference continues to consult its live referent.
pub(super) fn retained_shared_loan(
    shape: &ContextShape,
    value: SlotId,
    holder: SlotId,
    destination: SlotId,
    previous: Option<SharedLoanSummary>,
) -> Option<SharedLoanSummary> {
    let container = shape.thread_contract(destination).container?;
    let previous =
        previous.filter(|p| Some(p.container) == shape.thread_contract(holder).container);
    let mut send = previous.is_some_and(|p| p.send);
    let mut sync = previous.is_some_and(|p| p.sync);
    let mut slot = holder;
    loop {
        let contract = shape.thread_contract(slot);
        send |= contract.send == Some(true);
        sync = if contract.handoff {
            send
        } else {
            sync || contract.sync == Some(true)
        };
        if slot == value {
            break;
        }
        // Detached frame and capture slots have no structural path to this
        // value. Keep checking their referents directly.
        slot = shape.member_parent(slot)?;
    }
    (send || sync).then_some(SharedLoanSummary {
        container,
        send,
        sync,
    })
}

fn children(shape: &ContextShape, slot: SlotId) -> impl Iterator<Item = SlotId> + '_ {
    shape
        .field_children(slot)
        .iter()
        .chain(shape.env_field_slots(slot))
        .chain(shape.frame_child_slots(slot))
        .copied()
}

fn referents<'a>(
    shape: &'a ContextShape,
    may: &'a BTreeSet<MayFact>,
    must: &'a BTreeSet<MustFact>,
    slot: SlotId,
) -> impl Iterator<Item = (RefMode, SlotId, Option<SharedLoanSummary>)> + 'a {
    may.iter()
        .filter_map(move |fact| match *fact {
            MayFact::HeldBy(loan, holder, covered) if holder == slot => Some((loan, covered)),
            _ => None,
        })
        .flat_map(move |(loan, covered)| {
            let mode = super::transfer::loan_access_mode(shape, may, must, slot, loan);
            super::transfer::loan_targets(may, &[loan])
                .into_iter()
                .map(move |target| (mode, target, covered))
        })
}

/// Follow only edges through which the receiver exposes its value. Incoming
/// loans and sibling holders remain in the borrow checker, but cannot give
/// this worker additional access to the lender or its other clients.
fn blocked(
    shape: &ContextShape,
    may: &BTreeSet<MayFact>,
    must: &BTreeSet<MustFact>,
    root: SlotId,
    access: Marker,
) -> bool {
    let mut work = vec![(root, access)];
    let mut seen = BTreeSet::new();
    while let Some((slot, access)) = work.pop() {
        if !seen.insert((slot, access)) {
            continue;
        }
        let contract = shape.thread_contract(slot);
        let access = if contract.handoff {
            Marker::Send
        } else {
            access
        };
        if contract.get(access) == Some(true) {
            continue;
        }
        if may.contains(&dependency(slot, access))
            || contract.get(access) == Some(false)
                && (must.contains(&MustFact::full(slot))
                    || must.contains(&MustFact::field_full(slot)))
        {
            return true;
        }
        work.extend(children(shape, slot).map(|child| (child, access)));
        for (mode, target, covered) in referents(shape, may, must, slot) {
            if mode != RefMode::Shared || !covered.is_some_and(|s| s.covers(contract, access)) {
                work.push((target, access.through_reference(mode)));
            }
        }
    }
    false
}

/// Reduce a value to its public thread restrictions when a destination
/// erases the field types. Borrow and lifetime facts stay on the carrier.
pub(super) fn summary(
    shape: &ContextShape,
    may: &BTreeSet<MayFact>,
    must: &BTreeSet<MustFact>,
    slot: SlotId,
) -> Contract {
    Contract {
        send: Some(!blocked(shape, may, must, slot, Marker::Send)),
        sync: Some(!blocked(shape, may, must, slot, Marker::Sync)),
        ..Contract::default()
    }
}

pub(super) fn can_send(
    shape: &ContextShape,
    may: &BTreeSet<MayFact>,
    must: &BTreeSet<MustFact>,
    slot: SlotId,
) -> bool {
    !blocked(shape, may, must, slot, Marker::Send)
}

pub(super) fn blocks_send(
    shape: &ContextShape,
    state: &AbstractState,
    roots: &BTreeSet<SlotId>,
) -> bool {
    state.iter().any(|(_, base)| {
        let Some((may, must)) = base.may().zip(base.must()) else {
            return false;
        };
        roots
            .iter()
            .any(|slot| blocked(shape, may, must, *slot, Marker::Send))
    })
}

/// An exclusive borrow captured by a worker hands its contents back to the
/// parent at join, even if the worker consumes the reference itself.
pub(super) fn returned_slots(
    shape: &ContextShape,
    entry: &AbstractState,
    result: SlotId,
) -> BTreeSet<SlotId> {
    let mut slots = BTreeSet::from([result]);
    let Some(environment) = shape.env_parameter() else {
        return slots;
    };
    for (_, base) in entry.iter() {
        let Some((may, must)) = base.may().zip(base.must()) else {
            continue;
        };
        let mut work = vec![environment];
        let mut seen = BTreeSet::new();
        while let Some(slot) = work.pop() {
            if !seen.insert(slot) {
                continue;
            }
            work.extend(children(shape, slot));
            // Only an exclusive path gives the worker a caller cell to refill.
            for (mode, target, _) in referents(shape, may, must, slot) {
                if mode == RefMode::Exclusive {
                    slots.insert(target);
                    work.push(target);
                }
            }
        }
    }
    slots
}
