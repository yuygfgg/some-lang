//! Structural rules for explicit cleanup sets.
//!
//! A [`CleanupSet`] names roots, surviving result carriers, represented scope
//! boundaries, and an optional frame-state dispatch. This module validates that
//! structure and derives a deterministic dependency-valid root order. The
//! transfer layer performs the actual checked region update; the runtime uses
//! the same root list with its explicit task stack.
//!
//! Independent roots use reverse declaration order as the deterministic tie
//! breaker. A root that holds a loan targeting another root is destroyed first.
//! A contained root is destroyed before its containing root. Cycles are
//! rejected rather than erased: a valid concrete destruction order must exist.

use std::collections::{BTreeMap, BTreeSet};

use crate::analysis::facts::MayFact;
use crate::analysis::shape::ContextShape;
use crate::ids::{BodyId, CleanupSetId, PlaceId, SlotId};
use crate::mir::{CleanupSet, TypedBody};

/// A structural cleanup-set failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CleanupSetError {
    /// The context shape has no prepared set with this identity.
    UnknownSet(CleanupSetId),
    /// The set belongs to a different body.
    WrongBody {
        /// Set identity.
        set: CleanupSetId,
        /// Expected body.
        expected: BodyId,
        /// Recorded body.
        found: BodyId,
    },
    /// A root or survivor place is not prepared for this context.
    UnknownPlace {
        /// Set identity.
        set: CleanupSetId,
        /// Missing place.
        place: PlaceId,
    },
    /// The same root is listed more than once.
    DuplicateRoot {
        /// Set identity.
        set: CleanupSetId,
        /// Repeated root.
        place: PlaceId,
    },
    /// A root is also a declared survivor.
    SurvivorRoot {
        /// Set identity.
        set: CleanupSetId,
        /// Conflicting place.
        place: PlaceId,
    },
    /// A declared survivor is contained in a destroyed root region.
    SurvivorInsideRoot {
        /// Set identity.
        set: CleanupSetId,
        /// Surviving place.
        survivor: PlaceId,
        /// Containing root.
        root: PlaceId,
    },
    /// No dependency-valid root order exists.
    UnsupportedCycle {
        /// Set identity.
        set: CleanupSetId,
    },
}

impl std::fmt::Display for CleanupSetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CleanupSetError::UnknownSet(set) => write!(f, "cleanup set {set} is not prepared"),
            CleanupSetError::WrongBody {
                set,
                expected,
                found,
            } => write!(
                f,
                "cleanup set {set} belongs to body {found}, not {expected}"
            ),
            CleanupSetError::UnknownPlace { set, place } => {
                write!(f, "cleanup set {set} names unprepared place {place}")
            }
            CleanupSetError::DuplicateRoot { set, place } => {
                write!(f, "cleanup set {set} repeats root {place}")
            }
            CleanupSetError::SurvivorRoot { set, place } => {
                write!(f, "cleanup set {set} destroys surviving carrier {place}")
            }
            CleanupSetError::SurvivorInsideRoot {
                set,
                survivor,
                root,
            } => write!(
                f,
                "cleanup set {set} root {root} contains surviving carrier {survivor}"
            ),
            CleanupSetError::UnsupportedCycle { set } => {
                write!(
                    f,
                    "cleanup set {set} has no verified dependency-valid order"
                )
            }
        }
    }
}

impl std::error::Error for CleanupSetError {}

/// Validate one explicit cleanup set against a prepared context shape.
pub fn validate_cleanup_set<'a>(
    shape: &'a ContextShape,
    body: &TypedBody,
    set: CleanupSetId,
) -> Result<&'a CleanupSet, CleanupSetError> {
    let data = shape
        .cleanup_set(set)
        .ok_or(CleanupSetError::UnknownSet(set))?;
    if data.body != body.id {
        return Err(CleanupSetError::WrongBody {
            set,
            expected: body.id,
            found: data.body,
        });
    }

    let mut seen = BTreeSet::new();
    for root in &data.roots {
        let Some(root_slot) = shape.place_slot(*root) else {
            return Err(CleanupSetError::UnknownPlace { set, place: *root });
        };
        if !seen.insert(*root) {
            return Err(CleanupSetError::DuplicateRoot { set, place: *root });
        }
        if data.is_survivor(*root) {
            return Err(CleanupSetError::SurvivorRoot { set, place: *root });
        }
        let region = root_region(shape, root_slot);
        for survivor in &data.survivors {
            let Some(survivor_slot) = shape.place_slot(*survivor) else {
                return Err(CleanupSetError::UnknownPlace {
                    set,
                    place: *survivor,
                });
            };
            if region.contains(&survivor_slot) {
                return Err(CleanupSetError::SurvivorInsideRoot {
                    set,
                    survivor: *survivor,
                    root: *root,
                });
            }
        }
    }
    for survivor in &data.survivors {
        if shape.place_slot(*survivor).is_none() {
            return Err(CleanupSetError::UnknownPlace {
                set,
                place: *survivor,
            });
        }
    }
    Ok(data)
}

/// The prepared slot region destroyed by one root.
///
/// This is the full value subtree, not only structural field descendants:
/// closure environment fields, constant-index element children, and generator
/// frame children are destroyed with their owner too. Survivor validation and
/// root ordering must see the same region the transfer layer will consume.
pub fn root_region(shape: &ContextShape, root: SlotId) -> BTreeSet<SlotId> {
    let mut region = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(slot) = stack.pop() {
        if !region.insert(slot) {
            continue;
        }
        stack.extend(shape.field_children(slot).iter().copied());
        stack.extend(shape.env_field_slots(slot).iter().copied());
        stack.extend(shape.frame_child_slots(slot).iter().copied());
        // Constant-index element children have their own prepared slot table.
        // Preparation normally also records them as structural children, but
        // an explicit table walk keeps whole-region cleanup complete even for
        // a shape that only installed the element relation.
        stack.extend(
            shape
                .element_slots()
                .iter()
                .filter_map(|((base, _), child)| (*base == slot).then_some(*child)),
        );
        // A frame value may be attached to the slot that owns the inline body
        // storage. Nested frame children are ordinary slots, so their own
        // field/environment/element and nested-frame children are visited by
        // the same loop.
        if let Some(schema) = shape.frame_value(slot) {
            stack.extend(schema.child_slots.iter().copied());
        }
    }
    region
}

/// Derive the dependency-valid root execution order.
///
/// The input root order is declaration order. Independent roots run in reverse
/// declaration order. A holder root runs before a root it borrows, and a
/// contained root runs before its container. A cycle is rejected.
pub fn ordered_cleanup_roots<'a>(
    shape: &ContextShape,
    set: &CleanupSet,
    may: impl IntoIterator<Item = &'a MayFact> + Copy,
) -> Result<Vec<PlaceId>, CleanupSetError> {
    let mut slots = Vec::with_capacity(set.roots.len());
    let mut regions = Vec::with_capacity(set.roots.len());
    for root in &set.roots {
        let slot = shape
            .place_slot(*root)
            .ok_or(CleanupSetError::UnknownPlace {
                set: set.id,
                place: *root,
            })?;
        slots.push((*root, slot));
        regions.push(root_region(shape, slot));
    }

    let mut edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for index in 0..set.roots.len() {
        edges.entry(index).or_default();
    }

    // Contained roots are destroyed before their containing root.
    for (child, child_region) in regions.iter().enumerate() {
        for (parent, parent_region) in regions.iter().enumerate() {
            if child == parent {
                continue;
            }
            if parent_region.contains(&slots[child].1) && !child_region.contains(&slots[parent].1) {
                edges.entry(child).or_default().insert(parent);
            }
        }
    }

    // A root holding a loan that targets another root is destroyed first.
    for fact in may {
        if let MayFact::HeldBy(loan, holder, _) = fact {
            let Some(holder_root) = root_for_slot(&regions, *holder) else {
                continue;
            };
            for target_fact in may {
                if let MayFact::Targets(candidate, target) = target_fact {
                    if candidate != loan {
                        continue;
                    }
                    let Some(target_root) = root_for_slot(&regions, *target) else {
                        continue;
                    };
                    if holder_root != target_root {
                        edges.entry(holder_root).or_default().insert(target_root);
                    }
                }
            }
        }
    }

    let mut indegree = vec![0_usize; set.roots.len()];
    for targets in edges.values() {
        for target in targets {
            indegree[*target] = indegree[*target].saturating_add(1);
        }
    }
    let mut ready: BTreeSet<usize> = indegree
        .iter()
        .enumerate()
        .filter_map(|(index, degree)| (*degree == 0).then_some(index))
        .collect();
    let mut order = Vec::with_capacity(set.roots.len());
    while let Some(index) = ready.iter().next_back().copied() {
        ready.remove(&index);
        order.push((index, set.roots[index]));
        if let Some(targets) = edges.get(&index) {
            for target in targets {
                indegree[*target] = indegree[*target].saturating_sub(1);
                if indegree[*target] == 0 {
                    ready.insert(*target);
                }
            }
        }
    }
    if order.len() != set.roots.len() {
        return Err(CleanupSetError::UnsupportedCycle { set: set.id });
    }
    Ok(order.into_iter().map(|(_, place)| place).collect())
}

fn root_for_slot(regions: &[BTreeSet<SlotId>], slot: SlotId) -> Option<usize> {
    regions.iter().position(|region| region.contains(&slot))
}
