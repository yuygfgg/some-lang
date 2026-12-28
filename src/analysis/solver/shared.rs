//! Model the resources that can reach a claim, including publications
//! through other handles. An allocation site can run more than once.
//! Distinguish the initial payloads of a generic factory without allocating
//! a fresh analysis identity on every iteration.
use super::*;
use crate::analysis::facts::CompletionObligation;
use crate::analysis::prepare::env_bearing_value_type;
use crate::analysis::shape::{FieldStep, MemberStep, OwnershipConvention};
use crate::analysis::transfer::{self, CheckedEdges};
use crate::ids::{GroupOriginId, IdOverflow, PlaceId, TypeId};
use crate::mir::CallArgument;

type Site = (ContextId, ProgramPoint);
type Targets = BTreeSet<(CallbackPath, ImplementationId)>;

/// A callback can itself capture a callback. Environment slots follow
/// capture order, independently of the containing record or array.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct CallbackPath {
    member: Vec<MemberStep>,
    captures: Vec<usize>,
}

impl CallbackPath {
    fn visit(&self, shape: &ContextShape, root: SlotId, mut visit: impl FnMut(SlotId)) {
        shape.visit_member_sources(root, &self.member, &mut |mut slot| {
            for &index in &self.captures {
                let Some(&child) = shape.env_field_slots(slot).get(index) else {
                    return;
                };
                slot = child;
            }
            visit(slot);
        });
    }
}

#[derive(Default)]
pub(super) struct SharedCalls {
    origins: BTreeMap<(SlotId, TypeId, Published), GroupOriginId>,
    payloads: BTreeMap<TypeId, Protocol>,
    next: IdCounter<GroupOriginId>,
}

impl SharedCalls {
    fn origin(
        &mut self,
        slot: SlotId,
        ty: TypeId,
        value: &Published,
    ) -> Result<GroupOriginId, IdOverflow> {
        use std::collections::btree_map::Entry;
        let key = (slot, ty, value.clone());
        match self.origins.entry(key) {
            Entry::Occupied(e) => Ok(*e.get()),
            Entry::Vacant(e) => Ok(*e.insert(self.next.alloc()?)),
        }
    }
}

#[derive(Default)]
struct Protocol {
    // None covers every group of this payload type. The origin is
    // unknown after a join of different handles or an erased index.
    writes: BTreeMap<Option<GroupOriginId>, Published>,
    readers: BTreeSet<Site>,
}

impl Protocol {
    fn acquire(&self, origin: Option<GroupOriginId>) -> Published {
        let mut value = Published::default();
        for (writer, published) in &self.writes {
            if writer.is_none() || origin.is_none() || origin == *writer {
                value.join(published);
            }
        }
        value
    }
}

/// Paths are relative to the payload. Slots in a constructor, a guard
/// destructor and a new claim typically belong to different bodies.
#[derive(Clone, Default, Eq, PartialEq, Ord, PartialOrd)]
struct Published {
    targets: Targets,
    captures: BTreeMap<(CallbackPath, usize), Capture>,
    references: BTreeSet<Vec<MemberStep>>,
    // None means no publication has been observed. An empty set means
    // that no exclusion holds for every observed publication.
    excluded: Option<BTreeSet<(Vec<MemberStep>, Exclusion)>>,
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Exclusion {
    EmptyArray,
    InactivePayload,
}

/// Every implementation that uses this field must initialize it.
/// A reference in any implementation keeps the lender borrowed.
#[derive(Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
struct Capture {
    full: bool,
    borrowed: bool,
}

impl Published {
    fn record_capture(&mut self, key: (CallbackPath, usize), value: Capture) -> bool {
        use std::collections::btree_map::Entry;
        match self.captures.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(value);
                true
            }
            Entry::Occupied(mut slot) => {
                let current = slot.get_mut();
                let old = *current;
                current.full &= value.full;
                current.borrowed |= value.borrowed;
                old != *current
            }
        }
    }

    fn join(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        for target in &incoming.targets {
            changed |= self.targets.insert(target.clone());
        }
        for (key, &value) in &incoming.captures {
            changed |= self.record_capture(key.clone(), value);
        }
        for path in &incoming.references {
            changed |= self.references.insert(path.clone());
        }
        if let Some(incoming) = &incoming.excluded {
            if let Some(known) = &mut self.excluded {
                let before = known.len();
                known.retain(|fact| incoming.contains(fact));
                changed |= known.len() != before;
            } else {
                self.excluded = Some(incoming.clone());
                changed = true;
            }
        }
        changed
    }

    fn install(&self, shape: &ContextShape, claim: SlotId, payload: SlotId, base: &mut BaseState) {
        let BaseState::Reachable { may, must } = base else {
            return;
        };
        // Only a known group supplies guarantees. An untracked input
        // can still contain a value supplied outside this program.
        if transfer::shared_origin(must, claim).is_some() {
            for (path, exclusion) in self.excluded.iter().flatten() {
                shape.visit_member_sources(payload, path, &mut |slot| match exclusion {
                    Exclusion::EmptyArray => {
                        must.insert(MustFact::EmptyArray(slot));
                        transfer::empty_summary(shape, must, slot);
                    }
                    Exclusion::InactivePayload => {
                        must.insert(MustFact::InactivePayload(slot));
                    }
                });
            }
        }
        // Paths can cross bodies. Loan roles belong to the current
        // handle and must never come from another constructor or claim.
        if !self.references.is_empty() {
            let grants = transfer::loans_held_by(may, claim);
            for path in &self.references {
                shape.visit_member_sources(payload, path, &mut |slot| {
                    may.extend(grants.iter().map(|&loan| MayFact::held_by(loan, slot)));
                });
            }
        }
        for (path, id) in &self.targets {
            path.visit(shape, payload, |slot| {
                may.insert(MayFact::implementation(slot, *id));
                // A callback without this field contributes no vacancy.
                // A later publication can introduce another implementation
                // whose environment has additional fields.
                for &field in shape.env_field_slots(slot) {
                    must.insert(MustFact::CaptureReady(field));
                }
            });
        }
        for ((path, index), capture) in &self.captures {
            path.visit(shape, payload, |slot| {
                let Some(&field) = shape.env_field_slots(slot).get(*index) else {
                    return;
                };
                if capture.full {
                    transfer::install_claimed_capture(shape, must, field);
                } else {
                    must.remove(&MustFact::CaptureReady(field));
                }
                if capture.borrowed {
                    // External lenders belong to this particular handle.
                    // No loan identity is copied between caller contexts.
                    for loan in transfer::loans_held_by(may, claim) {
                        may.insert(MayFact::held_by(loan, field));
                    }
                }
            });
        }
    }
}

impl ProgramSolver<'_> {
    // A cloned handle can cross a closure boundary with the payload
    // erased to its function signature. Both views share publications.
    fn protocol_type(&mut self, ty: TypeId) -> TypeId {
        let Some(TypeKind::Closure {
            body, arguments, ..
        }) = self.types.get(ty)
        else {
            return ty;
        };
        let Some(signature) = self.definitions.closure_signature(*body) else {
            return ty;
        };
        let bindings = crate::types::TypeSubstitution::from_pairs(
            signature
                .generics
                .iter()
                .copied()
                .zip(arguments.iter().copied()),
        );
        let function = self
            .types
            .intern_function_shape(signature.parameters.clone(), signature.result);
        self.types.substitute(function, &bindings)
    }

    /// A constructor can know the indices of an array that has no fixed
    /// length at a later claim. Use the same paths as array member transfers.
    fn member_path(shape: &ContextShape, root: SlotId, slot: SlotId) -> Option<Vec<MemberStep>> {
        let owner = shape.summary_owner(slot).unwrap_or(slot);
        let mut source = owner;
        let mut path = Vec::new();
        while source != root {
            let step = *shape.field_path(source)?.steps.last()?;
            source = shape.field_parent(source)?;
            path.push(match step {
                FieldStep::Element(_) if shape.is_owned_array_slot(source) => MemberStep::Each,
                step => MemberStep::Field(step),
            });
        }
        path.reverse();
        if owner != slot {
            let (suffix, _) = shape
                .element_summaries(owner)?
                .iter()
                .find(|(_, field)| **field == slot)?;
            path.push(MemberStep::Each);
            path.extend(suffix);
        }
        Some(path)
    }

    fn callback_path(
        &self,
        shape: &ContextShape,
        root: SlotId,
        ty: TypeId,
        slot: SlotId,
    ) -> Option<CallbackPath> {
        let field_ty = if slot == root {
            ty
        } else {
            shape.field_value_type(slot)?
        };
        if !env_bearing_value_type(self.types, self.definitions, field_ty) {
            return None;
        }
        let mut path = Self::member_path(shape, root, slot)?;
        if shape.summary_owner(slot).is_none() && shape.is_owned_array_slot(slot) {
            path.push(MemberStep::Each);
        }
        Some(CallbackPath {
            member: path,
            captures: Vec::new(),
        })
    }

    fn published_value(
        &self,
        shape: &ContextShape,
        root: SlotId,
        ty: TypeId,
        base: &BaseState,
    ) -> Published {
        let mut value = Published::default();
        let BaseState::Reachable { may, must } = base else {
            return value;
        };
        let mut excluded = BTreeSet::new();
        for slot in shape.value_slots(root) {
            // Only empty resource families need a proof at the claim.
            // Tracking the lengths of unrelated data buffers would split
            // contexts whenever a worker fills or drains such a buffer.
            let fact = if must.contains(&MustFact::EmptyArray(slot))
                && (!shape.reference_paths(slot).is_empty()
                    || !shape.callback_paths(slot).is_empty())
            {
                Exclusion::EmptyArray
            } else if must.contains(&MustFact::InactivePayload(slot)) {
                Exclusion::InactivePayload
            } else {
                continue;
            };
            // A fact about one concrete index cannot describe every
            // element. This also applies to summaries below that index.
            if shape.in_owned_array_payload(shape.summary_owner(slot).unwrap_or(slot)) {
                continue;
            }
            if let Some(path) = Self::member_path(shape, root, slot) {
                excluded.insert((path, fact));
            }
        }
        value.excluded = Some(excluded);
        // A set of possible implementations shares one environment layout.
        // Visit each capture once, including in nested erased callbacks.
        let mut callbacks = BTreeMap::<SlotId, Vec<ImplementationId>>::new();
        for &fact in may {
            if let MayFact::HeldBy(_, slot, _) = fact {
                if shape.slot_convention(slot) == Some(OwnershipConvention::Reference) {
                    if let Some(path) = Self::member_path(shape, root, slot) {
                        value.references.insert(path);
                    }
                }
            }
            if let MayFact::Implementation(slot, id) = fact {
                callbacks.entry(slot).or_default().push(id);
            }
        }
        let mut pending: Vec<_> = callbacks
            .keys()
            .filter_map(|&slot| {
                self.callback_path(shape, root, ty, slot)
                    .map(|path| (slot, path))
            })
            .collect();
        while let Some((slot, path)) = pending.pop() {
            let Some(ids) = callbacks.remove(&slot) else {
                continue;
            };
            let mut count = 0;
            for id in ids {
                if let Some((body, _)) = self.implementations.get(&id) {
                    count = count.max(self.definitions.closure_capture_count(*body).unwrap_or(0));
                }
                value.targets.insert((path.clone(), id));
            }
            let fields = shape.env_field_slots(slot);
            for i in 0..count {
                let mut capture = Capture::default();
                if let Some(&field) = fields.get(i) {
                    capture.full = transfer::capture_ready(may, must, field);
                    capture.borrowed = !transfer::loans_held_by(may, field).is_empty();
                    if callbacks.contains_key(&field) {
                        let mut nested = path.clone();
                        nested.captures.push(i);
                        pending.push((field, nested));
                    }
                }
                value.record_capture((path.clone(), i), capture);
            }
        }
        value
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn shared_handoff(
        &mut self,
        context: ContextId,
        point: ProgramPoint,
        ty: TypeId,
        call: IntrinsicCall,
        input: &AbstractState,
        arguments: &[CallArgument],
        destination: PlaceId,
        edges: &mut CheckedEdges,
    ) -> Result<(), AnalysisFailure> {
        if !matches!(
            call,
            IntrinsicCall::SharedNew | IntrinsicCall::SharedTryClaim | IntrinsicCall::SharedPublish
        ) {
            return Ok(());
        }
        let ty = self.protocol_type(ty);
        let shape = &self.context_shapes[&context];
        let argument = || {
            arguments
                .first()
                .and_then(|a| a.operand.as_local())
                .and_then(|l| shape.direct_local_slot(l))
        };
        let mut changed = false;
        match call {
            IntrinsicCall::SharedNew => {
                let (Some(source), Some(result)) = (argument(), shape.place_slot(destination))
                else {
                    return Ok(());
                };
                let mut initial = Published::default();
                for (_, base) in input.iter() {
                    initial.join(&self.published_value(shape, source, ty, base));
                }
                // A later publication from an untracked constructor is
                // visible through every handle with this payload type.
                if initial.targets.is_empty()
                    && initial.references.is_empty()
                    && initial.excluded.as_ref().is_none_or(BTreeSet::is_empty)
                {
                    return Ok(());
                }
                let id = self
                    .shared_calls
                    .origin(result, ty, &initial)
                    .map_err(|e| {
                        self.internal(e.to_string(), self.body_of(context), Some(point))
                    })?;
                for (_, output) in &mut edges.edges {
                    for base in output.values_mut() {
                        base.insert_must(MustFact::SharedOrigin(result, id));
                    }
                }
                let protocol = self.shared_calls.payloads.entry(ty).or_default();
                changed = protocol.writes.entry(Some(id)).or_default().join(&initial);
            }
            IntrinsicCall::SharedPublish => {
                let Some(claim) = argument() else {
                    return Ok(());
                };
                let [payload] = shape.field_children(claim) else {
                    return Ok(());
                };
                for (_, base) in input.iter() {
                    let Some(must) = base.must() else { continue };
                    let origin = transfer::shared_origin(must, claim);
                    let value = self.published_value(shape, *payload, ty, base);
                    let protocol = self.shared_calls.payloads.entry(ty).or_default();
                    changed |= protocol.writes.entry(origin).or_default().join(&value);
                }
            }
            IntrinsicCall::SharedTryClaim => {
                let Some(result) = shape.place_slot(destination) else {
                    return Ok(());
                };
                let [claim] = shape.field_children(result) else {
                    return Ok(());
                };
                let [payload] = shape.field_children(*claim) else {
                    return Ok(());
                };
                let protocol = self.shared_calls.payloads.entry(ty).or_default();
                protocol.readers.insert((context, point));
                for (_, output) in &mut edges.edges {
                    for base in output.values_mut() {
                        let BaseState::Reachable { may, must } = base else {
                            continue;
                        };
                        if !may
                            .contains(&MayFact::Outstanding(*claim, CompletionObligation::Publish))
                        {
                            continue;
                        }
                        let origin = transfer::shared_origin(must, *claim);
                        protocol
                            .acquire(origin)
                            .install(shape, *claim, *payload, base);
                    }
                }
            }
            _ => return Ok(()),
        }
        // A writer can run in a different task or be discovered after
        // the reader. Grow summaries monotonically on the normal worklist.
        if changed {
            for (context, point) in self.shared_calls.payloads[&ty].readers.clone() {
                self.enqueue(WorkItem::Visit { context, point });
            }
        }
        Ok(())
    }
}
