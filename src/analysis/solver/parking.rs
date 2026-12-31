//! Place a call on the worker stack only if every execution of the shared
//! call instruction has a NoPark target. Different entries to one callee can
//! have different effects, including entries bound to different callbacks.
use super::*;
use crate::analysis::prepare::projected_value_type;
use crate::analysis::shape::FieldStep;
use crate::ids::{CallSiteId, TypeId};
use crate::types::{BuiltinType, InternalType, TypeDefKind, TypeKind};

impl ProgramAnalysis {
    /// Calls whose targets can use a worker stack in every caller context.
    /// For spawn sites the proof covers the child and its final cleanup.
    pub fn no_park_calls(&self) -> BTreeMap<BodyId, BTreeSet<CallSiteId>> {
        let mut result = BTreeMap::<BodyId, BTreeSet<CallSiteId>>::new();
        for (_, context) in self.contexts.iter() {
            result
                .entry(context.key().body)
                .and_modify(|sites| sites.retain(|site| context.no_park_calls.contains(site)))
                .or_insert_with(|| context.no_park_calls.clone());
        }
        result
    }
}

impl ProgramSolver<'_> {
    pub(super) fn summarize_parking(&mut self) {
        let mut targets = BTreeMap::<(ContextId, CallSiteId), BTreeSet<ContextId>>::new();
        for (caller, site, callee) in self.waiters.calls() {
            targets.entry((caller, site)).or_default().insert(callee);
        }

        let mut callers = BTreeMap::<ContextId, BTreeSet<ContextId>>::new();
        for (&callee, sites) in &self.destructor_sites {
            callers
                .entry(callee)
                .or_default()
                .extend(sites.iter().map(|&(caller, _)| caller));
        }
        let HookEffects {
            opaque_callers,
            parking_hooks,
            unverified_callbacks,
        } = self.hook_effects();
        let mut parking = BTreeSet::new();
        for (context, data) in self.contexts.iter() {
            let body = &self.bodies[&data.key().body];
            let shape = &self.context_shapes[&context];
            // Native replacement and final cleanup can call a user hook
            // even where MIR has no explicit Drop.
            if data.bad
                || unverified_callbacks.contains(&body.id)
                || (!parking_hooks.is_empty()
                    && self
                        .cleanup_hooks(body, shape, Some(&data.nodes), data.key().owns_environment)
                        .is_none_or(|hooks| !hooks.is_disjoint(&parking_hooks)))
            {
                parking.insert(context);
            }
            for (id, block) in body.iter_blocks() {
                let TerminatorKind::Call { target, site, .. } = &block.terminator.kind else {
                    continue;
                };
                let point = ProgramPoint::terminator(id, block.operations.len() as u32);
                if !data.nodes.contains_key(&point) {
                    continue;
                }
                match target {
                    CallTarget::Direct(_) | CallTarget::Callable(_) => {
                        if let Some(callees) = targets.get(&(context, *site)) {
                            for &callee in callees {
                                callers.entry(callee).or_default().insert(context);
                            }
                        } else {
                            // No complete candidate set for this instruction.
                            parking.insert(context);
                        }
                    }
                    _ if self.call_parks_current_task(target) => {
                        parking.insert(context);
                    }
                    _ => {}
                }
            }
        }
        // A C frame and the language work described by its model have
        // distinct effects. Both propagate to callers. Only the latter
        // determines whether synchronous language callbacks can return to C.
        let mut body_parking = parking.clone();
        for (id, data) in self.contexts.iter() {
            if self.prepared.opaque_may_park.contains(&data.key().body) {
                parking.insert(id);
            }
        }
        let mut pending: Vec<_> = parking.iter().copied().collect();
        while let Some(callee) = pending.pop() {
            for caller in callers.remove(&callee).into_iter().flatten() {
                body_parking.insert(caller);
                if parking.insert(caller) {
                    pending.push(caller);
                }
            }
        }

        // Opaque container cleanup can invoke a hook with captures changed
        // since construction. Its internal call sites can execute outside the
        // tabulated entries for that body, including its transitive callees.
        let ids: Vec<_> = self.contexts.iter().map(|(id, _)| id).collect();
        for id in ids {
            let data = self.contexts.get_mut(id).unwrap();
            data.may_park = parking.contains(&id);
            data.body_may_park = body_parking.contains(&id);
            data.has_opaque_entry = opaque_callers.contains(&data.key().body);
            if data.has_opaque_entry {
                continue;
            }
            for (block_id, block) in self.bodies[&data.key().body].iter_blocks() {
                let TerminatorKind::Call { target, site, .. } = &block.terminator.kind else {
                    continue;
                };
                if !matches!(
                    target,
                    CallTarget::Direct(_)
                        | CallTarget::Callable(_)
                        | CallTarget::Spawn
                        | CallTarget::SpawnIn
                ) {
                    continue;
                }
                let point = ProgramPoint::terminator(block_id, block.operations.len() as u32);
                if !data.nodes.contains_key(&point)
                    || targets
                        .get(&(id, *site))
                        .is_some_and(|callees| callees.is_disjoint(&parking))
                {
                    data.no_park_calls.insert(*site);
                }
            }
        }
    }

    /// Hooks that a native value can run, including on replacement through a
    /// reference or cleanup of a container. An erased payload with
    /// no implementation facts can execute any hook.
    fn cleanup_hooks(
        &self,
        body: &TypedBody,
        shape: &ContextShape,
        states: Option<&PointStates>,
        owns_environment: bool,
    ) -> Option<BTreeSet<BodyId>> {
        let candidates = std::cell::OnceCell::new();
        // Direct places carry the instantiated type. Check the declaration
        // only for locals without a direct place, where it can still be generic.
        let mut direct = BTreeMap::new();
        let mut pending = Vec::new();
        for (&id, &ty) in shape.place_value_types() {
            let place = body.place(id)?;
            if place.is_direct() {
                direct.insert(place.base, ty);
            } else {
                pending.push((ty, shape.slot_for_place(id, place)));
            }
        }
        for (id, local) in body.iter_locals() {
            let ty = direct.get(&id).copied().unwrap_or(local.ty);
            pending.push((ty, shape.direct_local_slot(id)));
        }
        // A child destroys the captures that its body never accessed. A
        // borrowed call leaves the same environment with its caller.
        if owns_environment && self.definitions.closure_capture_count(body.id).is_some() {
            self.capture_types(body.id, shape, shape.env_parameter(), &mut pending)?;
        }
        let mut seen = BTreeSet::new();
        let mut hooks = BTreeSet::new();
        while let Some((ty, slot)) = pending.pop() {
            if !seen.insert((ty, slot)) {
                continue;
            }
            let field = |step| slot.and_then(|s| shape.field_slot_relative(s, &[step]));
            match self.types.get(ty)? {
                TypeKind::Nominal {
                    definition,
                    arguments,
                } => {
                    let def = self.definitions.type_def(*definition)?;
                    if let Some(&(hook, _)) = self.prepared.destructors.get(definition) {
                        hooks.insert(hook);
                    }
                    match &def.kind {
                        TypeDefKind::Struct { fields } => {
                            for f in fields {
                                let projection = crate::mir::Projection::Field(f.id);
                                let ty = projected_value_type(
                                    self.types,
                                    self.definitions,
                                    ty,
                                    &projection,
                                )?;
                                pending.push((ty, field(FieldStep::Field(f.id))));
                            }
                        }
                        TypeDefKind::Enum { variants } => {
                            for v in variants {
                                for index in 0..v.payload.len() as u32 {
                                    let projection =
                                        crate::mir::Projection::VariantPayload(v.id, index);
                                    let ty = projected_value_type(
                                        self.types,
                                        self.definitions,
                                        ty,
                                        &projection,
                                    )?;
                                    pending
                                        .push((ty, field(FieldStep::VariantPayload(v.id, index))));
                                }
                            }
                        }
                        TypeDefKind::Builtin(BuiltinType::Frame) => return None,
                        TypeDefKind::Builtin(_) => {
                            pending.extend(arguments.iter().map(|&ty| (ty, None)))
                        }
                        TypeDefKind::ForeignHandle => {}
                    }
                }
                TypeKind::Tuple(fields) => pending.extend(
                    fields
                        .iter()
                        .enumerate()
                        .map(|(i, &ty)| (ty, field(FieldStep::Tuple(i as u32)))),
                ),
                TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => {
                    pending.push((*element, None));
                }
                TypeKind::Reference { target, .. } => {
                    if matches!(self.types.get(*target), Some(TypeKind::Slice { .. })) {
                        pending.push((*target, None));
                    }
                }
                TypeKind::Closure { body, .. } => {
                    self.capture_types(*body, shape, slot, &mut pending)?;
                }
                TypeKind::Function(_) => {
                    let states = states?;
                    let implementations = candidates
                        .get_or_init(|| states.callable_candidates())
                        .get(&slot?)?;
                    for implementation in implementations {
                        let (callee, _) = self.implementations.get(implementation)?;
                        self.capture_types(*callee, shape, slot, &mut pending)?;
                    }
                }
                TypeKind::Bool
                | TypeKind::Void
                | TypeKind::Never
                | TypeKind::Integer(_)
                | TypeKind::Float(_)
                | TypeKind::Internal(InternalType::CallableEnvironment) => {}
                _ => return None,
            }
        }
        Some(hooks)
    }

    fn capture_types(
        &self,
        body: BodyId,
        shape: &ContextShape,
        slot: Option<SlotId>,
        pending: &mut Vec<(TypeId, Option<SlotId>)>,
    ) -> Option<()> {
        for i in 0..self.definitions.closure_capture_count(body)? {
            let ty = self.definitions.closure_capture_type(body, i as u32)?;
            pending.push((ty, slot.and_then(|s| shape.env_field_slot(s, i as u32))));
        }
        Some(())
    }

    fn call_parks_current_task(&self, target: &CallTarget) -> bool {
        match target {
            CallTarget::Join | CallTarget::GeneratorResume { .. } => true,
            CallTarget::Intrinsic(id) => self
                .definitions
                .intrinsic(*id)
                .is_none_or(|def| !intrinsic_no_park(def.intrinsic_kind)),
            // Ordinary calls and cleanup propagate through their callees.
            // Spawning or constructing a generator does not suspend its caller.
            CallTarget::Direct(_)
            | CallTarget::Callable(_)
            | CallTarget::Spawn
            | CallTarget::SpawnIn
            | CallTarget::GeneratorConstructor(_) => false,
        }
    }

    /// Candidate bodies when no tabulated entry describes the runtime value.
    /// A concrete closure keeps its implementation even if a capture changes.
    fn callable_bodies(&self, ty: Option<TypeId>) -> Vec<BodyId> {
        if let Some(TypeKind::Closure { body, .. }) = ty.and_then(|ty| self.types.get(ty)) {
            return vec![*body];
        }
        self.definitions
            .closure_bodies()
            .into_iter()
            .filter(|&id| {
                ty.zip(self.prepared.get(id))
                    .is_none_or(|(ty, body)| self.callable_plan_types_match(ty, body))
            })
            .collect()
    }

    fn foreign_callback_bodies(
        &self,
        caller: &TypedBody,
        binding: BodyId,
        arguments: &[crate::mir::CallArgument],
    ) -> BTreeSet<BodyId> {
        let signature = self.prepared.get(binding).unwrap();
        let mut candidates = BTreeSet::new();
        for (arg, param) in arguments.iter().zip(&signature.parameter_slots) {
            let ty = signature.local_types[param];
            if crate::types::as_callable(self.types, ty).is_some() {
                let actual = arg.operand.as_local().and_then(|l| caller.local_type(l));
                candidates.extend(self.callable_bodies(Some(actual.copied().unwrap_or(ty))));
            }
        }
        candidates
    }

    /// Container elements can change after their construction-time analysis.
    /// Summarize each hook for an arbitrary receiver. At a call into C, only
    /// the supplied callbacks have to return while the C frame is still live.
    fn hook_effects(&self) -> HookEffects {
        let hooks: BTreeSet<_> = self
            .prepared
            .destructors
            .values()
            .map(|&(body, _)| body)
            .collect();
        let mut callbacks = BTreeMap::<BodyId, BTreeSet<BodyId>>::new();
        let mut callers = BTreeMap::<BodyId, BTreeSet<BodyId>>::new();
        let mut parking = BTreeSet::new();
        let mut opaque_callers = BTreeSet::new();
        let mut pending: Vec<_> = hooks.iter().copied().collect();
        while let Some(id) = pending.pop() {
            if !opaque_callers.insert(id) {
                continue;
            }
            let Some(body) = self.bodies.get(&id) else {
                parking.insert(id);
                continue;
            };
            let prepared = self.prepared.get(id).unwrap();
            if self.prepared.opaque_may_park.contains(&id) {
                parking.insert(id);
            }
            for hook in self
                .cleanup_hooks(body, &prepared.shape, None, true)
                .unwrap_or_else(|| hooks.clone())
            {
                callers.entry(hook).or_default().insert(id);
            }
            for block_id in prepared.possible_blocks(body) {
                let block = &body.blocks[block_id];
                let TerminatorKind::Call {
                    target, arguments, ..
                } = &block.terminator.kind
                else {
                    continue;
                };
                if self.call_parks_current_task(target) {
                    parking.insert(id);
                }
                let callees = match target {
                    CallTarget::Direct(callee) => {
                        if self.prepared.foreign_callbacks.contains(callee) {
                            let candidates = self.foreign_callback_bodies(body, *callee, arguments);
                            pending.extend(&candidates);
                            callbacks.entry(*callee).or_default().extend(candidates);
                        }
                        vec![*callee]
                    }
                    CallTarget::GeneratorConstructor(callee) => vec![*callee],
                    CallTarget::Callable(place) => {
                        self.callable_bodies(prepared.shape.place_value_type(*place))
                    }
                    CallTarget::Spawn | CallTarget::SpawnIn => {
                        let ty = arguments
                            .last()
                            .and_then(|a| a.operand.as_local())
                            .and_then(|l| body.local_type(l))
                            .copied();
                        self.callable_bodies(ty)
                    }
                    CallTarget::GeneratorResume { .. } => self
                        .bodies
                        .values()
                        .filter(|b| b.kind == crate::mir::BodyKind::Generator)
                        .map(|b| b.id)
                        .collect(),
                    CallTarget::Join | CallTarget::Intrinsic(_) => continue,
                };
                for callee in callees {
                    pending.push(callee);
                    if !matches!(
                        target,
                        CallTarget::Spawn
                            | CallTarget::SpawnIn
                            | CallTarget::GeneratorConstructor(_)
                    ) {
                        callers.entry(callee).or_default().insert(id);
                    }
                }
            }
        }
        let mut pending: Vec<_> = parking.iter().copied().collect();
        while let Some(id) = pending.pop() {
            for next in callers.remove(&id).into_iter().flatten() {
                if parking.insert(next) {
                    pending.push(next);
                }
            }
        }
        let unverified_callbacks = callbacks
            .into_iter()
            .filter_map(|(binding, candidates)| {
                (candidates.is_empty() || !candidates.is_disjoint(&parking)).then_some(binding)
            })
            .collect();
        HookEffects {
            opaque_callers,
            parking_hooks: hooks.intersection(&parking).copied().collect(),
            unverified_callbacks,
        }
    }
}

struct HookEffects {
    opaque_callers: BTreeSet<BodyId>,
    parking_hooks: BTreeSet<BodyId>,
    unverified_callbacks: BTreeSet<BodyId>,
}

// Cell cleanup is checked separately. Use an allowlist so that adding a new
// blocking intrinsic requires an explicit decision here.
fn intrinsic_no_park(kind: IntrinsicKind) -> bool {
    use IntrinsicKind::*;
    matches!(
        kind,
        Array
            | Len
            | Push
            | AppendBytes
            | Remove
            | Clear
            | Boxed
            | Unbox
            | MatrixFromValues
            | MatrixRows
            | RowCount
            | ColumnCount
            | SplitRows
            | TakeRow
            | AppendRows
            | TryRowLayout
            | ElementMut
            | RecombineRows
            | BitCast
            | ParseI64
            | HostExchange
            | Abort
            | SplitAt
            | RecombineSlices
            | Strided
            | StridedMut
            | StridedLen
            | StridedStride
            | StridedSelect
            | StridedSelectMut
            | StridedSlice
            | StridedSliceMut
            | SplitStrided
            | LanesMut
            | LaneCount
            | SplitLane
            | AtomicNew
            | AtomicLoad
            | AtomicStore
            | AtomicExchange
            | AtomicCompareExchange
            | AtomicFetchAdd
            | AtomicFetchSub
            | RequestCancel
            | CancelRequested
            | TaskGroupNew
            | SharedNew
            | SharedRetain
            | SharedTryClaim
            | ClaimMut
            | SharedPublish
            | SharedRelease
            | ModelUnknown
            | FfiIsNull
    )
}
