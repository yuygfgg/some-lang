//! Prepare storage for captured values and array members.
//!
//! Reachability restricts the set of closures that can enter an erased
//! function slot. Compatible closures share a layout. Each capture and
//! each distinct member path has a slot for its resources.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    concrete_capture_type, environment_element_type, nominal_builtin, projected_value_type,
    unboxed_type, BodyRoleAllocator, PrepareError, DEFAULT_ENV_CAPACITY, MAX_FIELD_DEPTH,
};
use crate::analysis::limits::DEFAULT_MAX_INLINE_ARRAY_ELEMENTS;
use crate::analysis::shape::{ContextShapeBuilder, FieldStep, MemberStep, OwnershipConvention};
use crate::ids::{BodyId, GenericParamId, SlotId, TypeId};
use crate::mir::{AggregateKind, CallTarget, OperationKind, Projection, TerminatorKind, TypedBody};
use crate::types::definitions::{BuiltinType, Definitions};
use crate::types::interner::TypeInterner;
use crate::types::TypeKind;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ClosureCandidates {
    bodies: Vec<BodyId>,
    arguments: BTreeMap<GenericParamId, BTreeSet<TypeId>>,
}

impl ClosureCandidates {
    pub(super) fn all(definitions: &Definitions) -> Self {
        Self {
            bodies: definitions.closure_bodies(),
            ..Self::default()
        }
    }

    pub(super) fn admits(&self, param: &GenericParamId, ty: &TypeId) -> bool {
        self.arguments
            .get(param)
            .is_none_or(|choices| choices.contains(ty))
    }

    // A closure inherits its enclosing function's type parameters. A named
    // function value has an adapter with a direct call. Follow forwarded
    // arguments through these calls. Leave a parameter unconstrained if any
    // caller is unknown or if canonicalization can change the argument.
    fn resolve(&mut self, types: &TypeInterner, defs: &Definitions) {
        let edges = std::mem::take(&mut self.arguments);
        'parameter: for &root in edges.keys() {
            let mut pending = vec![root];
            let mut seen = BTreeSet::new();
            let mut domain = BTreeSet::new();
            while let Some(param) = pending.pop() {
                if !seen.insert(param) {
                    continue;
                }
                let Some(options) = edges.get(&param) else {
                    continue 'parameter;
                };
                for &arg in options {
                    if let Some(TypeKind::Parameter(next)) = types.get(arg) {
                        pending.push(*next);
                    } else if nominal_builtin(types, defs, arg) == Some(BuiltinType::Box)
                        || concrete_capture_type(types, arg, &BTreeMap::new()).is_none()
                    {
                        continue 'parameter;
                    } else {
                        domain.insert(arg);
                    }
                }
            }
            if !domain.is_empty() {
                self.arguments.insert(root, domain);
            }
        }
    }

    fn compatible(&self, sub: TypeId, sup: TypeId, types: &TypeInterner) -> bool {
        use crate::analysis::specialization::may_be_subtype;
        let choices = |ty| match types.get(ty) {
            Some(TypeKind::Parameter(param)) => self.arguments.get(param),
            _ => None,
        };
        match (choices(sub), choices(sup)) {
            (Some(options), None) => options.iter().any(|&arg| may_be_subtype(arg, sup, types)),
            (None, Some(options)) => options.iter().any(|&arg| may_be_subtype(sub, arg, types)),
            _ => may_be_subtype(sub, sup, types),
        }
    }
}

/// Find every callable that the selected entry points can construct. A
/// callback can carry a loan or task even if nobody ever invokes it. Follow
/// its constructor and the bodies it may enter, including adapters for
/// named functions and suspended generators.
pub(crate) fn reachable_closures(
    bodies: &BTreeMap<BodyId, &TypedBody>,
    types: &TypeInterner,
    defs: &Definitions,
    narrow: bool,
    roots: impl Iterator<Item = BodyId>,
) -> std::sync::Arc<ClosureCandidates> {
    let mut candidates = ClosureCandidates::default();
    let mut pending: Vec<_> = roots.collect();
    let mut reached = BTreeSet::new();
    let mut closures = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !reached.insert(id) {
            continue;
        }
        let Some(body) = bodies.get(&id) else {
            continue;
        };
        for (_, block) in body.iter_blocks() {
            if let TerminatorKind::Call {
                target: CallTarget::Direct(callee) | CallTarget::GeneratorConstructor(callee),
                ref type_arguments,
                ..
            } = block.terminator.kind
            {
                pending.push(callee);
                if let Some(sig) = bodies
                    .get(&callee)
                    .and_then(|body| defs.signatures().get(body.signature))
                {
                    for (&param, &arg) in sig.generics.iter().zip(type_arguments) {
                        candidates.arguments.entry(param).or_default().insert(arg);
                    }
                }
            }
            for operation in &block.operations {
                if let OperationKind::Construct {
                    kind: AggregateKind::ClosureEnvironment { body },
                    ..
                } = operation.kind
                {
                    if closures.insert(body) {
                        pending.push(body);
                    }
                }
            }
        }
    }
    // Implicit destructor calls do not carry arguments in the MIR graph.
    for (_, destructor) in defs.destructors() {
        if let Some(sig) = defs.signature_for(destructor) {
            for param in &sig.generics {
                candidates.arguments.remove(param);
            }
        }
    }
    candidates.bodies = closures.into_iter().collect();
    if narrow {
        candidates.resolve(types, defs);
    } else {
        candidates.arguments.clear();
    }
    std::sync::Arc::new(candidates)
}

/// The alternatives for a field in a captured aggregate. A field can carry
/// a callback itself or hold an array with one slot per resource path.
#[derive(Default)]
struct CapturedField {
    direct: BTreeSet<TypeId>,
    members: Vec<BTreeSet<TypeId>>,
}

impl CapturedField {
    fn merge(&mut self, other: Self) {
        self.direct.extend(other.direct);
        self.members
            .resize_with(self.members.len().max(other.members.len()), BTreeSet::new);
        for (slot, types) in self.members.iter_mut().zip(other.members) {
            slot.extend(types);
        }
    }

    fn callbacks<'a>(
        &'a self,
        types: &'a TypeInterner,
    ) -> impl Iterator<Item = (usize, TypeId)> + 'a {
        std::iter::once(&self.direct)
            .chain(&self.members)
            .enumerate()
            .flat_map(|(i, set)| set.iter().map(move |&ty| (i, ty)))
            .filter(|&(_, ty)| {
                matches!(
                    types.get(ty),
                    Some(TypeKind::Function(_) | TypeKind::Closure { .. })
                )
            })
    }
}

/// Capture storage for a concrete closure or the union of possible function values.
/// Child layouts follow closure-valued captures through the same preparation path.
#[derive(Default)]
pub(super) struct EnvironmentLayout {
    fields: Vec<EnvironmentLayout>,
    record: BTreeMap<Vec<FieldStep>, EnvironmentLayout>,
    ty: Option<TypeId>,
}

impl EnvironmentLayout {
    pub(super) fn for_value(
        types: &TypeInterner,
        defs: &Definitions,
        all: &ClosureCandidates,
        ty: TypeId,
        environment: Option<BodyId>,
        fallback: usize,
    ) -> Result<Self, PrepareError> {
        let element = environment_element_type(types, defs, ty);
        if all.bodies.is_empty() && defs.closure_bodies().is_empty() {
            let mut fields = Vec::new();
            fields.resize_with(fallback, Self::default);
            return Ok(Self {
                fields,
                ..Self::default()
            });
        }
        let candidates = environment
            .map(|body| vec![body])
            .unwrap_or_else(|| Self::candidates(types, defs, all, element));
        let mut remaining = DEFAULT_MAX_INLINE_ARRAY_ELEMENTS;
        Self::for_roots(types, defs, all, &candidates, &mut remaining)
    }

    fn for_roots(
        types: &TypeInterner,
        defs: &Definitions,
        all: &ClosureCandidates,
        roots: &[BodyId],
        remaining: &mut usize,
    ) -> Result<Self, PrepareError> {
        let depth = Self::depth_limit(types, defs, all, roots)?;
        Self::for_bodies(types, defs, all, roots, &[], depth, remaining)
    }

    // A function value can hold only closures with a compatible signature.
    // In particular, unrelated wrappers must not recursively multiply the
    // environment of every callback that happens to have the same arity.
    fn candidates(
        types: &TypeInterner,
        defs: &Definitions,
        all: &ClosureCandidates,
        ty: TypeId,
    ) -> Vec<BodyId> {
        match types.get(ty) {
            Some(TypeKind::Closure { body, .. }) => vec![*body],
            Some(TypeKind::Function(signature)) => {
                let Some(expected) = types.callable(*signature) else {
                    return all.bodies.clone();
                };
                all.bodies
                    .iter()
                    .copied()
                    .filter(|&body| {
                        let Some(actual) = defs.closure_signature(body) else {
                            return true;
                        };
                        actual.parameters.len() == expected.parameters.len()
                            && actual
                                .parameters
                                .iter()
                                .zip(&expected.parameters)
                                .all(|(a, e)| {
                                    a.permits_vacancy_on_error == e.permits_vacancy_on_error
                                        && all.compatible(e.passing_type, a.passing_type, types)
                                })
                            && all.compatible(actual.result, expected.result, types)
                    })
                    .collect()
            }
            _ => vec![],
        }
    }

    /// Compute the branching cost for this signature. A callback can
    /// capture another callback directly or through a record or array.
    /// Unrelated closures must not reduce the depth available to either.
    fn depth_limit(
        types: &TypeInterner,
        defs: &Definitions,
        all: &ClosureCandidates,
        roots: &[BodyId],
    ) -> Result<usize, PrepareError> {
        let mut pending = roots.to_vec();
        let mut visited = BTreeSet::new();
        let mut nested = BTreeSet::new();
        let mut callbacks = BTreeMap::<usize, BTreeSet<BodyId>>::new();
        let mut wrappers = BTreeSet::new();
        let mut record_callbacks = BTreeMap::<_, BTreeSet<BodyId>>::new();
        let mut width = 0;
        let mut member_width = 0;
        let mut concrete_depth = 1;
        let has_captures = |&id: &BodyId| defs.closure_capture_count(id).unwrap_or(0) > 0;
        while let Some(body) = pending.pop() {
            if !visited.insert(body) {
                continue;
            }
            let count = defs.closure_capture_count(body).unwrap_or(0);
            width = width.max(count);
            let mut wraps_concrete = false;
            for index in 0..count {
                let Some(ty) = defs.closure_capture_type(body, index as u32) else {
                    continue;
                };
                let element = environment_element_type(types, defs, ty);
                if nominal_builtin(types, defs, ty) == Some(BuiltinType::Array) {
                    let paths = MemberLayout::for_type(types, defs, element)
                        .ok_or(PrepareError::EnvironmentTooLarge)?;
                    if !paths.is_empty() {
                        wrappers.insert(body);
                        member_width = member_width.max(paths.len());
                        nested.insert(index);
                        for member in paths.into_values().flatten() {
                            pending.extend(Self::candidates(types, defs, all, member));
                        }
                    }
                } else {
                    for (path, member) in MemberLayout::record(types, defs, ty)? {
                        for (position, callback) in member.callbacks(types) {
                            let children = Self::candidates(types, defs, all, callback);
                            if children.iter().any(has_captures) {
                                wrappers.insert(body);
                            }
                            record_callbacks
                                .entry((index, path.clone(), position))
                                .or_default()
                                .extend(children.iter().copied());
                            pending.extend(children);
                        }
                    }
                }
                if matches!(
                    types.get(element),
                    Some(TypeKind::Closure { .. } | TypeKind::Function(_))
                ) {
                    wraps_concrete |= matches!(types.get(element), Some(TypeKind::Closure { .. }));
                    let children = Self::candidates(types, defs, all, element);
                    if children.iter().any(has_captures) {
                        wrappers.insert(body);
                        callbacks
                            .entry(index)
                            .or_default()
                            .extend(children.iter().copied());
                        pending.extend(children);
                    }
                }
            }
            concrete_depth += usize::from(wraps_concrete);
        }
        // A leaf contributes its captures once per layer. Only a callback
        // that can wrap another callback multiplies the next layer.
        let leaf_width = |alternatives: &BTreeSet<BodyId>| {
            if alternatives.iter().any(|body| wrappers.contains(body)) {
                return None;
            }
            Some(
                alternatives
                    .iter()
                    .filter_map(|&id| defs.closure_capture_count(id))
                    .max()
                    .unwrap_or(0),
            )
        };
        let mut leaf_slots = 0;
        for (index, alternatives) in callbacks {
            if let Some(slots) = leaf_width(&alternatives) {
                leaf_slots += slots;
            } else {
                nested.insert(index);
            }
        }
        // Each record field needs a holder. Only fields with a recursive
        // alternative can add another layer of holders beneath that field.
        let mut record_branches = 0;
        for alternatives in record_callbacks.values() {
            if let Some(slots) = leaf_width(alternatives) {
                leaf_slots += slots;
            } else {
                record_branches += 1;
            }
        }
        let branches = nested.len().max(member_width) + record_branches;
        width = (width + leaf_slots)
            .max(member_width)
            .max(record_callbacks.len());
        let mut budget = DEFAULT_ENV_CAPACITY;
        let mut layers = 0;
        while width > 0 && width <= budget && layers < MAX_FIELD_DEPTH {
            budget -= width;
            layers += 1;
            width = width.saturating_mul(branches);
        }
        let erased_depth = layers + usize::from(member_width > 0 || leaf_slots > 0);
        // A terminal member or leaf uses its own holders. It does not
        // consume another layer of recursive wrappers.
        Ok(concrete_depth.min(MAX_FIELD_DEPTH).max(erased_depth))
    }

    fn for_bodies(
        types: &TypeInterner,
        defs: &Definitions,
        all: &ClosureCandidates,
        bodies: &[BodyId],
        members: &[BTreeSet<TypeId>],
        depth: usize,
        remaining: &mut usize,
    ) -> Result<Self, PrepareError> {
        if depth == 0 {
            return Ok(Self::default());
        }
        let count = bodies
            .iter()
            .filter_map(|body| defs.closure_capture_count(*body))
            .max()
            .unwrap_or(0)
            .max(members.len());
        *remaining = remaining
            .checked_sub(count)
            .ok_or(PrepareError::EnvironmentTooLarge)?;
        let mut fields = Vec::with_capacity(count);
        for index in 0..count {
            let mut children = BTreeSet::new();
            let capture_types: BTreeSet<_> = bodies
                .iter()
                .filter_map(|body| defs.closure_capture_type(*body, index as u32))
                .chain(members.get(index).into_iter().flatten().copied())
                .collect();
            let mut nested = Vec::new();
            let mut record = BTreeMap::<_, CapturedField>::new();
            for &ty in &capture_types {
                // A concrete array gets its member layout from InlineFields.
                // An erased capture must reserve the same positional holders
                // until dispatch can recover their field paths.
                if capture_types.len() > 1
                    && nominal_builtin(types, defs, ty) == Some(BuiltinType::Array)
                {
                    let element = environment_element_type(types, defs, ty);
                    let paths = MemberLayout::for_type(types, defs, element)
                        .ok_or(PrepareError::EnvironmentTooLarge)?;
                    nested.resize_with(nested.len().max(paths.len()), BTreeSet::new);
                    for (slot, member) in nested.iter_mut().zip(paths.into_values()) {
                        slot.extend(member);
                    }
                } else {
                    for (path, member) in MemberLayout::record(types, defs, ty)? {
                        record.entry(path).or_default().merge(member);
                    }
                }
                children.extend(Self::candidates(
                    types,
                    defs,
                    all,
                    environment_element_type(types, defs, ty),
                ));
            }
            // Selecting a member uses the depth already charged for its array.
            // A position that can open another array must still consume depth.
            let member_callback = nested.is_empty()
                && members.get(index).is_some_and(|alternatives| {
                    alternatives.iter().any(|&ty| {
                        matches!(
                            types.get(ty),
                            Some(TypeKind::Function(_) | TypeKind::Closure { .. })
                        )
                    })
                });
            let mut child = Self::for_bodies(
                types,
                defs,
                all,
                &children.into_iter().collect::<Vec<_>>(),
                &nested,
                depth - usize::from(!member_callback),
                remaining,
            )?;
            if capture_types.len() == 1 {
                child.ty = capture_types.first().copied();
            }
            // Field paths remain distinct even when different wrappers share
            // a capture position. Each callback has its own nested environment.
            if !record
                .values()
                .any(|field| field.callbacks(types).next().is_some())
            {
                record.clear();
            }
            *remaining = remaining
                .checked_sub(record.len())
                .ok_or(PrepareError::EnvironmentTooLarge)?;
            for (path, field) in record {
                let candidates: BTreeSet<_> = field
                    .direct
                    .iter()
                    .flat_map(|&ty| Self::candidates(types, defs, all, ty))
                    .collect();
                let mut member = Self::for_bodies(
                    types,
                    defs,
                    all,
                    &candidates.into_iter().collect::<Vec<_>>(),
                    &field.members,
                    depth - 1,
                    remaining,
                )?;
                if field.direct.len() == 1 {
                    member.ty = field.direct.first().copied();
                }
                child.record.insert(path, member);
            }
            fields.push(child);
        }
        Ok(Self {
            fields,
            ..Self::default()
        })
    }

    pub(super) fn allocate(
        &self,
        base: SlotId,
        roles: &mut BodyRoleAllocator<'_>,
        builder: &mut ContextShapeBuilder,
        slot_types: &mut BTreeMap<SlotId, TypeId>,
    ) -> Result<(), PrepareError> {
        let mut slots = Vec::with_capacity(self.fields.len());
        let captures = self.fields.iter().map(|child| (None, child));
        let members = self
            .record
            .iter()
            .map(|(path, child)| (Some(path.as_slice()), child));
        for (path, child) in captures.chain(members) {
            let slot = child.allocate_slot(base, path, roles, builder, slot_types)?;
            if path.is_none() {
                slots.push(slot);
            }
            if !child.fields.is_empty() || !child.record.is_empty() {
                child.allocate(slot, roles, builder, slot_types)?;
            }
        }
        *builder = std::mem::take(builder).env_field_slots(base, slots);
        Ok(())
    }

    /// Keep the by-value builder updates outside the recursive stack frame.
    fn allocate_slot(
        &self,
        base: SlotId,
        path: Option<&[FieldStep]>,
        roles: &mut BodyRoleAllocator<'_>,
        builder: &mut ContextShapeBuilder,
        slot_types: &mut BTreeMap<SlotId, TypeId>,
    ) -> Result<SlotId, PrepareError> {
        let slot = roles.alloc_slot()?;
        let storage = roles.alloc_storage_role()?;
        let allocation = roles.alloc_allocation_role()?;
        if let Some(path) = path {
            *builder = std::mem::take(builder).field(base, path.to_vec(), slot, self.ty);
        }
        *builder = std::mem::take(builder)
            .slot_footprint(slot, [storage])
            .storage_allocation(storage, allocation)
            .copyable(slot, false)
            .convention(slot, OwnershipConvention::OrdinaryValue);
        if let Some(ty) = self.ty {
            slot_types.insert(slot, ty);
            builder.shape.field_value_types.insert(slot, ty);
        }
        Ok(slot)
    }
}

/// An array can lose every index while keeping its member fields distinct.
/// A nested array adds one wildcard. At a recursive array the layout
/// records the array path and reuses the member paths for deeper levels.
pub(super) struct MemberLayout<'a> {
    types: &'a TypeInterner,
    definitions: &'a Definitions,
    ancestors: Vec<TypeId>,
    path: Vec<MemberStep>,
    fields: BTreeMap<Vec<MemberStep>, Option<TypeId>>,
    arrays: Option<Vec<Vec<MemberStep>>>,
    remaining: usize,
}

impl<'a> MemberLayout<'a> {
    /// Erasure can put a callback record and an unrelated scalar in the same
    /// capture slot. Reserve the record's resource paths before dispatch.
    fn record(
        types: &'a TypeInterner,
        definitions: &'a Definitions,
        ty: TypeId,
    ) -> Result<BTreeMap<Vec<FieldStep>, CapturedField>, PrepareError> {
        let ty = unboxed_type(types, definitions, ty);
        let mut record = BTreeMap::<_, CapturedField>::new();
        if !matches!(
            types.get(ty),
            Some(TypeKind::Tuple(_) | TypeKind::Nominal { .. })
        ) || nominal_builtin(types, definitions, ty).is_some()
        {
            return Ok(record);
        }
        let members =
            Self::for_type(types, definitions, ty).ok_or(PrepareError::EnvironmentTooLarge)?;
        for (path, member) in members {
            let mut fields = Vec::new();
            let mut steps = path.into_iter();
            while let Some(MemberStep::Field(step)) = steps.next() {
                fields.push(step);
                record.entry(fields.clone()).or_default();
            }
            let Some(field) = record.get_mut(&fields) else {
                continue;
            };
            if steps.len() == 0 {
                // An array of callbacks uses its own slot as the family holder.
                field.direct.extend(member);
            } else {
                // The remaining steps select a member after the first wildcard.
                field.members.push(member.into_iter().collect());
            }
        }
        Ok(record)
    }

    fn new(types: &'a TypeInterner, definitions: &'a Definitions) -> Self {
        Self {
            types,
            definitions,
            ancestors: Vec::new(),
            path: Vec::new(),
            fields: BTreeMap::new(),
            arrays: None,
            remaining: DEFAULT_MAX_INLINE_ARRAY_ELEMENTS,
        }
    }

    /// A member can own several arrays of the same type. Retain the
    /// distinct field paths even when no element index survives a call.
    pub(super) fn array_paths(
        types: &'a TypeInterner,
        definitions: &'a Definitions,
        element: TypeId,
    ) -> Option<Vec<Vec<MemberStep>>> {
        let mut layout = Self::new(types, definitions);
        layout.arrays = Some(Vec::new());
        layout.collect(element)?;
        layout.arrays
    }

    pub(super) fn for_type(
        types: &'a TypeInterner,
        definitions: &'a Definitions,
        ty: TypeId,
    ) -> Option<BTreeMap<Vec<MemberStep>, Option<TypeId>>> {
        let mut layout = Self::new(types, definitions);
        layout.collect(ty)?;
        // Tag markers are useful only when a member can hold a resource.
        if layout.fields.values().all(Option::is_none) {
            layout.fields.clear();
        }
        Some(layout.fields)
    }

    /// Allocate holders in field order. Only callables need additional
    /// capture slots. All holders share the same preparation budget.
    pub(super) fn allocate(
        types: &'a TypeInterner,
        definitions: &'a Definitions,
        element: TypeId,
        owner: SlotId,
        roles: &mut BodyRoleAllocator<'_>,
        builder: &mut ContextShapeBuilder,
        local_types: &mut BTreeMap<SlotId, TypeId>,
    ) -> Result<(), PrepareError> {
        let paths =
            Self::for_type(types, definitions, element).ok_or(PrepareError::EnvironmentTooLarge)?;
        if paths.is_empty() {
            return Ok(());
        }
        // A captured array field can already have its positional holders.
        // Attach the concrete paths without restarting the closure budget.
        if builder.shape.env_field_slots(owner).len() < paths.len() {
            let mut remaining = DEFAULT_MAX_INLINE_ARRAY_ELEMENTS - paths.len();
            let candidates = &builder.shape.closure_candidates;
            let mut layout = EnvironmentLayout::default();
            for &ty in paths.values() {
                let mut child = if let Some(callback) = ty.filter(|&ty| {
                    matches!(
                        types.get(ty),
                        Some(TypeKind::Function(_) | TypeKind::Closure { .. })
                    )
                }) {
                    let roots =
                        EnvironmentLayout::candidates(types, definitions, candidates, callback);
                    EnvironmentLayout::for_roots(
                        types,
                        definitions,
                        candidates,
                        &roots,
                        &mut remaining,
                    )?
                } else {
                    EnvironmentLayout::default()
                };
                child.ty = ty;
                layout.fields.push(child);
            }
            layout.allocate(owner, roles, builder, local_types)?;
        }
        let slots = builder.shape.env_field_slots(owner);
        let members: BTreeMap<_, _> = paths.into_keys().zip(slots.iter().copied()).collect();
        builder
            .shape
            .summary_owners
            .extend(members.values().map(|&slot| (slot, owner)));
        builder.shape.element_summaries.insert(owner, members);
        Ok(())
    }

    fn descend(&mut self, step: MemberStep, ty: TypeId) -> Option<()> {
        self.path.push(step);
        let fields = self.fields.len();
        self.collect(ty)?;
        // An outer tag can be present even when its nested resource is
        // absent. The enclosing payload needs a tag marker only.
        if matches!(step, MemberStep::Field(FieldStep::VariantPayload(..)))
            && fields != self.fields.len()
        {
            self.fields.entry(self.path.clone()).or_insert(None);
        }
        self.path.pop();
        Some(())
    }

    fn collect(&mut self, ty: TypeId) -> Option<()> {
        if self.ancestors.contains(&ty) {
            // Keep the path to a recursive array. Its members use the same
            // summaries as the outer array, without growing the layout.
            if let Some((MemberStep::Each, array)) = self.path.split_last() {
                self.fields.entry(array.to_vec()).or_insert(None);
            }
            return Some(());
        }
        self.remaining = self.remaining.checked_sub(1)?;
        if self.path.len() >= MAX_FIELD_DEPTH {
            return None;
        }
        self.ancestors.push(ty);
        match self.types.get(ty) {
            Some(TypeKind::Reference { .. })
                if self.path.iter().any(|s| matches!(s, MemberStep::Field(_))) =>
            {
                self.fields.insert(self.path.clone(), Some(ty));
            }
            Some(TypeKind::Function(_) | TypeKind::Closure { .. }) => {
                if !self.path.is_empty() {
                    self.fields.insert(self.path.clone(), Some(ty));
                }
            }
            Some(TypeKind::Tuple(fields)) => {
                for (i, &child) in fields.iter().enumerate() {
                    self.descend(MemberStep::Field(FieldStep::Tuple(i as u32)), child)?;
                }
            }
            Some(TypeKind::InlineArray { element, .. }) => {
                self.descend(MemberStep::Each, *element)?;
            }
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) => {
                let decl = self.definitions.type_def(*definition)?;
                match decl.builtin() {
                    Some(BuiltinType::Task | BuiltinType::Claim | BuiltinType::TaskGroup) => {
                        if !self.path.is_empty() {
                            self.fields.insert(self.path.clone(), Some(ty));
                        }
                    }
                    Some(BuiltinType::Array) => {
                        if let Some(arrays) = &mut self.arrays {
                            arrays.push(self.path.clone());
                        }
                        self.descend(MemberStep::Each, *arguments.first()?)?
                    }
                    Some(BuiltinType::Box) => self.collect(*arguments.first()?)?,
                    _ => {
                        for field in decl.fields().into_iter().flatten() {
                            let selector = Projection::Field(field.id);
                            if let Some(child) =
                                projected_value_type(self.types, self.definitions, ty, &selector)
                            {
                                self.descend(MemberStep::Field(FieldStep::Field(field.id)), child)?;
                            }
                        }
                        for variant in decl.variants().into_iter().flatten() {
                            for i in 0..variant.payload.len() as u32 {
                                let selector = Projection::VariantPayload(variant.id, i);
                                if let Some(child) = projected_value_type(
                                    self.types,
                                    self.definitions,
                                    ty,
                                    &selector,
                                ) {
                                    let step = FieldStep::VariantPayload(variant.id, i);
                                    self.descend(MemberStep::Field(step), child)?;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        self.ancestors.pop();
        Some(())
    }
}
