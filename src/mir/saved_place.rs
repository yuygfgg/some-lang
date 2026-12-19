//! Check the storage selected by an assignment before evaluating its RHS.

use std::collections::{BTreeMap, BTreeSet};

use super::draft::SavedAssignment;
use super::{
    ArgumentConvention, CallTarget, LocalRole, Operand, OperationKind, Place, Projection,
    TerminatorKind, TypedBody,
};
use crate::diagnostic::{CapabilityCode, Diagnostic, DiagnosticCode};
use crate::ids::{BlockId, BodyId, LocalId, PlaceId, Span};
use crate::types::{Definitions, RefMode, TypeInterner, TypeKind};

/// An open path also denotes arbitrary descendants, for example when a
/// reference returned by a call points into its argument.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Path {
    place: Place,
    open: bool,
}

impl Path {
    fn exact(place: Place) -> Self {
        Self { place, open: false }
    }

    fn extend(&self, steps: &[Projection]) -> Self {
        let mut path = self.clone();
        if !path.open {
            path.place.projections.extend_from_slice(steps);
            // Bound reference cycles while retaining a conservative prefix.
            if path.place.projections.len() > 32 {
                path.place.projections.truncate(32);
                path.open = true;
            }
        }
        path
    }

    /// The part of the saved address reached through this potential ancestor.
    fn suffix(&self, saved: &Self) -> Option<(Vec<Projection>, bool)> {
        if self.place.base != saved.place.base {
            return None;
        }
        let a = &self.place.projections;
        let b = &saved.place.projections;
        let index = |p: &Projection| matches!(p, Projection::Index(_) | Projection::IndexCursor(_));
        if a.iter()
            .zip(b)
            .any(|(x, y)| x != y && !(index(x) && index(y)))
        {
            return None;
        }
        if a.len() < b.len() {
            return Some((b[a.len()..].to_vec(), self.open || saved.open));
        }
        saved.open.then_some((Vec::new(), true))
    }
}

type Aliases = BTreeMap<LocalId, BTreeSet<Path>>;

fn origins(aliases: &Aliases, local: LocalId) -> BTreeSet<Path> {
    aliases.get(&local).cloned().unwrap_or_else(|| {
        BTreeSet::from([Path::exact(Place::new(
            local,
            vec![Projection::Dereference],
        ))])
    })
}

fn resolve(aliases: &Aliases, place: &Place) -> BTreeSet<Path> {
    let mut paths = BTreeSet::from([Path::exact(place.clone())]);
    if let Some(i) = place
        .projections
        .iter()
        .position(|p| *p == Projection::Dereference)
    {
        if let Some(targets) = aliases.get(&place.base) {
            paths.extend(
                targets
                    .iter()
                    .map(|p| p.extend(&place.projections[i + 1..])),
            );
        }
    }
    paths
}

fn aliases(body: &TypedBody, types: &TypeInterner) -> Aliases {
    let mut aliases = Aliases::new();
    let can_hold_reference = |local| {
        !matches!(
            body.local_type(local).and_then(|ty| types.get(*ty)),
            Some(
                TypeKind::Integer(_)
                    | TypeKind::Float(_)
                    | TypeKind::Bool
                    | TypeKind::Void
                    | TypeKind::Never
            )
        )
    };
    loop {
        let mut changed = false;
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                let (dest, paths) = match &op.kind {
                    OperationKind::Borrow {
                        source,
                        destination,
                        ..
                    } => {
                        let dest = &body.places[*destination];
                        (dest.base, resolve(&aliases, &body.places[*source]))
                    }
                    OperationKind::Store {
                        destination,
                        incoming: Operand::Local(local),
                    } if can_hold_reference(*destination) => {
                        (*destination, origins(&aliases, *local))
                    }
                    OperationKind::Copy {
                        source,
                        destination,
                    }
                    | OperationKind::Move {
                        source,
                        destination,
                    } if can_hold_reference(body.places[*destination].base)
                        && can_hold_reference(body.places[*source].base) =>
                    {
                        let src = &body.places[*source];
                        if body.places[*destination]
                            .projections
                            .contains(&Projection::Dereference)
                        {
                            continue;
                        }
                        (body.places[*destination].base, origins(&aliases, src.base))
                    }
                    OperationKind::Construct {
                        fields,
                        destination,
                        ..
                    } => {
                        let paths = fields
                            .iter()
                            .filter_map(|arg| arg.as_local())
                            .filter(|id| can_hold_reference(*id))
                            .flat_map(|id| origins(&aliases, id))
                            .collect();
                        (body.places[*destination].base, paths)
                    }
                    _ => continue,
                };
                let set = aliases.entry(dest).or_default();
                let size = set.len();
                set.extend(paths);
                changed |= size != set.len();
            }
            if let TerminatorKind::Call {
                arguments,
                destination,
                ..
            } = &block.terminator.kind
            {
                let dest = body.places[*destination].base;
                if can_hold_reference(dest) {
                    let paths: Vec<_> = arguments
                        .iter()
                        .filter_map(|arg| arg.operand.as_local())
                        .filter(|id| can_hold_reference(*id))
                        .flat_map(|id| origins(&aliases, id))
                        .map(|mut path| {
                            path.open = true;
                            path
                        })
                        .collect();
                    let set = aliases.entry(dest).or_default();
                    let size = set.len();
                    set.extend(paths);
                    changed |= size != set.len();
                }
            }
        }
        if !changed {
            return aliases;
        }
    }
}

/// Map a local to the inline storage that its references can reach. Calls
/// can also write references through arguments. The caller must account for
/// those escapes separately.
pub(super) fn borrowed_locals(
    body: &TypedBody,
    types: &TypeInterner,
    exposed: &BTreeSet<LocalId>,
) -> BTreeMap<LocalId, BTreeSet<LocalId>> {
    let mut result = BTreeMap::<_, BTreeSet<_>>::new();
    for (holder, paths) in aliases(body, types) {
        for path in paths {
            let place = path.place;
            if exposed.contains(&place.base)
                && !place.projections.contains(&Projection::Dereference)
            {
                result.entry(holder).or_default().insert(place.base);
            }
        }
    }
    result
}

/// Direct calls translate the remaining path to the corresponding parameter.
/// Opaque calls may invalidate any storage below their exclusive arguments.
#[derive(Clone, Copy)]
enum Effect {
    Write,
    Call(BodyId, usize),
}

struct BodyEffects {
    parameters: Vec<LocalId>,
    aliases: Aliases,
    events: Vec<(BlockId, Span, Path, Effect)>,
    predecessors: BTreeMap<BlockId, Vec<BlockId>>,
}

impl BodyEffects {
    fn new(body: &TypedBody, definitions: &Definitions, types: &TypeInterner) -> Self {
        let aliases = aliases(body, types);
        let mut events = Vec::new();
        let mut predecessors: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        for (id, block) in body.iter_blocks() {
            for next in super::successors(&block.terminator.kind) {
                predecessors.entry(next).or_default().push(id);
            }
            let mut write = |span, place: PlaceId| {
                events.extend(
                    resolve(&aliases, &body.places[place])
                        .into_iter()
                        .map(|p| (id, span, p, Effect::Write)),
                );
            };
            let mut stores = Vec::new();
            for op in &block.operations {
                let span = op.source.primary;
                match &op.kind {
                    OperationKind::Move {
                        source,
                        destination,
                    } => {
                        write(span, *source);
                        write(span, *destination);
                    }
                    OperationKind::Drop { target, .. } => write(span, *target),
                    OperationKind::Constant { destination, .. }
                    | OperationKind::Copy { destination, .. }
                    | OperationKind::Construct { destination, .. }
                    | OperationKind::Borrow { destination, .. }
                    | OperationKind::Unary { destination, .. }
                    | OperationKind::Binary { destination, .. }
                    | OperationKind::Convert { destination, .. } => write(span, *destination),
                    OperationKind::Store { destination, .. } => stores.push((
                        id,
                        span,
                        Path::exact(Place::direct(*destination)),
                        Effect::Write,
                    )),
                    _ => {}
                }
            }
            let span = block.terminator.source.primary;
            if let TerminatorKind::Call {
                destination,
                target,
                arguments,
                ..
            } = &block.terminator.kind
            {
                write(span, *destination);
                for (i, arg) in arguments.iter().enumerate() {
                    let Some(local) = arg.operand.as_local() else {
                        continue;
                    };
                    if arg.convention == ArgumentConvention::Reference(RefMode::Shared) {
                        continue;
                    }
                    let effect = match target {
                        CallTarget::Direct(id) => Effect::Call(*id, i),
                        CallTarget::GeneratorConstructor(_) => continue,
                        CallTarget::Intrinsic(id)
                            if i != 0
                                || !definitions.intrinsic(*id).is_some_and(|d| {
                                    d.intrinsic_kind.invalidates_saved_destination()
                                }) =>
                        {
                            continue
                        }
                        _ => Effect::Write,
                    };
                    events.extend(
                        origins(&aliases, local)
                            .into_iter()
                            .map(|p| (id, span, p, effect)),
                    );
                }
            }
            events.extend(stores);
        }
        let parameters = body
            .iter_locals()
            .filter(|(_, l)| l.role == LocalRole::Parameter)
            .map(|(id, _)| id)
            .collect();
        Self {
            aliases,
            parameters,
            events,
            predecessors,
        }
    }

    // The Err arm of `?` and explicit exits can destroy the base of the
    // saved place. They never perform this write. Stop at the start of the
    // RHS so a loop backedge cannot count a later assignment as this one.
    fn continuing_blocks(&self, assignment: &SavedAssignment) -> BTreeSet<BlockId> {
        let mut live = BTreeSet::new();
        let mut pending = vec![assignment.rhs_exit];
        while let Some(block) = pending.pop() {
            if live.insert(block) && block != assignment.rhs_entry {
                if let Some(previous) = self.predecessors.get(&block) {
                    pending.extend(previous);
                }
            }
        }
        live
    }
}

pub(super) fn check(
    assignments: &[SavedAssignment],
    bodies: &[TypedBody],
    definitions: &Definitions,
    types: &TypeInterner,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    if assignments.is_empty() {
        return diagnostics;
    }
    let bodies: BTreeMap<_, _> = bodies.iter().map(|b| (b.id, b)).collect();
    let mut summaries = BTreeMap::new();
    for assignment in assignments {
        let body = bodies[&assignment.body];
        let effects = summaries
            .entry(body.id)
            .or_insert_with(|| BodyEffects::new(body, definitions, types));
        let saved = resolve(&effects.aliases, &body.places[assignment.place]);
        let mut pending = Vec::new();
        let mut seen = BTreeSet::new();
        let mut invalid = None;
        let continuing = effects.continuing_blocks(assignment);
        for (block, span, path, effect) in &effects.events {
            if span.file != assignment.rhs.file
                || span.start < assignment.rhs.start
                || span.end > assignment.rhs.end
                || !continuing.contains(block)
            {
                continue;
            }
            for target in &saved {
                if let Some((steps, open)) = path.suffix(target) {
                    match *effect {
                        Effect::Write => invalid = Some((*span, None)),
                        Effect::Call(id, index) => pending.push((id, index, steps, open, *span)),
                    }
                }
            }
        }
        while invalid.is_none() {
            let Some((id, index, steps, open, span)) = pending.pop() else {
                break;
            };
            if !seen.insert((id, index, steps.clone(), open)) {
                continue;
            }
            let Some(callee) = bodies.get(&id) else {
                invalid = Some((span, None));
                break;
            };
            let callee = summaries
                .entry(id)
                .or_insert_with(|| BodyEffects::new(callee, definitions, types));
            let Some(param) = callee.parameters.get(index) else {
                invalid = Some((span, None));
                break;
            };
            let mut projections = vec![Projection::Dereference];
            projections.extend(steps);
            let target = Path {
                place: Place::new(*param, projections),
                open,
            };
            for (_, operation, path, effect) in &callee.events {
                // Rebinding the callee's local parameter leaves its referent in place.
                if path.place.is_direct() {
                    continue;
                }
                if let Some((steps, open)) = path.suffix(&target) {
                    match *effect {
                        Effect::Write => {
                            invalid = Some((span, Some(*operation)));
                            break;
                        }
                        Effect::Call(id, index) => pending.push((id, index, steps, open, span)),
                    }
                }
            }
        }
        if let Some((span, operation)) = invalid {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::Capability(CapabilityCode::InvalidatedDestination),
                "the right-hand side may invalidate the assignment destination before the write",
                span,
            );
            if let Some(lhs) = assignment.lhs {
                diagnostic = diagnostic.with_related(
                    lhs,
                    "the destination is selected here before evaluating the right-hand side",
                );
            }
            if let Some(origin) = operation.filter(|s| *s != span && !s.is_synthetic()) {
                diagnostic = diagnostic.with_related(
                    origin,
                    "the called function may change the destination's storage here",
                );
            }
            diagnostics.push(diagnostic.with_note(
                "evaluate the right-hand side in a separate binding first, then assign to a destination that is still valid",
            ));
        }
    }
    diagnostics
}
