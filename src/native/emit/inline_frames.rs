//! Decide which generator frames can reside in their owner's storage.
//! The native layout pass separately checks concrete size and cleanup.

use crate::analysis::shape::LoanOriginSite;
use crate::analysis::{BaseState, ContextData, MayFact, MaySet, MustFact, PreparedBodyShape};
use crate::driver::CheckedProgram;
use crate::ids::{BodyId, LoanRoleId, LocalId, SlotId, TypeId};
use crate::mir::{BindingMutability, BodyKind, LocalRole, OperationKind, Projection, TypedBody};
use crate::types::{markers, RefMode, TypeInterner, TypeKind};
use std::collections::{BTreeMap, BTreeSet};

// Taking the address of a frame local can pin it across a suspension.
// Reborrowing through an incoming reference keeps the target outside the frame.
fn borrows_local(body: &TypedBody) -> bool {
    body.iter_blocks()
        .flat_map(|(_, block)| &block.operations)
        .any(|op| match op.kind {
            OperationKind::Borrow { source, .. } => !matches!(
                body.places[source].projections.first(),
                Some(Projection::Dereference)
            ),
            _ => false,
        })
}

/// A frame with no local borrows can keep its full dependency descriptor.
/// Otherwise the descriptor only visits the input prefix. Any saved pointer
/// to an input is reconstructed inside the step and never stored in the frame.
#[derive(Default)]
pub(super) struct Plan {
    pub input_count: Option<usize>,
    pub aliases: BTreeMap<LocalId, LocalId>,
}

/// A whole parameter has one stable position relative to the frame. A
/// projection can depend on an index or an allocation that has since changed.
fn input_borrow(
    body: &TypedBody,
    prepared: &PreparedBodyShape,
    may: &MaySet,
    loan: LoanRoleId,
    holder: SlotId,
) -> Option<(LocalId, LocalId)> {
    let shape = &prepared.shape;
    let LoanOriginSite::Borrow(point) = *shape.loan_origin_site(shape.loan_origin(loan)?)? else {
        return None;
    };
    let OperationKind::Borrow {
        source,
        mode: RefMode::Exclusive,
        destination,
    } = body.operation_at(point)?.kind
    else {
        return None;
    };
    let source = &body.places[source];
    let reference = &body.places[destination];
    let target = shape.direct_local_slot(source.base)?;
    if !source.is_direct() || !reference.is_direct() || !prepared.parameter_slots.contains(&target)
    {
        return None;
    }
    let saved = shape
        .direct_locals()
        .iter()
        .find_map(|(&local, &slot)| (slot == holder).then_some(local))?;
    let decl = &body.locals[saved];
    if decl.role != LocalRole::Binding
        || decl.binding_mutability != BindingMutability::Immutable
        || decl.ty != body.locals[reference.base].ty
    {
        return None;
    }
    // A direct reference can be reconstructed only if no other value
    // can hold its loan and no alternative loan can reach this binding.
    for &fact in may {
        let ambiguous = match fact {
            MayFact::HeldBy(id, slot, _) if id == loan => slot != holder,
            MayFact::HeldBy(_, slot, _) => slot == holder,
            MayFact::Targets(id, slot) if id == loan => slot != target,
            MayFact::Parent(child, parent) => child == loan || parent == loan,
            MayFact::Suspends(id, _) if id == loan => true,
            MayFact::NeedsAddress(id, storage) if id == loan => {
                !shape.footprint(target).contains(&storage)
            }
            _ => false,
        };
        if ambiguous {
            return None;
        }
    }
    may.contains(&MayFact::targets(loan, target))
        .then_some((saved, source.base))
}

/// Include the outgoing item in the escape check. The frame keeps only
/// input loans and immutable references to complete input slots.
fn suspension_aliases(
    body: &TypedBody,
    prepared: &PreparedBodyShape,
    yielded: Option<SlotId>,
    base: &BaseState,
) -> Option<BTreeMap<LocalId, LocalId>> {
    let BaseState::Reachable { may, must } = base else {
        return None;
    };
    let shape = &prepared.shape;
    let inputs = &prepared.parameter_slots;
    if yielded.is_some_and(|slot| inputs.contains(&slot))
        || !inputs
            .iter()
            .all(|&slot| must.contains(&MustFact::Full(slot)))
    {
        return None;
    }
    let mut aliases = BTreeMap::new();
    let mut internal = BTreeSet::new();
    for &fact in may {
        let MayFact::HeldBy(loan, slot, _) = fact else {
            continue;
        };
        if !shape.slot_footprints().contains_key(&slot) {
            continue;
        }
        let root = shape.field_base(slot).unwrap_or(slot);
        if Some(root) == yielded || inputs.contains(&root) {
            continue;
        }
        if !must.contains(&MustFact::Full(slot)) {
            return None;
        }
        let (local, input) = input_borrow(body, prepared, may, loan, slot)?;
        aliases.insert(local, input);
        internal.insert(loan);
    }

    let mut external = BTreeSet::new();
    for &fact in may {
        match fact {
            MayFact::Targets(loan, _) if internal.contains(&loan) => {}
            MayFact::Targets(loan, slot) if !shape.slot_footprints().contains_key(&slot) => {
                external.insert(loan);
            }
            MayFact::Targets(..)
            | MayFact::Depends(..)
            | MayFact::MayAlias(..)
            | MayFact::CapturedField(..) => return None,
            MayFact::Suspends(_, slot) if shape.slot_footprints().contains_key(&slot) => {
                return None;
            }
            MayFact::NeedsAddress(loan, role)
                if !internal.contains(&loan) && shape.storage_allocations().contains_key(&role) =>
            {
                return None
            }
            _ => {}
        }
    }
    for fact in may {
        if let MayFact::LiveLoan(loan) | MayFact::HeldBy(loan, ..) = fact {
            if !internal.contains(loan) && !external.contains(loan) {
                return None;
            }
        }
    }
    Some(aliases)
}

fn input_plan(
    checked: &CheckedProgram,
    body: &TypedBody,
    contexts: &[&ContextData],
) -> Option<Plan> {
    let prepared = checked.report.bodies_prepared.get(body.id)?;
    // Generic instantiation can add fields absent from the prepared shape.
    // Only a concrete body has a complete set of local storage roles here.
    if !prepared.generic_params.is_empty() || contexts.is_empty() {
        return None;
    }
    let inputs = body
        .iter_locals()
        .take_while(|(_, l)| l.role == LocalRole::Parameter)
        .count();
    if inputs != prepared.parameter_slots.len() {
        return None;
    }
    // Nested frames have their own storage roles and suspension states.
    // Limit this proof to data and references in the current frame.
    let defs = &checked.program.definitions;
    let types = &checked.program.types;
    if !body.iter_locals().all(|(_, l)| {
        markers::plain_data(defs, types, l.ty) || markers::only_holds_loans(defs, types, l.ty)
    }) {
        return None;
    }
    let mut aliases = None;
    for context in contexts {
        if context.bad || context.has_opaque_entry || context.suspensions.is_empty() {
            return None;
        }
        for exit in context.suspensions.values() {
            if exit.state.is_unreachable() {
                return None;
            }
            for (_, base) in exit.state.iter() {
                let current = suspension_aliases(body, prepared, exit.yielded_slot, base)?;
                match &aliases {
                    None => aliases = Some(current),
                    Some(previous) if *previous != current => return None,
                    Some(_) => {}
                }
            }
        }
    }
    Some(Plan {
        input_count: Some(inputs),
        aliases: aliases?,
    })
}

// A nested frame qualifies only once its own body qualifies. Recursive
// frames therefore keep the handle ABI.
pub(super) fn plans(
    checked: &CheckedProgram,
    bodies: &BTreeMap<BodyId, &TypedBody>,
    contexts: &BTreeMap<BodyId, Vec<&ContextData>>,
) -> BTreeMap<BodyId, Plan> {
    fn movable(types: &TypeInterner, ty: TypeId, known: &BTreeMap<BodyId, Plan>) -> bool {
        match types.resolve(ty) {
            TypeKind::Bool
            | TypeKind::Integer(_)
            | TypeKind::Float(_)
            | TypeKind::Void
            | TypeKind::Never
            | TypeKind::Reference { .. } => true,
            TypeKind::Tuple(fields) => fields.iter().all(|&ty| movable(types, ty, known)),
            TypeKind::GeneratorFrame { body, .. } => known.contains_key(body),
            _ => false,
        }
    }
    let types = &checked.program.types;
    let mut pending = Vec::new();
    let mut known = BTreeMap::new();
    for &body in bodies.values().filter(|b| b.kind == BodyKind::Generator) {
        if !borrows_local(body) {
            pending.push(body);
        } else if let Some(roots) = contexts
            .get(&body.id)
            .and_then(|entries| input_plan(checked, body, entries))
        {
            known.insert(body.id, roots);
        }
    }
    loop {
        let old = known.len();
        pending.retain(|b| {
            if b.iter_locals().all(|(_, l)| movable(types, l.ty, &known)) {
                known.insert(b.id, Plan::default());
                false
            } else {
                true
            }
        });
        if known.len() == old {
            return known;
        }
    }
}
