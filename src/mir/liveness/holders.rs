//! Select locals whose only cleanup effect is to release loans. Follow the
//! addresses of those locals through other values before ending them early.

use std::collections::{BTreeMap, BTreeSet};

use super::Places;
use crate::ids::{LocalId, PlaceId};
use crate::mir::saved_place::borrowed_locals;
use crate::mir::{
    BodyKind, CallTarget, LocalRole, OperationKind, Place, Projection, TerminatorKind, TypedBody,
};
use crate::support::Arena;
use crate::types::markers::{non_retaining_input, only_holds_loans, plain_data};
use crate::types::{BuiltinType, Definitions, InternalType, TypeInterner, TypeKind};

type Locals = BTreeSet<LocalId>;

pub(super) struct Holders {
    pub(super) roots: BTreeMap<LocalId, PlaceId>,
    /// Each inline reference field has its own lifetime until a whole-value use.
    pub(super) fields: BTreeMap<LocalId, BTreeMap<Projection, PlaceId>>,
    /// Inline storage kept live by each possible alias of its address.
    pub(super) lenders: BTreeMap<LocalId, Locals>,
    /// A call consumes the argument temporary. Keep its lending view until
    /// the call can transfer authority and any disjointness facts.
    pub(super) arguments: BTreeMap<LocalId, LocalId>,
    /// A callable's hidden borrow ends in the continuation. The callable has
    /// to remain in place until the hidden argument has been released.
    pub(super) environments: BTreeMap<LocalId, LocalId>,
}

impl Holders {
    pub(super) fn new(body: &mut TypedBody, defs: &Definitions, types: &TypeInterner) -> Self {
        let mut roots: BTreeMap<_, _> = body
            .iter_places()
            .filter_map(|(id, p)| p.is_direct().then_some((p.base, id)))
            .collect();
        roots.retain(|&id, _| {
            body.local(id).is_some_and(|decl| {
                // A mutable parameter can be rebound to a local. A generator
                // parameter can otherwise keep the caller borrowed across a yield.
                let local = matches!(decl.role, LocalRole::Binding | LocalRole::Temporary)
                    || (decl.role == LocalRole::Parameter
                        && (decl.binding_mutability.is_mutable()
                            || body.kind == BodyKind::Generator));
                local && only_holds_loans(defs, types, decl.ty)
            })
        });
        let mut holders = Self {
            roots,
            fields: BTreeMap::new(),
            arguments: BTreeMap::new(),
            environments: BTreeMap::new(),
            lenders: BTreeMap::new(),
        };
        let mut exposed = Locals::new();
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                let OperationKind::Borrow {
                    source,
                    destination,
                    ..
                } = op.kind
                else {
                    continue;
                };
                let place = &body.places[source];
                if !holders.roots.contains_key(&place.base) {
                    continue;
                }
                let dest = &body.places[destination];
                if !dest.is_direct() {
                    holders.roots.remove(&place.base);
                    continue;
                }
                let ty = |local| types.get(body.locals[local].ty);
                if matches!(
                    ty(dest.base),
                    Some(TypeKind::Internal(InternalType::CallableEnvironment))
                ) {
                    holders.environments.insert(dest.base, place.base);
                    if let TerminatorKind::Call { destination, .. } = block.terminator.kind {
                        let result = body.places[destination].base;
                        if !plain_data(defs, types, body.locals[result].ty) {
                            exposed.insert(place.base);
                        }
                    }
                } else if place.projections.contains(&Projection::Dereference)
                    || (!place.is_direct()
                        && matches!(ty(place.base), Some(TypeKind::Reference { .. })))
                {
                    // A reborrow needs the referent, not the descriptor's address.
                    holders.arguments.insert(dest.base, place.base);
                } else {
                    exposed.insert(place.base);
                }
            }
        }
        holders.index_fields(body, defs, types, &exposed);
        if !exposed.is_empty() {
            holders.trace_aliases(body, defs, types, exposed);
        }
        holders
    }

    /// Only an unaliased binding supports independent inline cleanup.
    /// Use the declared layout so a never-read field also has a drop place.
    fn index_fields(
        &mut self,
        body: &mut TypedBody,
        defs: &Definitions,
        types: &TypeInterner,
        exposed: &Locals,
    ) {
        let existing: BTreeMap<_, _> = body
            .iter_places()
            .filter(|(_, p)| p.projections.len() == 1 && self.roots.contains_key(&p.base))
            .map(|(id, p)| (p.clone(), id))
            .collect();
        for &base in self.roots.keys() {
            let decl = &body.locals[base];
            if decl.role != LocalRole::Binding
                || decl.binding_mutability.is_mutable()
                || exposed.contains(&base)
            {
                continue;
            }
            let mut field = |step: Projection, ty| {
                if !matches!(types.get(ty), Some(TypeKind::Reference { .. })) {
                    return;
                }
                let place = Place::new(base, vec![step.clone()]);
                // If no new place can be allocated, retain whole-value cleanup.
                if let Some(id) = existing
                    .get(&place)
                    .copied()
                    .or_else(|| body.places.alloc(place).ok())
                {
                    self.fields.entry(base).or_default().insert(step, id);
                }
            };
            match types.get(decl.ty) {
                Some(TypeKind::Tuple(items)) => {
                    for (i, &ty) in items.iter().enumerate() {
                        field(Projection::TupleField(i as u32), ty);
                    }
                }
                Some(TypeKind::Nominal { definition, .. }) => {
                    if let Some(fields) = defs.type_def(*definition).and_then(|def| def.fields()) {
                        for item in fields {
                            field(Projection::Field(item.id), item.ty);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Keep a descriptor alive through uses of its address. If the address
    /// escapes the known local holders, retain lexical cleanup instead.
    fn trace_aliases(
        &mut self,
        body: &TypedBody,
        defs: &Definitions,
        types: &TypeInterner,
        exposed: Locals,
    ) {
        let aliases = borrowed_locals(body, types, &exposed);
        let task = |id: LocalId| {
            matches!(types.get(body.locals[id].ty), Some(TypeKind::Nominal { definition, .. })
                if defs.type_def(*definition).and_then(|d| d.builtin()) == Some(BuiltinType::Task))
        };
        let mut escaping = Locals::new();
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                match op.kind {
                    OperationKind::Move {
                        source,
                        destination,
                    }
                    | OperationKind::Copy {
                        source,
                        destination,
                    }
                    | OperationKind::Borrow {
                        source,
                        destination,
                        ..
                    } if !body.places[destination].is_direct() => {
                        escaping.insert(body.places[source].base);
                    }
                    OperationKind::Construct {
                        destination,
                        ref fields,
                        ..
                    } if !body.places[destination].is_direct() => {
                        escaping.extend(fields.iter().filter_map(|arg| arg.as_local()));
                    }
                    _ => {}
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call {
                    target,
                    arguments,
                    destination,
                    ..
                } => {
                    // A spawn transfers the closure's addresses to the handle.
                    // A join (including a single-argument helper) with a plain
                    // result consumes the handle without forwarding an address.
                    // Keep the slot live through both calls via `lenders`.
                    if let [arg] = arguments.as_slice() {
                        if let Some(id) = arg.operand.as_local() {
                            let result = &body.places[*destination];
                            if result.is_direct()
                                && (matches!(target, CallTarget::Spawn)
                                    || (matches!(target, CallTarget::Join | CallTarget::Direct(_))
                                        && task(id)
                                        && plain_data(defs, types, body.locals[result.base].ty)))
                            {
                                continue;
                            }
                        }
                    }
                    // An opaque or writable argument can retain an address
                    // outside the result computed by the alias analysis.
                    let inputs = arguments.iter().filter_map(|arg| arg.operand.as_local());
                    let non_retaining = inputs.clone().all(|id| {
                        self.environments.contains_key(&id)
                            || non_retaining_input(defs, types, body.locals[id].ty)
                    });
                    if !non_retaining
                        || !matches!(target, CallTarget::Direct(_) | CallTarget::Callable(_))
                    {
                        escaping.extend(inputs);
                    } else if let CallTarget::Callable(place) = target {
                        // A closure can save arguments in its captures.
                        escaping.insert(body.places[*place].base);
                        escaping.extend(inputs.filter(|id| !self.environments.contains_key(id)));
                    }
                }
                TerminatorKind::Suspend { yielded, .. } => escaping.extend(yielded.as_local()),
                _ => {}
            }
        }

        let mut pinned = Locals::new();
        let mut budget = 8192;
        for (&holder, direct) in &aliases {
            let mut pending: Vec<_> = direct.iter().copied().collect();
            let mut lenders = Locals::new();
            while let Some(id) = pending.pop() {
                if !lenders.insert(id) {
                    continue;
                }
                if budget == 0 {
                    self.roots.retain(|id, _| !exposed.contains(id));
                    self.lenders.clear();
                    return;
                }
                budget -= 1;
                if let Some(parents) = aliases.get(&id) {
                    pending.extend(parents);
                }
            }
            if escaping.contains(&holder)
                || lenders.contains(&holder)
                || (!self.roots.contains_key(&holder)
                    && !self.environments.contains_key(&holder)
                    && !task(holder))
            {
                pinned.extend(lenders);
            } else {
                self.lenders.insert(holder, lenders);
            }
        }
        self.roots.retain(|id, _| !pinned.contains(id));
    }

    /// An alias depends on its lender and all the lender's dependencies.
    /// Release the deepest aliases first, then use reverse declaration order.
    pub(super) fn drop_order(
        &self,
        places: &Arena<PlaceId, Place>,
        holders: Places,
    ) -> impl Iterator<Item = PlaceId> {
        let mut order: Vec<_> = holders
            .iter()
            .copied()
            .filter(|&id| {
                let place = &places[id];
                place.is_direct() || !holders.contains(&self.roots[&place.base])
            })
            .collect();
        order.sort_unstable_by_key(|&id| {
            let base = places[id].base;
            (self.lenders.get(&base).map_or(0, Locals::len), base, id)
        });
        order.into_iter().rev()
    }
}
