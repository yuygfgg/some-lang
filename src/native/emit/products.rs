//! Replace unaddressed local products with their scalar fields before LLVM lowering.
use super::Result;
use crate::driver::CompiledProgram;
use crate::ids::{BodyId, LocalId, PlaceId, TypeId};
use crate::mir::*;
use crate::types::TypeKind;
use std::collections::BTreeMap;

type Shape = Vec<(Projection, TypeId)>;

pub(super) struct Product {
    pub ty: TypeId,
    pub fields: Vec<LocalId>,
}

pub(super) struct Lowered {
    pub body: TypedBody,
    pub products: BTreeMap<LocalId, Product>,
}

fn shape(program: &CompiledProgram, ty: TypeId) -> Option<Shape> {
    let fields: Shape = match program.types.resolve(ty) {
        TypeKind::Tuple(items) => items
            .iter()
            .enumerate()
            .map(|(i, &ty)| (Projection::TupleField(i as u32), ty))
            .collect(),
        TypeKind::Nominal {
            definition,
            arguments,
        } if arguments.is_empty() && program.definitions.destructor(*definition).is_none() => {
            program
                .definitions
                .type_def(*definition)?
                .fields()?
                .iter()
                .map(|f| (Projection::Field(f.id), f.ty))
                .collect()
        }
        _ => return None,
    };
    (!fields.is_empty()
        && fields.iter().all(|(_, ty)| {
            matches!(
                program.types.resolve(*ty),
                TypeKind::Integer(_) | TypeKind::Float(_) | TypeKind::Bool
            )
        }))
    .then_some(fields)
}

/// Whole-local transfers must use the same representation on both sides.
fn eligible<'a>(
    b: &TypedBody,
    shapes: &'a BTreeMap<TypeId, Shape>,
    scalar_abi: bool,
    scalar_call: impl Fn(BodyId) -> bool,
) -> BTreeMap<LocalId, &'a Shape> {
    let mut locals: BTreeMap<_, _> = b
        .iter_locals()
        .filter_map(|(id, d)| {
            shapes
                .get(&d.ty)
                .filter(|_| {
                    scalar_abi || matches!(d.role, LocalRole::Binding | LocalRole::Temporary)
                })
                .map(|shape| (id, shape))
        })
        .collect();
    if locals.is_empty() {
        return locals;
    }
    let mut transfers: BTreeMap<LocalId, Vec<LocalId>> = BTreeMap::new();
    let mut connect = |left: LocalId, right: LocalId| {
        if shapes.contains_key(&b.locals[left].ty) && left != right {
            transfers.entry(left).or_default().push(right);
            transfers.entry(right).or_default().push(left);
        }
    };
    let mut exclude = |id: LocalId| {
        locals.remove(&id);
    };
    for (_, p) in b.iter_places() {
        if !p.is_direct()
            && shapes.get(&b.locals[p.base].ty).is_some_and(|s| {
                !s.iter()
                    .any(|(step, _)| p.projections.as_slice() == std::slice::from_ref(step))
            })
        {
            exclude(p.base);
        }
    }
    for (_, block) in b.iter_blocks() {
        for op in &block.operations {
            use OperationKind::*;
            match &op.kind {
                Store {
                    destination,
                    incoming: Operand::Local(src),
                } if b.locals[*destination].ty == b.locals[*src].ty => {
                    connect(*destination, *src);
                    continue;
                }
                Copy {
                    source,
                    destination,
                }
                | Move {
                    source,
                    destination,
                } if b.places[*source].is_direct()
                    && b.places[*destination].is_direct()
                    && b.locals[b.places[*source].base].ty
                        == b.locals[b.places[*destination].base].ty =>
                {
                    connect(b.places[*source].base, b.places[*destination].base);
                    continue;
                }
                Drop { .. } | CheckPlace(_) => continue,
                Borrow { source, .. } => exclude(b.places[*source].base),
                Store { destination, .. } => exclude(*destination),
                _ => {}
            }
            visit_operands(&op.kind, &mut |arg| {
                if let Operand::Local(l) = arg {
                    exclude(*l)
                }
            });
            if !matches!(
                op.kind,
                Construct {
                    kind: AggregateKind::Record(_) | AggregateKind::Tuple(_),
                    ..
                }
            ) {
                visit_places(&op.kind, &mut |id| {
                    if b.places[id].is_direct() {
                        exclude(b.places[id].base)
                    }
                });
            }
        }
        if let TerminatorKind::Call {
            target: CallTarget::Direct(callee),
            ref type_arguments,
            ..
        } = block.terminator.kind
        {
            if type_arguments.is_empty() && scalar_call(callee) {
                continue;
            }
        }
        visit_terminator_operands(&block.terminator.kind, &mut |arg| {
            if let Operand::Local(l) = arg {
                exclude(*l)
            }
        });
        visit_terminator_places(&block.terminator.kind, &mut |id| {
            if b.places[id].is_direct() {
                exclude(b.places[id].base)
            }
        });
    }
    // Propagate each escape only through the affected copies and moves.
    let mut excluded: Vec<_> = transfers
        .keys()
        .filter(|id| !locals.contains_key(id))
        .copied()
        .collect();
    while let Some(id) = excluded.pop() {
        for other in transfers.remove(&id).into_iter().flatten() {
            if locals.remove(&other).is_some() {
                excluded.push(other);
            }
        }
    }
    locals
}

pub(super) fn replace(
    program: &CompiledProgram,
    body: &TypedBody,
    scalar_abi: bool,
    scalar_call: impl Fn(BodyId) -> bool,
) -> Result<Option<Lowered>> {
    if body.kind != BodyKind::Function {
        return Ok(None);
    }
    let shapes = body
        .iter_locals()
        .map(|(_, d)| d.ty)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .filter_map(|ty| shape(program, ty).map(|shape| (ty, shape)))
        .collect();
    let eligible = eligible(body, &shapes, scalar_abi, scalar_call);
    if eligible.is_empty() {
        return Ok(None);
    }
    let mut result = body.clone();
    let mut fields = BTreeMap::<LocalId, Vec<(LocalId, PlaceId)>>::new();
    for (id, d) in body.iter_locals() {
        let Some(shape) = eligible.get(&id) else {
            continue;
        };
        let mut entries = Vec::new();
        for (i, (_, ty)) in shape.iter().enumerate() {
            // The original local and its cleanup root become the first scalar.
            // Every field is trivially destructible and has no address aliases.
            let l = if i == 0 {
                result.locals[id].ty = *ty;
                id
            } else {
                result
                    .locals
                    .alloc(LocalDecl {
                        ty: *ty,
                        role: LocalRole::Temporary,
                        ..d.clone()
                    })
                    .map_err(|e| e.to_string())?
            };
            let p = result
                .places
                .alloc(Place::direct(l))
                .map_err(|e| e.to_string())?;
            entries.push((l, p));
        }
        fields.insert(id, entries);
    }
    for (id, p) in body.iter_places() {
        if let (Some(entries), [step]) = (fields.get(&p.base), p.projections.as_slice()) {
            let i = eligible[&p.base]
                .iter()
                .position(|(s, _)| s == step)
                .expect("checked product field");
            result.places[id] = Place::direct(entries[i].0);
        }
    }
    let whole = |p: PlaceId| {
        body.places[p]
            .is_direct()
            .then(|| fields.get(&body.places[p].base))
            .flatten()
    };
    for (id, b) in body.iter_blocks() {
        let ops = &mut result.blocks[id].operations;
        ops.clear();
        for op in &b.operations {
            use OperationKind::*;
            let mut push = |kind| ops.push(Operation::new(op.source, kind));
            match &op.kind {
                Construct {
                    fields: args,
                    destination,
                    ..
                } if whole(*destination).is_some() => {
                    for (&(dst, _), &incoming) in whole(*destination).unwrap().iter().zip(args) {
                        push(Store {
                            destination: dst,
                            incoming,
                        });
                    }
                }
                Store {
                    destination,
                    incoming: Operand::Local(src),
                } if fields.contains_key(destination) => {
                    for (&(dst, _), &(src, _)) in fields[destination].iter().zip(&fields[src]) {
                        push(Store {
                            destination: dst,
                            incoming: Operand::Local(src),
                        });
                    }
                }
                Copy {
                    source,
                    destination,
                }
                | Move {
                    source,
                    destination,
                } if whole(*source).is_some() => {
                    for (&(_, source), &(_, destination)) in whole(*source)
                        .unwrap()
                        .iter()
                        .zip(whole(*destination).unwrap())
                    {
                        push(if matches!(op.kind, Copy { .. }) {
                            Copy {
                                source,
                                destination,
                            }
                        } else {
                            Move {
                                source,
                                destination,
                            }
                        });
                    }
                }
                _ => ops.push(op.clone()),
            }
        }
    }
    let products = fields
        .into_iter()
        .map(|(id, entries)| {
            (
                id,
                Product {
                    ty: body.locals[id].ty,
                    fields: entries.into_iter().map(|(local, _)| local).collect(),
                },
            )
        })
        .collect();
    Ok(Some(Lowered {
        body: result,
        products,
    }))
}
