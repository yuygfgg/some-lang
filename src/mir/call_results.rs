//! Expand a projected result into the same checked assignment as source lowering.
//! Calls transport a result package through a local. Field initialization,
//! overwrites, loan transfer and ancestor fullness belong to Drop and Move.

use super::*;
use crate::analysis::prepare::resolve_place_value_type;
use crate::diagnostic::{
    CapabilityCode, CheckOutcome, Diagnostic, DiagnosticCode, Requirement, ResourceLimitCode,
    TypeCode,
};
use crate::ids::{BlockId, IdOverflow, PlaceId};
use crate::types::{Definitions, TypeInterner, TypeSubstitution};

fn projected_calls(body: &TypedBody) -> impl Iterator<Item = (BlockId, PlaceId)> + '_ {
    body.iter_blocks().filter_map(|(id, block)| {
        let TerminatorKind::Call { destination, .. } = block.terminator.kind else {
            return None;
        };
        body.place(destination)
            .filter(|p| !p.is_direct())
            .map(|_| (id, destination))
    })
}

pub(crate) fn has_projected_calls(bodies: &[TypedBody]) -> bool {
    bodies.iter().any(|b| projected_calls(b).next().is_some())
}

pub(crate) fn expand_projected_calls(
    bodies: &mut [TypedBody],
    definitions: &Definitions,
    types: &mut TypeInterner,
    signatures: &SignatureTable,
    frames: &mut FrameLayouts,
    cleanup_sets: &mut CleanupSetTable,
    constants: &ConstantPool,
) -> Result<(), Vec<Diagnostic>> {
    let mut saved = Vec::new();
    let body_signatures: BTreeMap<_, _> = bodies.iter().map(|b| (b.id, b.signature)).collect();
    for body in bodies.iter_mut() {
        for (block, destination) in projected_calls(body).collect::<Vec<_>>() {
            let term = &body.blocks[block].terminator;
            let source = term.source;
            let TerminatorKind::Call {
                target,
                type_arguments,
                arguments,
                continuation,
                ..
            } = &term.kind
            else {
                unreachable!()
            };
            let place = &body.places[destination];
            let decl = &body.locals[place.base];
            let reject = |message| {
                vec![Diagnostic::new(
                    DiagnosticCode::Capability(CapabilityCode::InvalidTransfer),
                    message,
                    source.primary,
                )
                .with_evidence(Requirement::Transfer, CheckOutcome::Unsupported)]
            };
            // These offsets are stable within owned inline storage. Dynamic addresses
            // and reference authority require the explicit source assignment lowering.
            if !decl.binding_mutability.is_mutable()
                || !matches!(decl.role, LocalRole::Binding | LocalRole::Parameter)
                || !place
                    .projections
                    .iter()
                    .all(|p| matches!(p, Projection::Field(_) | Projection::TupleField(_)))
                || arguments
                    .iter()
                    .any(|a| a.operand.as_local() == Some(place.base))
            {
                return Err(reject(
                    "call result needs a separate local before assignment to this place",
                ));
            }
            let signature = match target {
                CallTarget::Intrinsic(id) => definitions.intrinsic(*id).map(|i| {
                    (
                        i.generic_ids(),
                        i.params.iter().map(|p| p.ty).collect::<Vec<_>>(),
                        i.result,
                    )
                }),
                CallTarget::Direct(id) => body_signatures
                    .get(id)
                    .and_then(|id| signatures.get(*id))
                    .map(|s| {
                        (
                            s.generic_params.clone(),
                            s.parameters.iter().map(|p| p.passing_type).collect(),
                            s.result,
                        )
                    }),
                _ => None,
            };
            let Some((parameters, inputs, result)) = signature else {
                return Err(reject("this call target requires a local result carrier"));
            };
            if type_arguments.iter().any(|ty| types.get(*ty).is_none()) {
                return Err(vec![Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "unknown type argument at call",
                    source.primary,
                )]);
            }
            let ty = resolve_place_value_type(types, definitions, body, place);
            let bindings = TypeSubstitution::from_pairs(
                parameters
                    .iter()
                    .copied()
                    .zip(type_arguments.iter().copied()),
            );
            let input_types_match = inputs.len() == arguments.len()
                && inputs
                    .into_iter()
                    .zip(arguments)
                    .all(|(expected, argument)| {
                        let actual = match argument.operand {
                            Operand::Constant(id) => {
                                constants.get(id).and_then(|c| c.type_id(types))
                            }
                            Operand::Local(id) => body.local_type(id).copied(),
                        };
                        Some(types.substitute(expected, &bindings)) == actual
                    });
            let result = types.substitute(result, &bindings);
            if parameters.len() != type_arguments.len() || !input_types_match || Some(result) != ty
            {
                return Err(vec![Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "call signature does not match the operands and projected result",
                    source.primary,
                )]);
            }

            let next = *continuation;
            let scope = decl.scope;
            let limit = |error: IdOverflow| {
                vec![Diagnostic::new(
                    DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                    error.to_string(),
                    source.primary,
                )]
            };
            let local = body
                .locals
                .alloc(LocalDecl::new(
                    result,
                    source,
                    scope,
                    LocalRole::Temporary,
                    BindingMutability::Mutable,
                ))
                .map_err(limit)?;
            let carrier = body.places.alloc(Place::direct(local)).map_err(limit)?;
            cleanup_sets.add_scoped_root(body.id, scope, carrier);
            if let Some(frame) = frames.get_mut(&body.id) {
                frame.slots.push(FrameSlot::new(local, result));
            }
            let store = BasicBlock {
                operations: vec![
                    Operation::new(
                        source,
                        OperationKind::Drop {
                            target: destination,
                            reason: CleanupReason::AssignmentOverwrite,
                        },
                    ),
                    Operation::new(
                        source,
                        OperationKind::Move {
                            source: carrier,
                            destination,
                        },
                    ),
                    Operation::new(source, OperationKind::StorageDead(local)),
                ],
                terminator: Terminator::new(source, TerminatorKind::Goto(next)),
            };
            let edge = body.blocks.alloc(store).map_err(limit)?;
            let call = &mut body.blocks[block];
            call.operations.push(Operation::new(
                source,
                OperationKind::CheckPlace(destination),
            ));
            call.operations
                .push(Operation::new(source, OperationKind::StorageLive(local)));
            let TerminatorKind::Call {
                destination: dst,
                continuation,
                ..
            } = &mut call.terminator.kind
            else {
                unreachable!()
            };
            *dst = carrier;
            *continuation = edge;
            saved.push(SavedAssignment {
                body: body.id,
                place: destination,
                lhs: None,
                rhs: source.primary,
                rhs_entry: block,
                rhs_exit: edge,
            });
        }
    }
    let diagnostics = super::saved_place::check(&saved, bodies, definitions, types);
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
