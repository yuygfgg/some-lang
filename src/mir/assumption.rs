//! Structural and type checks shared by finalization and MIR verification.
//! Live grants and the presence of a selected value belong to capability analysis.

use std::collections::BTreeSet;

use crate::frontend::assumption::AssumptionAccess;
use crate::frontend::ast::UnaryOp;
use crate::frontend::parser::{parse_fragment, Category, FragmentSyntax};
use crate::ids::{FileId, LocalId, PlaceId, Span, TypeId};
use crate::support::Arena;
use crate::types::{BuiltinType, Definitions, RefMode, TypeInterner, TypeKind};

use super::{Assumption, AssumptionKind, LocalDecl, LocalRole, OperationKind, Place, Projection};

impl AssumptionKind {
    /// A synthesized Copy can carry the span of an entire compound assignment.
    /// Offer a wrapper only for an expression that spells the actual operation.
    pub(crate) fn accepts_source(self, text: &str, operation: &OperationKind) -> bool {
        let Ok(FragmentSyntax::Expr(expr)) = parse_fragment(FileId::INVALID, text, Category::Expr)
        else {
            return false;
        };
        match (self.access(&expr), operation) {
            (Some(AssumptionAccess::Copy(_)), OperationKind::Copy { .. })
            | (Some(AssumptionAccess::Move(_)), OperationKind::Move { .. }) => true,
            (Some(AssumptionAccess::Borrow(unary)), OperationKind::Borrow { mode, .. }) => {
                matches!(
                    (unary.op, mode),
                    (UnaryOp::Ref, RefMode::Shared) | (UnaryOp::RefMut, RefMode::Exclusive)
                )
            }
            _ => false,
        }
    }
}

impl Assumption {
    /// Validate the complete set before attaching any claim to the access.
    pub(crate) fn validate_all(
        claims: &[Self],
        operation: &OperationKind,
        locals: &Arena<LocalId, LocalDecl<TypeId>>,
        places: &Arena<PlaceId, Place>,
        types: Option<&TypeInterner>,
        definitions: Option<&Definitions>,
    ) -> Result<(), (Span, &'static str)> {
        for (index, claim) in claims.iter().enumerate() {
            for prior in &claims[..index] {
                claim
                    .kind
                    .compatible_with(prior.kind)
                    .map_err(|e| (claim.span, e))?;
            }
            claim
                .validate(operation, locals, places, types, definitions)
                .map_err(|e| (claim.span, e))?;
        }
        Ok(())
    }

    pub(crate) fn validate(
        &self,
        operation: &OperationKind,
        locals: &Arena<LocalId, LocalDecl<TypeId>>,
        places: &Arena<PlaceId, Place>,
        types: Option<&TypeInterner>,
        definitions: Option<&Definitions>,
    ) -> Result<(), &'static str> {
        let (source, borrow) = match operation {
            OperationKind::Borrow { source, .. } => (*source, true),
            OperationKind::Copy {
                source,
                destination,
            }
            | OperationKind::Move {
                source,
                destination,
            } if self.kind != AssumptionKind::Target => {
                if !places.get(*destination).is_some_and(|p| {
                    p.is_direct()
                        && locals
                            .get(p.base)
                            .is_some_and(|d| d.role == LocalRole::Temporary)
                }) {
                    return Err("an assumed read must produce its own temporary");
                }
                (*source, false)
            }
            _ => {
                return Err("an assumption must be attached to the matching borrow, copy, or move")
            }
        };
        let local = |id| {
            locals
                .get(id)
                .filter(|d| matches!(d.role, LocalRole::Parameter | LocalRole::Binding))
        };
        let place = places
            .get(source)
            .ok_or("the assumed access has no source place")?;
        let base = local(place.base)
            .ok_or("an assumed access must select from a local binding or parameter")?;
        match place.sequence_selection() {
            Some(Projection::Index(_)) => {}
            Some(Projection::Subslice { .. })
                if borrow && self.kind != AssumptionKind::Initialized => {}
            _ => return Err("an assumed access must select directly from an array or slice"),
        }
        let indirect = matches!(place.projections.first(), Some(Projection::Dereference));
        match self.kind {
            AssumptionKind::Disjoint => {
                if self.anchors.is_empty() {
                    return Err("`assume_disjoint` requires at least one binding");
                }
                let mut seen = BTreeSet::new();
                for &id in &self.anchors {
                    let anchor =
                        local(id).ok_or("an assumption must name a local binding or parameter")?;
                    if !seen.insert(id) {
                        return Err("an assumption cannot name the same binding twice");
                    }
                    if types.is_some_and(|t| {
                        !matches!(t.get(anchor.ty), Some(TypeKind::Reference { .. }))
                    }) {
                        return Err("each named binding in `assume_disjoint` must be a reference");
                    }
                }
            }
            AssumptionKind::Target => {
                let [owner] = self.anchors.as_ref() else {
                    return Err("`assume_target` requires exactly one owner");
                };
                if local(*owner).is_none() {
                    return Err("`assume_target` must name a local binding or parameter");
                }
            }
            AssumptionKind::Initialized => {
                if !self.anchors.is_empty() {
                    return Err("`assume_initialized` takes only the access itself");
                }
                if indirect {
                    return Err("`assume_initialized` requires an element of an owned array");
                }
            }
        }
        let Some(types) = types else { return Ok(()) };
        let array_element = |ty| match types.get(ty) {
            Some(TypeKind::Nominal {
                definition,
                arguments,
            }) if definitions.is_none_or(|defs| {
                defs.type_def(*definition).and_then(|d| d.builtin()) == Some(BuiltinType::Array)
            }) =>
            {
                arguments.first().copied()
            }
            _ => None,
        };
        let sequence = if indirect {
            let Some(TypeKind::Reference { target, .. }) = types.get(base.ty) else {
                return Err("an assumed access cannot select through this dereference");
            };
            *target
        } else {
            base.ty
        };
        match self.kind {
            AssumptionKind::Target => {
                let owner = array_element(locals[self.anchors[0]].ty)
                    .ok_or("the first argument of `assume_target` must own an Array")?;
                let Some(TypeKind::Slice { element }) = types.get(sequence) else {
                    return Err("`assume_target` requires a borrow through a slice");
                };
                if owner != *element {
                    return Err("`assume_target` requires matching array and slice element types");
                }
                if !matches!(
                    types.get(owner),
                    Some(TypeKind::Bool | TypeKind::Integer(_) | TypeKind::Float(_))
                ) {
                    return Err(
                        "`assume_target` requires a Boolean, integer, or floating-point element",
                    );
                }
            }
            AssumptionKind::Disjoint | AssumptionKind::Initialized => {
                if self.kind == AssumptionKind::Disjoint
                    && matches!(types.get(sequence), Some(TypeKind::Slice { .. }))
                {
                    return Ok(());
                }
                if !matches!(types.get(sequence), Some(TypeKind::InlineArray { .. }))
                    && array_element(sequence).is_none()
                {
                    return Err("an assumed access requires an array or slice");
                }
            }
        }
        Ok(())
    }
}
