//! Resolve receiver-call syntax before checking the resulting ordinary call.
use super::registry::{match_type, overlapping, Bindings, Registry};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::*;
use std::collections::BTreeMap;

pub(super) struct SelectorCall {
    pub(super) name: String,
    pub(super) parameter: usize,
    pub(super) borrow: Option<bool>,
}

#[derive(Clone, Copy)]
pub(super) enum Receiver<'a> {
    Known(&'a Type),
    OpenEnum(&'a EnumDef),
    OpenRecord(&'a StructDef),
}

impl Receiver<'_> {
    // A bare parameter can become a function when the producer's arguments
    // determine the record type. Wait for that type before choosing a selector.
    pub(super) fn has_generic_field(self, field: &FieldName) -> bool {
        let (Self::OpenRecord(record), FieldName::Named { name, .. }) = (self, field) else {
            return false;
        };
        let parameter = record
            .fields
            .iter()
            .find(|f| f.name == *name)
            .and_then(|f| super::registry::bare_name(&f.ty));
        parameter
            .is_some_and(|var| GenericParam::with_hidden(&record.generics).any(|p| p.name == var))
    }
}

pub(super) fn resolve<'a>(
    field: &FieldExpr,
    receiver: Receiver<'_>,
    has_callable_field: bool,
    functions: impl Iterator<Item = &'a FnDef>,
    registry: &Registry,
) -> Result<Option<SelectorCall>, Diagnostic> {
    let FieldName::Named { name, span } = &field.field else {
        return Ok(None);
    };
    let callable = match &receiver {
        Receiver::OpenRecord(record) => record
            .fields
            .iter()
            .any(|f| f.name == *name && matches!(f.ty.kind, TypeKind::Function { .. })),
        _ => has_callable_field,
    };
    if callable && field.qualifier.is_empty() {
        return Ok(None);
    }
    if !field.qualifier.is_empty() && field.candidates.is_none() {
        return Err(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::UnknownName),
            "a qualified selector requires an imported module",
            *span,
        ));
    }
    let open;
    let (actual, params) = match receiver {
        Receiver::Known(ty) => (ty, &[][..]),
        Receiver::OpenEnum(EnumDef { name, generics, .. })
        | Receiver::OpenRecord(StructDef { name, generics, .. }) => {
            let args = generics
                .iter()
                .map(|p| super::named(&p.name, vec![], p.span))
                .collect();
            open = super::named(name, args, field.span);
            (&open, generics.as_slice())
        }
    };
    let mut matches = Vec::new();
    let mut visible = false;
    for function in functions {
        let Some(selector) = &function.selector else {
            continue;
        };
        if selector.operator.is_some()
            || selector.name != *name
            || field
                .candidates
                .as_ref()
                .is_some_and(|names| !names.contains(&function.name))
        {
            continue;
        }
        visible = true;
        let parameter = &function.params[selector.parameter].ty;
        let accepts = |p| {
            if params.is_empty() {
                match_type(
                    p,
                    actual,
                    &super::param_names(function),
                    &mut Bindings::new(),
                )
            } else {
                overlapping(p, &function.generics, actual, params)
            }
        };
        // A dynamic call passes the view itself to the selected operation.
        // Its adapter borrows the concrete receiver at the required mutability.
        let dynamic_receiver = selector.parameter == 0
            && matches!(&actual.kind, TypeKind::Reference { target, .. } if matches!(target.kind, TypeKind::Dyn(_)))
            && registry.operation(&function.name).is_some();
        let borrow = if dynamic_receiver || accepts(parameter) {
            None
        } else if let TypeKind::Reference { mutable, target } = &parameter.kind {
            if !accepts(target) {
                continue;
            }
            Some(*mutable)
        } else {
            continue;
        };
        matches.push((
            SelectorCall {
                name: function.name.clone(),
                parameter: selector.parameter,
                borrow,
            },
            selector.span,
        ));
    }
    match matches.len() {
        0 if !visible && field.qualifier.is_empty() => Ok(None),
        0 => Err(Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            format!("no selector `{name}` accepts this receiver"),
            *span,
        )),
        1 => Ok(matches.pop().map(|(call, _)| call)),
        _ => {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("ambiguous receiver selector `{name}`"),
                *span,
            );
            for (call, span) in matches {
                diagnostic = diagnostic.with_related(span, format!("candidate `{}`", call.name));
            }
            Err(diagnostic
                .with_note("qualify the selector with a module alias or call the function by name"))
        }
    }
}

pub(super) fn validate<'a>(
    functions: impl Iterator<Item = &'a FnDef>,
) -> Result<(), Vec<Diagnostic>> {
    let mut by_name: BTreeMap<_, Vec<(&FnDef, &Type)>> = BTreeMap::new();
    let mut diagnostics = Vec::new();
    for function in functions {
        let Some(selector) = function.selector.as_ref().filter(|s| s.operator.is_none()) else {
            continue;
        };
        let parameter = &function.params[selector.parameter].ty;
        let mut receiver = parameter;
        while let TypeKind::Reference { target, .. } = &receiver.kind {
            receiver = target;
        }
        let group = by_name
            .entry((function.span.file, &selector.name))
            .or_default();
        for &(other, other_receiver) in &*group {
            if overlapping(
                receiver,
                &function.generics,
                other_receiver,
                &other.generics,
            ) {
                diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!("overlapping receiver selector `{}`", selector.name),
                        selector.span,
                    )
                    .with_related(
                        other.selector.as_ref().unwrap().span,
                        "previous selector on an overlapping receiver",
                    ),
                );
            }
        }
        group.push((function, receiver));
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
