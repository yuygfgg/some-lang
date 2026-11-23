//! Type arguments that disappear when the frontend erases interface bounds.
use super::*;
use crate::ids::GenericParamId;
use crate::types::definitions::{resolve_ast_type, Definitions, GenericScope};
use crate::types::TypeInterner;

#[derive(Default)]
pub(crate) struct Annotations(Vec<(GenericScope, Vec<Type>)>);

impl Annotations {
    pub(super) fn collect(item: &Item, elaborator: &mut Elaborator) -> Outcome<()> {
        let mut args = Vec::new();
        let params = match &item.kind {
            ItemKind::Fn(f) | ItemKind::Destructor(f) => &f.generics,
            ItemKind::Gen(g) => &g.generics,
            ItemKind::Struct(s) => &s.generics,
            ItemKind::Enum(e) => &e.generics,
            ItemKind::Interface(i) => {
                args.extend(i.function.params.iter().map(|p| &p.ty));
                args.push(&i.function.result);
                &i.function.generics
            }
            ItemKind::Impl(i) => {
                args.extend(&i.arguments);
                &i.function.generics
            }
            // The registry checks a marker head against its nominal declaration.
            // The head also covers receiver instances with hidden layout arguments.
            ItemKind::Marker(_) | ItemKind::MarkerImpl(_) => return Ok(()),
            ItemKind::InterfaceAlias(a) => {
                term_types(&a.terms, &mut args);
                &a.generics
            }
            ItemKind::Invalid => return Ok(()),
        };
        let mut pending = params.iter().collect::<Vec<_>>();
        while let Some(p) = pending.pop() {
            pending.extend(term_types(&p.bounds, &mut args));
        }
        if !args.is_empty() {
            let scope = Scope {
                assumptions: params.clone(),
                ..Default::default()
            };
            elaborator.record_type_arguments(args, &scope)?;
        }
        Ok(())
    }

    fn record(&mut self, params: &[GenericParam], args: Vec<Type>) {
        let mut binders = GenericScope::new();
        for p in generics_with_hidden(params) {
            binders.insert(p.name, GenericParamId::from_u32(binders.len() as u32));
        }
        self.0.push((binders, args));
    }

    pub(crate) fn check(
        self,
        definitions: &Definitions,
        types: &mut TypeInterner,
    ) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        for (scope, args) in self.0 {
            for ty in args {
                if let Err(errors) = resolve_ast_type(types, definitions, &scope, &ty) {
                    diagnostics.extend(errors);
                }
            }
        }
        diagnostics
    }
}

impl Elaborator {
    pub(super) fn record_type_arguments<'a>(
        &mut self,
        args: impl IntoIterator<Item = &'a Type>,
        scope: &Scope,
    ) -> Outcome<()> {
        let lowered = args
            .into_iter()
            .map(|arg| self.lower_type_for(arg, scope, false))
            .collect::<Outcome<Vec<_>>>()?;
        if !lowered.is_empty() {
            self.annotations.record(&scope.assumptions, lowered);
        }
        Ok(())
    }
}

fn term_types<'a>(terms: &'a [ConstraintTerm], args: &mut Vec<&'a Type>) -> Vec<&'a GenericParam> {
    let mut hidden = Vec::new();
    for arg in terms.iter().flat_map(|t| &t.args) {
        match arg {
            ConstraintArg::Type(ty) => args.push(ty),
            ConstraintArg::Hidden(p) => hidden.push(p),
        }
    }
    hidden
}
