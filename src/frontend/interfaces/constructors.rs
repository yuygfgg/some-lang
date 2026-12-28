//! Infer a nominal constructor's public arguments and solve its hidden arguments.
use super::*;

pub(super) struct Constructor<'a> {
    name: &'a str,
    params: &'a [GenericParam],
    variables: BTreeSet<String>,
    bindings: Bindings,
}

/// Different variants returned by one closure can determine different
/// arguments of its result. Keep incomplete types out of interface selection.
#[derive(Default)]
pub(super) struct ClosureReturns {
    variants: Option<(String, Bindings)>,
    pub(super) value: Option<Type>,
}

impl ClosureReturns {
    pub(super) fn observe(&mut self, variant: &Constructor<'_>, span: Span) {
        if self.value.is_some() || variant.bindings.is_empty() || variant.arguments_known() {
            return;
        }
        let (name, args) = self
            .variants
            .get_or_insert_with(|| (variant.name.to_owned(), Bindings::new()));
        if name == variant.name {
            args.extend(variant.bindings.clone());
            self.value = variant.result(args, span);
        }
    }
}

impl<'a> Constructor<'a> {
    pub(super) fn new(
        name: &'a str,
        params: &'a [GenericParam],
        explicit: &[Type],
        expected: Option<&Type>,
        span: Span,
    ) -> Outcome<Self> {
        if !explicit.is_empty() && explicit.len() != params.len() {
            return Err(error(
                span,
                format!("`{name}` expects {} explicit type arguments", params.len()),
            ));
        }
        let context = expected.and_then(|t| match &t.kind {
            TypeKind::Path(p) => p.segments.last().filter(|s| s.name == name),
            _ => None,
        });
        let args = if explicit.is_empty() {
            context.map_or(&[][..], |s| s.args.as_slice())
        } else {
            explicit
        };
        Ok(Self {
            name,
            params,
            variables: generics_with_hidden(params)
                .into_iter()
                .map(|p| p.name)
                .collect(),
            bindings: params
                .iter()
                .zip(args)
                .map(|(p, t)| (p.name.clone(), t.clone()))
                .collect(),
        })
    }

    fn arguments_known(&self) -> bool {
        self.params
            .iter()
            .all(|p| self.bindings.contains_key(&p.name))
    }

    fn result(&self, bindings: &Bindings, span: Span) -> Option<Type> {
        let args = self
            .params
            .iter()
            .map(|p| bindings.get(&p.name).cloned())
            .collect::<Option<Vec<_>>>()?;
        Some(named(self.name, args, span))
    }

    pub(super) fn field(
        &mut self,
        elab: &mut Elaborator,
        expr: &mut Expr,
        declared: Option<&Type>,
        scope: &mut Scope,
    ) -> Outcome<()> {
        if self.arguments_known() && self.variables.len() > self.bindings.len() {
            elab.registry.check_bounds_in(
                self.params,
                &mut self.bindings,
                &scope.assumptions,
                expr.span,
            )?;
        }
        let hint = declared
            .filter(|t| !expressions::unbound(t, &self.variables, &self.bindings))
            .map(|t| substitute(t, &self.bindings));
        let actual = elab.expr(expr, scope, hint.as_ref())?;
        if let (Some(pattern), Some(actual)) = (declared, actual) {
            registry::match_type(pattern, &actual, &self.variables, &mut self.bindings);
        }
        Ok(())
    }

    pub(super) fn finish(
        mut self,
        elab: &mut Elaborator,
        scope: &Scope,
        callee: &mut Expr,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let bounded = self.params.iter().any(|p| !p.bounds.is_empty());
        if bounded {
            elab.registry.check_bounds_in(
                self.params,
                &mut self.bindings,
                &scope.assumptions,
                span,
            )?;
            if !self.arguments_known() {
                return Err(error(
                    span,
                    format!("cannot infer type arguments for `{}`", self.name),
                ));
            }
        }
        let Some(result) = self.result(&self.bindings, span) else {
            return Ok(None);
        };
        let TypeKind::Path(layout) = elab.lower_ty(&result, scope)?.kind else {
            unreachable!("a nominal constructor must have a nominal layout")
        };
        let segment = layout.segments.into_iter().next().unwrap();
        // Keep omitted arguments open for ordinary inference unless the selected
        // layout or a checked bound depends on this choice.
        if bounded || segment.name != self.name || matches!(callee.kind, ExprKind::Generic(_)) {
            let mut path = expr_name(callee).expect("nominal constructor path").clone();
            path.segments[0].name = segment.name;
            let base = Expr {
                span: path.span,
                kind: ExprKind::Path(path),
            };
            *callee = apply_type_arguments(base, segment.args, callee.span);
        }
        Ok(Some(result))
    }
}
