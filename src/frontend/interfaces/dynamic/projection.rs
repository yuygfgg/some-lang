//! Checked receiver projections use the same tagged representation as
//! dispatch. A requested type need not occur in the program's erasure sites.
use super::*;
use crate::frontend::interfaces::{
    build, expressions::reborrow_source, generics_with_hidden, named, set_callee, Elaborator,
    Outcome, Scope,
};

pub(in crate::frontend::interfaces) fn projection_mode(name: &str) -> Option<RefMode> {
    match name {
        "dyn_ref" => Some(RefMode::Shared),
        "dyn_mut" => Some(RefMode::Exclusive),
        _ => None,
    }
}

impl Elaborator {
    pub(in crate::frontend::interfaces) fn project_receiver(
        &mut self,
        expr: &mut Expr,
        scope: &mut Scope,
        mode: RefMode,
        explicit: &[Type],
    ) -> Outcome<Type> {
        let span = expr.span;
        let ExprKind::Call(c) = &mut expr.kind else {
            unreachable!()
        };
        let [target] = explicit else {
            return Err(error(
                span,
                "supply one concrete receiver type for this projection",
            ));
        };
        let [arg] = c.args.as_mut_slice() else {
            return Err(error(
                span,
                "a receiver projection takes one dynamic borrow",
            ));
        };
        if arg.vacant {
            return Err(error(
                arg.span,
                "a receiver projection requires an initialized value",
            ));
        }
        let mutable = mode == RefMode::Exclusive;
        // A direct projection can inspect a box whose full interface has
        // mutable operations. It never constructs a shared view of them.
        let (mut value, direct) = match reborrow_source(&mut arg.expr) {
            Some((borrow, owner)) if borrow == mode => (take(owner), true),
            _ => (take(&mut arg.expr), false),
        };
        let invalid = || {
            error(arg.span, "project a dynamic reference or borrow an interface box with `&*owner` or `&mut *owner`")
        };
        let owner = self.expr(&mut value, scope, None)?.ok_or_else(invalid)?;
        let source = match boxed_payload(&owner) {
            Some(t) if direct && matches!(t.kind, TypeKind::Dyn(_)) => t,
            _ if borrow_mode(&owner).is_some() => &owner,
            _ => return Err(invalid()),
        };
        let index = self
            .views
            .register(source, &scope.assumptions, &self.registry)?
            .ok_or_else(invalid)?;
        let mut temps = build::Temporaries::default();
        let view = &mut self.views.views[index];
        let loan = view.storage.loan(value, mutable, &mut temps)?;

        // Templates check the generic signature. Each executable instance
        // selects its own concrete match arm when all erasures are known.
        let abstract_target = !view.parameters.is_empty()
            || generics_with_hidden(&scope.assumptions)
                .iter()
                .any(|p| contains_param(target, &p.name));
        let mut types: Vec<_> = view
            .parameters
            .iter()
            .map(|p| ident_type(&p.name, span))
            .collect();
        let id = view.projections.len();
        let concrete = (!abstract_target).then_some(target);
        let name = view
            .projections
            .entry((mode, concrete.map(type_key)))
            .or_insert_with(|| Projection {
                name: format!("<dyn:{index}:project:{id}>"),
                target: concrete.cloned(),
                mutable,
                span,
            })
            .name
            .clone();
        if abstract_target {
            self.specializations.require_current();
            types.push(self.lower_ty(target, scope)?);
        }
        let callee = set_callee(&name, types, span);
        *expr = temps.finish(call(callee, vec![argument(loan, false)], span));
        Ok(named(
            "Option",
            vec![reference(mutable, target.clone(), span)],
            span,
        ))
    }
}

pub(super) struct Projection {
    name: String,
    target: Option<Type>,
    mutable: bool,
    span: Span,
}

impl Projection {
    pub(super) fn definition(&self, view: &View, layout: &Layout) -> FnDef {
        let span = self.span;
        let mut generics = view.parameters.clone();
        let target = self.target.clone().unwrap_or_else(|| {
            generics.push(GenericParam {
                name: "<target>".into(),
                bounds: vec![],
                span,
            });
            ident_type("<target>", span)
        });
        let mut arms = Vec::new();
        if let Some(&id) = view
            .members
            .iter()
            .find(|&&id| same_type(&layout.receivers[id], &target))
        {
            let receiver = view
                .storage
                .borrowed_receiver(var("<receiver>", span), self.mutable);
            let some = build::expression(ExprKind::Path(path(&["Option", "Some"], span)), span);
            arms.push(view.arm(id, call(some, vec![argument(receiver, false)], span)));
        }
        if arms.len() < layout.receivers.len() {
            arms.push(MatchArm {
                pattern: Pattern {
                    kind: PatternKind::Wildcard,
                    span,
                },
                body: build::expression(ExprKind::Path(path(&["Option", "None"], span)), span),
                span,
            });
        }
        FnDef {
            name: self.name.clone(),
            name_span: span,
            span,
            selector: None,
            foreign: None,
            generics,
            params: vec![Parameter {
                name: "<source>".into(),
                name_span: span,
                mutable: false,
                vacant: false,
                ty: reference(self.mutable, view.erased.clone(), span),
                span,
            }],
            result: named("Option", vec![reference(self.mutable, target, span)], span),
            body: match_body(unary(UnaryOp::Move, var("<source>", span)), arms),
        }
    }
}
