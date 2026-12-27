//! Resolve an open selector receiver before its constructor has all arguments.
//! A modifier that returns its receiver can forward type information in both directions.
use super::expressions::unbound;
use super::*;
use crate::frontend::check::strip_parens;

// A producer and a consumer can each know a different argument of the
// same record. Only pass complete arguments between their generic scopes.
#[derive(Clone, Copy)]
pub(super) struct NominalHint<'a> {
    ty: &'a Type,
    vars: &'a BTreeSet<String>,
    known: &'a Bindings,
}

impl<'a> NominalHint<'a> {
    pub(super) fn parameter(
        ty: &'a Type,
        result: &Type,
        vars: &'a BTreeSet<String>,
        known: &'a Bindings,
        outer: Option<Self>,
    ) -> Option<Self> {
        if registry::bare_name(ty).is_some() && registry::same_type(ty, result) {
            return outer;
        }
        matches!(ty.kind, TypeKind::Path(_)).then_some(Self { ty, vars, known })
    }

    pub(super) fn constrain(self, pattern: &Type, vars: &BTreeSet<String>, env: &mut Bindings) {
        let (TypeKind::Path(p), TypeKind::Path(actual)) = (&pattern.kind, &self.ty.kind) else {
            return;
        };
        let ([p], [actual]) = (p.segments.as_slice(), actual.segments.as_slice()) else {
            return;
        };
        if p.name == actual.name && p.args.len() == actual.args.len() {
            for (arg, value) in p.args.iter().zip(&actual.args) {
                if !unbound(value, self.vars, self.known) {
                    registry::match_type(arg, &substitute(value, self.known), vars, env);
                }
            }
        }
    }
}

// Selector lookup uses only the nominal head. Argument inference also
// needs to know whether the producer can determine its own type arguments.
#[derive(Clone, Copy)]
pub(super) struct OpenReceiver<'a> {
    head: selectors::Receiver<'a>,
    producer: &'a FnDef,
    arguments: &'a [CallArg],
    pub(super) needs_context: bool,
}

impl Elaborator {
    // Lookup only needs the nominal head. The enclosing call can still
    // supply missing type arguments during ordinary inference.
    pub(super) fn open_receiver(
        &self,
        expr: &Expr,
        scope: &Scope,
    ) -> Option<selectors::Receiver<'_>> {
        use selectors::Receiver;
        let path = match &expr.kind {
            ExprKind::Paren(inner) => return self.open_receiver(inner, scope),
            ExprKind::Record(record) => {
                let name = &expr_name(&record.path)?.segments.first()?.name;
                return self.records.get(name).map(Receiver::OpenRecord);
            }
            ExprKind::Call(call) => expr_name(&call.callee)?,
            _ => expr_name(expr)?,
        };
        match path.segments.as_slice() {
            [ty, variant] => self
                .enums
                .get(&ty.name)
                .filter(|en| en.variants.iter().any(|v| v.name == variant.name))
                .map(Receiver::OpenEnum),
            [f] if matches!(expr.kind, ExprKind::Call(_))
                && !scope.locals.contains_key(&f.name) =>
            {
                self.open_result(&f.name)
            }
            _ => None,
        }
    }

    pub(super) fn open_result(&self, name: &str) -> Option<selectors::Receiver<'_>> {
        let function = self.functions.get(name)?;
        if function.generics.is_empty() || self.generators.contains(name) {
            return None;
        }
        let TypeKind::Path(result) = &function.result.kind else {
            return None;
        };
        let name = &result.segments.last()?.name;
        self.records
            .get(name)
            .map(selectors::Receiver::OpenRecord)
            .or_else(|| self.enums.get(name).map(selectors::Receiver::OpenEnum))
    }

    pub(super) fn open_call<'a>(
        &'a self,
        expr: &'a Expr,
        scope: &Scope,
    ) -> Option<OpenReceiver<'a>> {
        let ExprKind::Call(call) = &strip_parens(expr).kind else {
            return None;
        };
        let (f, input) = match &call.callee.kind {
            ExprKind::Field(field) => {
                let (sel, input) = self.open_selector(field, scope)?;
                (
                    self.functions.get(&sel.name)?,
                    sel.borrow.is_none().then_some((sel.parameter, input)),
                )
            }
            ExprKind::Path(path) if path.segments.len() == 1 => {
                let name = &path.segments[0].name;
                let f = self
                    .functions
                    .get(name)
                    .filter(|_| !scope.locals.contains_key(name))?;
                let input = f.selector.as_ref().and_then(|sel| {
                    let arg = &call.args.get(sel.parameter)?.expr;
                    Some((sel.parameter, self.open_call(arg, scope)?))
                });
                (f, input)
            }
            _ => return None,
        };
        if self.generators.contains(&f.name) {
            return None;
        }
        // A modifier returning its receiver preserves both the nominal head
        // and any need for context that its other arguments cannot supply.
        let passthrough = input.filter(|(i, _)| registry::same_type(&f.params[*i].ty, &f.result));
        let (head, producer, arguments, open) = match passthrough {
            Some((i, origin)) => (
                origin.head,
                origin.producer,
                origin.arguments,
                origin.needs_context.then_some(i),
            ),
            None => {
                let args = if matches!(call.callee.kind, ExprKind::Path(_)) {
                    call.args.as_slice()
                } else {
                    &[]
                };
                (self.open_result(&f.name)?, f, args, None)
            }
        };
        Some(OpenReceiver {
            head,
            producer,
            arguments,
            needs_context: self.registry.needs_result_context(f, open),
        })
    }

    // Only commit when the nominal receiver alone selects one declaration.
    // Otherwise infer the receiver first to distinguish concrete overloads.
    pub(super) fn open_selector<'a>(
        &'a self,
        field: &'a FieldExpr,
        scope: &Scope,
    ) -> Option<(selectors::SelectorCall, OpenReceiver<'a>)> {
        let receiver = self.open_call(&field.base, scope)?;
        selectors::resolve(
            field,
            receiver.head,
            false,
            self.functions.values(),
            &self.registry,
        )
        .ok()
        .flatten()
        .map(|selection| (selection, receiver))
    }

    // An associated input of a callback can depend on a constructor argument.
    // Check the operands that determine a missing result parameter. Let
    // the ordinary argument pass choose numeric widths and closure signatures.
    pub(super) fn prepare_receiver(
        &mut self,
        expression: &Expr,
        formal: &Type,
        scope: &mut Scope,
        vars: &BTreeSet<String>,
        env: &mut Bindings,
    ) -> Outcome<Option<ReceiverInputs>> {
        let Some(input) = self.open_call(expression, scope) else {
            return Ok(None);
        };
        let producer = input.producer;
        let params = param_names(producer);
        let mut known = Bindings::new();
        NominalHint {
            ty: formal,
            vars,
            known: env,
        }
        .constrain(&producer.result, &params, &mut known);
        let mut needed = BTreeSet::new();
        registry::names_in(&producer.result, &mut needed);
        needed.retain(|name| params.contains(name));
        let mut operands = Vec::new();
        for (i, (p, a)) in producer.params.iter().zip(input.arguments).enumerate() {
            if !unbound(&p.ty, &needed, &known)
                || scope.literal(&a.expr).is_some()
                || matches!(strip_parens(&a.expr).kind, ExprKind::Closure(_))
            {
                continue;
            }
            operands.push((i, p.ty.clone(), a.expr.clone()));
        }
        let mut inputs = ReceiverInputs {
            name: producer.name.clone(),
            args: BTreeMap::new(),
        };
        let result = producer.result.clone();
        for (i, pattern, mut value) in operands {
            let ty = self.expr(&mut value, scope, None)?;
            if let Some(t) = &ty {
                registry::match_type(&pattern, t, &params, &mut known);
            }
            inputs.args.insert(i, (value, ty));
        }
        NominalHint {
            ty: &result,
            vars: &params,
            known: &known,
        }
        .constrain(formal, vars, env);
        Ok((!inputs.args.is_empty()).then_some(inputs))
    }
}

// A chain of modifiers forwards the checked operands to the constructor.
// Keep the lowered expressions in their original argument positions.
pub(super) struct ReceiverInputs {
    name: String,
    args: BTreeMap<usize, (Expr, Option<Type>)>,
}

impl ReceiverInputs {
    pub(super) fn forwards(&self, f: &FnDef, i: usize) -> bool {
        self.name != f.name && f.selector.as_ref().is_some_and(|sel| sel.parameter == i)
    }

    pub(super) fn argument(&self, f: &FnDef, i: usize, expr: &mut Expr) -> Option<&Option<Type>> {
        if self.name != f.name {
            return None;
        }
        let (value, ty) = self.args.get(&i)?;
        *expr = value.clone();
        Some(ty)
    }
}
