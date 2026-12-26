use super::expressions::{result_args, unbound, Expectation};
use super::*;
use crate::frontend::check::strip_parens;

// The propagated error must agree exactly. A success value can coerce
// to the expected type, so use it only to fill missing type arguments.
fn infer_return(
    function: &FnDef,
    operation: bool,
    context: Expectation<'_>,
    vars: &BTreeSet<String>,
    env: &mut Bindings,
) -> Bindings {
    if let Some([ok, err]) = result_args(&function.result).filter(|_| operation) {
        if let Some(error) = context.try_error {
            registry::match_type(err, error, vars, env);
        }
        if let Some(hint) = context.try_ok {
            let mut hints = Bindings::new();
            registry::match_type(ok, hint, vars, &mut hints);
            return hints;
        }
    }
    // A boxed interface supplies an erasure target. Infer the actual
    // receiver from the call arguments before checking its implementation.
    if let Some(ret) = context
        .value
        .filter(|t| !matches!(t.kind, TypeKind::Dyn(_)))
    {
        registry::match_type(&function.result, ret, vars, env);
    }
    Bindings::new()
}

pub(super) fn with_hints(env: &Bindings, hints: &Bindings) -> Option<Bindings> {
    if hints.keys().all(|name| env.contains_key(name)) {
        return None;
    }
    let mut combined = hints.clone();
    combined.extend(env.clone());
    Some(combined)
}

// Selector lookup uses only the nominal head. Argument inference also
// needs to know whether the producer can determine its own type arguments.
#[derive(Clone, Copy)]
struct OpenReceiver<'a> {
    head: selectors::Receiver<'a>,
    needs_context: bool,
}

impl Elaborator {
    // A callback can constrain a pending argument only when its inputs
    // are known. Preserve each annotated parameter in the closure itself.
    fn callback_hint(
        &self,
        expr: &Expr,
        formal: &Type,
        scope: &Scope,
        vars: &BTreeSet<String>,
        known: &Bindings,
    ) -> Option<Type> {
        let TypeKind::Function { params, result } = &formal.kind else {
            return None;
        };
        let expr = strip_parens(expr);
        let ExprKind::Closure(closure) = &expr.kind else {
            return self.function_input_hint(expr, scope, params, vars, known);
        };
        if params.len() != closure.params.len()
            || params
                .iter()
                .zip(&closure.params)
                .any(|(ty, input)| input.ty.is_none() && unbound(ty, vars, known))
        {
            return None;
        }
        let mut hint = substitute(formal, known);
        if unbound(result, vars, known) {
            if let TypeKind::Function { result, .. } = &mut hint.kind {
                result.kind = TypeKind::Invalid;
            }
        }
        Some(hint)
    }

    // Lookup only needs the nominal head. The enclosing call can still
    // supply missing type arguments during ordinary inference.
    fn open_receiver(&self, expr: &Expr, scope: &Scope) -> Option<selectors::Receiver<'_>> {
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

    fn open_result(&self, name: &str) -> Option<selectors::Receiver<'_>> {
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

    fn open_call(&self, expr: &Expr, scope: &Scope) -> Option<OpenReceiver<'_>> {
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
        let head = passthrough
            .map(|(_, input)| input.head)
            .or_else(|| self.open_result(&f.name))?;
        let open = passthrough
            .filter(|(_, input)| input.needs_context)
            .map(|(i, _)| i);
        Some(OpenReceiver {
            head,
            needs_context: self.registry.needs_result_context(f, open),
        })
    }

    // Only commit when the nominal receiver alone selects one declaration.
    // Otherwise infer the receiver first to distinguish concrete overloads.
    fn open_selector(
        &self,
        field: &FieldExpr,
        scope: &Scope,
    ) -> Option<(selectors::SelectorCall, OpenReceiver<'_>)> {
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

    pub(super) fn call(
        &mut self,
        expr: &mut Expr,
        s: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Option<Type>> {
        let expected = context.value;
        let ExprKind::Call(c) = &mut expr.kind else {
            unreachable!()
        };
        let (base, explicit) = match &mut c.callee.kind {
            ExprKind::Generic(g) => {
                self.record_type_arguments(&g.args, s)?;
                let args = g
                    .args
                    .iter()
                    .map(|t| substitute(t, &s.substitutions))
                    .collect::<Vec<_>>();
                (&mut *g.base, args)
            }
            _ => (&mut *c.callee, vec![]),
        };
        let mut receiver = None;
        let mut deferred = None;
        let mut field_type = None;
        let mut selector = None;
        if let ExprKind::Field(f) = &mut base.kind {
            let selected = if let Some((sel, input)) = self.open_selector(f, s) {
                deferred = Some((sel.parameter, input.needs_context));
                Some(sel)
            } else {
                let actual = self.expr(&mut f.base, s, None)?;
                field_type = actual
                    .as_ref()
                    .and_then(|t| self.field_type(t, &f.field, s));
                let callable = field_type
                    .as_ref()
                    .is_some_and(|t| matches!(t.kind, TypeKind::Function { .. }));
                let lookup = actual
                    .as_ref()
                    .map(selectors::Receiver::Known)
                    .or_else(|| self.open_receiver(&f.base, s));
                let selected = match lookup {
                    Some(lookup) => selectors::resolve(
                        f,
                        lookup,
                        callable,
                        self.functions.values(),
                        &self.registry,
                    )?,
                    None => None,
                };
                if let Some(sel) = &selected {
                    let ty = actual.map(|t| match sel.borrow {
                        Some(mutable) => reference(mutable, t),
                        None => t,
                    });
                    receiver = Some((sel.parameter, ty));
                }
                selected
            };
            if let Some(sel) = selected {
                let mut expr = (*f.base).clone();
                if let Some(m) = sel.borrow {
                    expr = Expr {
                        span: expr.span,
                        kind: ExprKind::Unary(UnaryExpr {
                            op: if m { UnaryOp::RefMut } else { UnaryOp::Ref },
                            op_span: expr.span,
                            expr: Box::new(expr),
                        }),
                    };
                }
                if sel.parameter > c.args.len() {
                    return Err(error(c.span, "not enough arguments for receiver selector"));
                }
                c.args.insert(
                    sel.parameter,
                    CallArg {
                        span: expr.span,
                        vacant: false,
                        expr,
                    },
                );
                selector = Some(f.field.span());
                *base = expr_path(&sel.name, base.span);
            }
        }
        let path = expr_name(base).cloned();
        let (name, site) = path
            .as_ref()
            .and_then(|p| p.segments.first())
            .map(|p| (p.name.as_str(), p.name_span))
            .unwrap_or(("", c.span));
        let variant = path
            .as_ref()
            .filter(|p| p.segments.len() == 2)
            .and_then(|p| {
                self.enums.get(&p.segments[0].name).and_then(|e| {
                    e.variants
                        .iter()
                        .find(|v| v.name == p.segments[1].name)
                        .map(|v| (e.clone(), v.clone()))
                })
            });
        if let Some((en, v)) = variant {
            let mut constructor = constructors::Constructor::new(
                &en.name,
                &en.generics,
                &explicit,
                expected,
                c.span,
            )?;
            let ps = match v.payload {
                VariantPayload::Tuple(ps) => ps,
                VariantPayload::Unit => vec![],
            };
            for (i, a) in c.args.iter_mut().enumerate() {
                constructor.field(self, &mut a.expr, ps.get(i), s)?;
            }
            let result = constructor.finish(self, s, &mut c.callee, c.span)?;
            return Ok(result.or_else(|| expected.cloned()));
        }
        let fun = if s.locals.contains_key(name) {
            None
        } else {
            self.functions.get(name).cloned()
        };
        let Some(fun) = fun else {
            if name == frames::FRAME_NEXT
                && !s.locals.contains_key(name)
                && c.args.len() == 1
                && matches!(base.kind, ExprKind::Path(_))
            {
                let frame = self.expr(&mut c.args[0].expr, s, None)?;
                return Ok(frame
                    .as_ref()
                    .and_then(frame_yield)
                    .map(|item| named("Option", vec![item], c.span)));
            }
            let callable = if !name.is_empty() {
                s.locals.get(name).and_then(|local| local.ty.clone())
            } else if matches!(base.kind, ExprKind::Field(_)) {
                field_type
            } else {
                self.expr(base, s, None)?
            };
            let signature = callable.as_ref().and_then(|t| match &t.kind {
                TypeKind::Function { params, result } => Some((params, &**result)),
                _ => None,
            });
            for (i, a) in c.args.iter_mut().enumerate() {
                self.argument(
                    &mut a.expr,
                    s,
                    signature.and_then(|(ps, _)| ps.get(i)),
                    None,
                    None,
                )?;
            }
            return Ok(signature
                .map(|(_, r)| r.clone())
                .or_else(|| expected.cloned()));
        };
        let operation = self.registry.operation(name).is_some();
        let declared = &fun.generics[usize::from(operation)..];
        if explicit.len() > declared.len() {
            return Err(error(
                c.span,
                format!("too many type arguments for `{name}`"),
            ));
        }
        let mut env: Bindings = declared
            .iter()
            .zip(&explicit)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect();
        let vars = param_names(&fun);
        let generator = self.generators.contains(&fun.name);
        let result_hints = if generator {
            Bindings::new()
        } else {
            infer_return(&fun, operation, context, &vars, &mut env)
        };
        // Callbacks and generic interface views can depend on a type
        // supplied by a later argument. Preserve evaluation order in the AST.
        let (contextual, order): (Vec<_>, Vec<_>) = (0..c.args.len()).partition(|&i| {
            if operation && i == 0 {
                return false;
            }
            let expr = strip_parens(&c.args[i].expr);
            let needs_signature = matches!(expr.kind, ExprKind::Closure(_))
                || self
                    .function_item(expr, s)
                    .is_some_and(|(f, supplied)| f.generics.len() > supplied.len());
            fun.params.get(i).is_some_and(|p| {
                (needs_signature || dynamic::borrow_mode(&p.ty).is_some())
                    && unbound(&p.ty, &vars, &env)
            })
        });
        let mut widths = BTreeMap::new();
        let (literals, mut order): (Vec<_>, Vec<_>) = order.into_iter().partition(|&i| {
            let Some(param) = fun.params.get(i) else {
                return false;
            };
            let (mut actual, mut formal) = (&c.args[i].expr, &param.ty);
            if let (ExprKind::Unary(u), TypeKind::Reference { target, .. }) =
                (&actual.kind, &formal.kind)
            {
                if matches!(u.op, UnaryOp::Ref | UnaryOp::RefMut) {
                    (actual, formal) = (&u.expr, target);
                }
            }
            let (Some(kind), Some(var)) = (s.literal(actual), registry::bare_name(formal)) else {
                return false;
            };
            if !vars.contains(var) || env.contains_key(var) {
                return false;
            }
            widths.insert(var.to_owned(), kind);
            true
        });
        if let Some((index, _)) = deferred {
            order.retain(|&i| i != index);
        }
        // An ordinary call and a selector can both pass a constructor
        // that requires the callback's result to fill a type argument.
        let callbacks = !operation
            && fun
                .params
                .iter()
                .any(|p| matches!(p.ty.kind, TypeKind::Function { .. }));
        let mut pending: Vec<_> = order
            .extract_if(.., |&mut i| {
                callbacks
                    && fun
                        .params
                        .get(i)
                        .is_some_and(|p| unbound(&p.ty, &vars, &env))
                    && self
                        .open_call(&c.args[i].expr, s)
                        .is_some_and(|input| input.needs_context)
            })
            .collect();
        let first_literal = order.len();
        order.extend_from_slice(&literals);
        if let Some((index, needs_context)) = deferred {
            if callbacks && needs_context {
                pending.push(index);
            } else {
                order.push(index);
            }
        }
        let first_callback = (!contextual.is_empty()).then_some(order.len());
        let reorder = !pending.is_empty();
        order.extend(pending);
        order.extend(contextual);
        let mut unknown_locals = Vec::new();
        for position in 0..order.len() {
            if position == first_literal && !literals.is_empty() {
                self.infer_literal_inputs(&fun, &widths, &mut env, s, c.span)?;
            }
            if Some(position) == first_callback {
                // Known determinants can supply the input types of a callback.
                // Obligations still missing arguments are checked after inference.
                let _ =
                    self.registry
                        .check_bounds_in(&fun.generics, &mut env, &s.assumptions, c.span);
                if reorder {
                    // Ordinary arguments now constrain the callback inputs.
                    // Check ready callbacks before pending constructors.
                    // Keep callbacks that need a receiver type at the end.
                    order[position..].sort_by_cached_key(|&i| {
                        self.callback_hint(&c.args[i].expr, &fun.params[i].ty, s, &vars, &env)
                            .is_none()
                    });
                }
            }
            let i = order[position];
            let a = &mut c.args[i];
            let p = fun.params.get(i);
            let contextual = with_hints(&env, &result_hints);
            let known = contextual.as_ref().unwrap_or(&env);
            let hint = p.and_then(|p| {
                if unbound(&p.ty, &vars, known) {
                    self.callback_hint(&a.expr, &p.ty, s, &vars, known)
                } else {
                    Some(substitute(&p.ty, known))
                }
            });
            if let Some(p) = p {
                s.constrain_literal(&a.expr, &p.ty);
            }
            let checked = receiver.as_ref().filter(|(j, _)| *j == i).map(|(_, t)| t);
            let actual = self.argument(&mut a.expr, s, hint.as_ref(), p.map(|p| &p.ty), checked)?;
            // A selector has now been lowered to its ordinary function.
            // Its result can have a known head but unresolved type arguments.
            let actual = actual.or_else(|| {
                if !operation || i != 0 {
                    return None;
                }
                let ExprKind::Call(call) = &a.expr.kind else {
                    return None;
                };
                let [producer] = expr_name(&call.callee)?.segments.as_slice() else {
                    return None;
                };
                if s.locals.contains_key(&producer.name) {
                    return None;
                }
                self.open_result(&producer.name)?;
                self.registry
                    .receiver_hint(&fun, known, self.functions.get(&producer.name)?)
            });
            if actual.is_none() {
                if let (Some(p), ExprKind::Unary(u)) = (p, &a.expr.kind) {
                    if u.op == UnaryOp::RefMut {
                        if let (Some(path), TypeKind::Reference { target, .. }) =
                            (expr_name(&u.expr), &p.ty.kind)
                        {
                            if let [local] = path.segments.as_slice() {
                                unknown_locals.push((local.name.clone(), target));
                            }
                        }
                    }
                }
            }
            if let (Some(p), Some(mut t)) = (p, actual) {
                self.resolve_frames(&mut t, s)?;
                if operation && i == 0 {
                    if let Some(dispatch) =
                        self.views
                            .dispatch(name, &t, &explicit, &s.assumptions, &self.registry)?
                    {
                        if !dispatch.generics.is_empty() {
                            self.specializations.require_current();
                        }
                        for (j, a) in c.args.iter_mut().enumerate().skip(1) {
                            self.argument(
                                &mut a.expr,
                                s,
                                dispatch.params.get(j).map(|p| &p.ty),
                                None,
                                None,
                            )?;
                        }
                        let types = dispatch
                            .generics
                            .iter()
                            .map(|p| named(&p.name, vec![], c.span))
                            .collect();
                        *c.callee = set_callee(&dispatch.name, types, c.span);
                        self.views.adapt_dispatch_receiver(&t, expr);
                        return Ok(Some(dispatch.result));
                    }
                }
                if !registry::match_type(&p.ty, &t, &vars, &mut env) && operation && i == 0 {
                    return Err(error(
                        a.span,
                        format!("receiver type does not match the parameter of interface `{name}`"),
                    ));
                }
            }
        }
        // A later argument can determine a borrowed local's type, for example
        // the element type of an empty array passed to push with its first item.
        for (name, target) in unknown_locals {
            if !unbound(target, &vars, &env) {
                s.locals
                    .insert(name, Local::new(Some(substitute(target, &env))));
            }
        }
        if self.specializations.reference(&fun, operation) {
            *c.callee = self.resolve_callable_target(
                &fun,
                &mut env,
                s,
                c.span,
                selector.unwrap_or(site),
                &result_hints,
            )?;
        } else if !explicit.is_empty() {
            *c.callee = set_callee(
                name,
                explicit
                    .iter()
                    .map(|t| self.lower_ty(t, s))
                    .collect::<Outcome<_>>()?,
                c.span,
            );
        }
        if generator {
            let Some(path) = expr_name(&c.callee) else {
                return Ok(None);
            };
            return Ok(
                frames::frame_kind(&fun, &path.segments[0].name, &env, c.span)
                    .map(|k| ty(k, c.span)),
            );
        }
        let result = (!unbound(&fun.result, &vars, &env)).then(|| substitute(&fun.result, &env));
        if result
            .as_ref()
            .is_some_and(|t| matches!(t.kind, TypeKind::Dyn(_)))
        {
            return Err(error(
                c.span,
                "borrow the interface payload with `&*owner` or `&mut *owner`",
            ));
        }
        if let Some(name) = operators::builtin_callee(&c.callee).map(str::to_owned) {
            if let Some(raw) = operators::inline_call(&fun, c, &env, !explicit.is_empty()) {
                *expr = raw;
            } else {
                self.witnesses.insert(name);
            }
        }
        Ok(result)
    }
}

pub(super) fn frame_yield(frame: &Type) -> Option<Type> {
    match &frame.kind {
        TypeKind::Reference {
            mutable: true,
            target,
        } => frame_yield(target),
        TypeKind::GeneratorFrame { yielded, .. } => Some((**yielded).clone()),
        _ => None,
    }
}
