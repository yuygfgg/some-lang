use super::expressions::{result_args, unbound, Expectation};
use super::receivers::{NominalHint, ReceiverInputs};
use super::*;
use crate::frontend::assumption::AssumptionKind;
use crate::frontend::check::strip_parens;

// The propagated error must agree exactly. A success value can coerce
// to the expected type, so use it only to fill missing type arguments.
fn infer_return(
    registry: &Registry,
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
    if let Some(hint) = context.nominal {
        hint.constrain(&function.result, vars, env);
    }
    // A caller can know the result of an operation before the operation
    // knows its receiver. Match the producer's result against each head
    // before specializing the producer. Its actual inputs still win.
    let mut hints = Bindings::new();
    if let Some((op, known)) = context.operation {
        if unbound(&function.result, vars, env) {
            if let Some(hint) = registry.receiver_hint(op, known, |ty, params| {
                registry::overlapping(ty, params, &function.result, &function.generics)
            }) {
                registry::match_type(&function.result, &hint, vars, &mut hints);
            }
        }
    }
    hints
}

pub(super) fn with_hints(env: &Bindings, hints: &Bindings) -> Option<Bindings> {
    if hints.keys().all(|name| env.contains_key(name)) {
        return None;
    }
    let mut combined = hints.clone();
    combined.extend(env.clone());
    Some(combined)
}

// The constructor can need the result of a callback, while the callback
// can need a type determined by the constructor's inputs. Only change the
// order of analysis. The call retains its original argument order.
struct DeferredArguments<'a> {
    receivers: VecDeque<usize>,
    callbacks: VecDeque<usize>,
    parent: Option<&'a ReceiverInputs>,
    prepared: Option<BTreeMap<usize, ReceiverInputs>>,
}

impl DeferredArguments<'_> {
    fn next(
        &mut self,
        elab: &mut Elaborator,
        f: &FnDef,
        call: &CallExpr,
        scope: &mut Scope,
        vars: &BTreeSet<String>,
        env: &mut Bindings,
    ) -> Outcome<Option<usize>> {
        if self.callbacks.is_empty() {
            return Ok(self.receivers.pop_front());
        }
        loop {
            // Known arguments can supply associated types. Check remaining
            // obligations after inference, as for an ordinary call.
            let _ = elab
                .registry
                .check_bounds_in(&f.generics, env, &scope.assumptions, call.span);
            // Even without a receiver, the result of a later callback can
            // determine the input of an earlier one. A hidden output must
            // still come from the receiver's implementation.
            let hidden: BTreeSet<_> = GenericParam::with_hidden(&f.generics)
                .skip(f.generics.len())
                .map(|p| p.name.clone())
                .collect();
            if let Some(ready) = self.callbacks.iter().position(|&i| {
                let formal = &f.params[i].ty;
                if self.prepared.is_none() && unbound(formal, &hidden, env) {
                    return false;
                }
                elab.callback_hint(&call.args[i].expr, formal, scope, vars, env)
                    .is_some()
            }) {
                return Ok(self.callbacks.remove(ready));
            }
            if self.receivers.is_empty() {
                return Ok(self.callbacks.pop_front());
            }
            if self.prepared.is_some() {
                return Ok(self.receivers.pop_front());
            }
            let mut inputs = BTreeMap::new();
            for &i in &self.receivers {
                if self.parent.is_some_and(|outer| outer.forwards(f, i)) {
                    continue;
                }
                if let Some(args) =
                    elab.prepare_receiver(&call.args[i].expr, &f.params[i].ty, scope, vars, env)?
                {
                    inputs.insert(i, args);
                }
            }
            self.prepared = Some(inputs);
        }
    }

    fn inputs(&self, f: &FnDef, index: usize) -> Option<&ReceiverInputs> {
        self.prepared
            .as_ref()
            .and_then(|items| items.get(&index))
            .or_else(|| self.parent.filter(|outer| outer.forwards(f, index)))
    }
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
        let assumption_kind = |call: &CallExpr| {
            AssumptionKind::for_call(call, |name| {
                s.locals.contains_key(name) || self.functions.contains_key(name)
            })
        };
        if let Some(kind) = assumption_kind(c) {
            kind.operands(c, assumption_kind)?;
            let access = c.args.last_mut().expect("validated access argument");
            return self.expr(&mut access.expr, s, context);
        }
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
                let (selected, member) = self.lookup_selector(f, actual.as_ref(), s)?;
                field_type = member;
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
            if context.infer_return {
                self.closure_returns.observe(&constructor, c.span);
            }
            let result = constructor.finish(self, s, &mut c.callee, c.span)?;
            return Ok(result.or_else(|| expected.cloned()));
        }
        // Module binding folds a qualified function into one segment. Only an
        // enum constructor can still have a qualifier at this point.
        if path.as_ref().is_some_and(|p| p.segments.len() > 1) && !self.enums.contains_key(name) {
            return Err(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unknown module alias or enum `{name}`"),
                site,
            )
            .with_note("for a module call, import the module under that alias in this file"));
        }
        let fun = if s.locals.contains_key(name) {
            None
        } else {
            self.functions.get(name).cloned()
        };
        let Some(fun) = fun else {
            if !s.locals.contains_key(name) && path.as_ref().is_some_and(|p| p.segments.len() == 1)
            {
                if let Some(mode) = dynamic::projection_mode(name) {
                    return self.project_receiver(expr, s, mode, &explicit).map(Some);
                }
            }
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
            infer_return(&self.registry, &fun, operation, context, &vars, &mut env)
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
        let mut pending: VecDeque<_> = order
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
                pending.push_back(index);
            } else {
                order.push(index);
            }
        }
        let mut ordinary = order.into_iter().enumerate();
        let mut delayed = DeferredArguments {
            receivers: pending,
            callbacks: contextual.into(),
            parent: context.inputs,
            prepared: None,
        };
        let mut unknown_locals = Vec::new();
        loop {
            let i = if let Some((position, i)) = ordinary.next() {
                if position == first_literal && !literals.is_empty() {
                    self.infer_literal_inputs(&fun, &widths, &mut env, s, c.span)?;
                }
                i
            } else if let Some(i) = delayed.next(self, &fun, c, s, &vars, &mut env)? {
                i
            } else {
                break;
            };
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
            let checked = receiver
                .as_ref()
                .filter(|(j, _)| *j == i)
                .map(|(_, t)| t)
                .or_else(|| context.inputs?.argument(&fun, i, &mut a.expr));
            let formal = p.map(|p| &p.ty);
            let mut argument = Expectation::from(hint.as_ref());
            argument.inputs = delayed.inputs(&fun, i);
            if argument.value.is_none() {
                argument.operation = (operation && i == 0).then_some((&fun, known));
                argument.nominal = formal.and_then(|ty| {
                    NominalHint::parameter(ty, &fun.result, &vars, known, context.nominal)
                });
            }
            let actual = self.argument(&mut a.expr, s, argument, formal, checked)?;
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
        if !operation {
            if let Some(combined) = with_hints(&env, &result_hints) {
                env = combined;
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
