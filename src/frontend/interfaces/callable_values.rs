//! Resolve a named callable once its signature and type arguments are known.
use super::*;

pub(super) fn signature(f: &FnDef) -> Type {
    ty(
        TypeKind::Function {
            params: f
                .params
                .iter()
                .map(|p| {
                    let mut ty = p.ty.clone();
                    ty.vacant = p.vacant;
                    ty
                })
                .collect(),
            result: Box::new(f.result.clone()),
        },
        f.span,
    )
}

fn type_arguments(params: &[GenericParam], env: &Bindings, span: Span) -> Outcome<Vec<Type>> {
    params
        .iter()
        .map(|p| {
            env.get(&p.name)
                .cloned()
                .ok_or_else(|| error(span, format!("cannot infer type argument `{}`", p.name)))
        })
        .collect()
}

impl Elaborator {
    /// Both direct calls and function items use the same selected implementation.
    pub(super) fn resolve_callable_target(
        &mut self,
        f: &FnDef,
        env: &mut Bindings,
        scope: &Scope,
        span: Span,
        site: Span,
        result_hints: &Bindings,
    ) -> Outcome<Expr> {
        if self.registry.operation(&f.name).is_none() {
            return self.bound_function_target(f, env, scope, span);
        }
        let arguments = |bindings: &Bindings| {
            f.generics
                .iter()
                .map(|p| bindings.get(&p.name).cloned())
                .collect::<Vec<_>>()
        };
        let args = arguments(env);
        let hinted = calls::with_hints(env, result_hints).as_ref().map(arguments);
        let (selection, resolved) = self.registry.select_with_hint(
            &f.name,
            &args,
            hinted.as_deref(),
            &scope.assumptions,
            span,
        )?;
        env.extend(
            f.generics
                .iter()
                .zip(resolved)
                .map(|(p, t)| (p.name.clone(), t)),
        );
        self.registry
            .check_bounds_in(&f.generics, env, &scope.assumptions, span)?;
        let registry::Dispatch::Concrete(selected) = selection else {
            if let registry::Dispatch::ByMarker(key) = selection {
                if !self.proof_parameters.is_empty() {
                    self.split.get_or_insert(key);
                }
            }
            self.witnesses.insert(witness(&f.name));
            return Ok(set_callee(
                &witness(&f.name),
                type_arguments(&generics_with_hidden(&f.generics), env, span)?,
                span,
            ));
        };
        if selected.function == frames::FRAME_NEXT {
            return Ok(expr_path(frames::FRAME_NEXT, span));
        }
        let implementation = self.functions[&selected.function].clone();
        if let Some(selections) = &mut self.selections {
            selections.record(site, implementation.name_span);
        }
        if !self.specializations.reference(&implementation, false) {
            let args = selected
                .generics
                .iter()
                .map(|t| self.lower_ty(t, scope))
                .collect::<Outcome<_>>()?;
            return Ok(set_callee(&selected.function, args, span));
        }
        let mut bindings = implementation
            .generics
            .iter()
            .zip(selected.generics)
            .map(|(p, t)| (p.name.clone(), t))
            .collect();
        self.bound_function_target(&implementation, &mut bindings, scope, span)
    }

    pub(super) fn bound_function_target(
        &mut self,
        f: &FnDef,
        env: &mut Bindings,
        scope: &Scope,
        span: Span,
    ) -> Outcome<Expr> {
        self.registry
            .check_bounds_in(&f.generics, env, &scope.assumptions, span)?;
        let outer = generics_with_hidden(&scope.assumptions)
            .into_iter()
            .map(|p| p.name)
            .collect();
        if self.proof_parameters.is_empty()
            && env
                .values()
                .any(|t| expressions::unbound(t, &outer, &Bindings::new()))
        {
            let all = generics_with_hidden(&f.generics);
            let args = type_arguments(&all, env, span)?
                .iter()
                .map(|t| self.lower_ty(t, scope))
                .collect::<Outcome<_>>()?;
            Ok(set_callee(&f.name, args, span))
        } else {
            let name = self.instance(f, env.clone(), span)?;
            Ok(set_callee(&name, self.proof_type_args(), span))
        }
    }

    pub(super) fn function_item<'a, 'b>(
        &'a self,
        expr: &'b Expr,
        scope: &Scope,
    ) -> Option<(&'a FnDef, &'b [Type])> {
        let [item] = expr_name(expr)?.segments.as_slice() else {
            return None;
        };
        if scope.locals.contains_key(&item.name) {
            return None;
        }
        let supplied = match &expr.kind {
            ExprKind::Generic(g) => g.args.as_slice(),
            _ => &[],
        };
        Some((self.functions.get(&item.name)?, supplied))
    }

    // A named function can determine the missing result of a callback.
    // Infer its own arguments from the known input positions. Leave
    // implementation selection and checking to the ordinary item path.
    pub(super) fn function_input_hint(
        &self,
        expr: &Expr,
        scope: &Scope,
        inputs: &[Type],
        outer: &BTreeSet<String>,
        known: &Bindings,
    ) -> Option<Type> {
        let (f, explicit) = self.function_item(expr, scope)?;
        if inputs.len() != f.params.len()
            || self.registry.operation(&f.name).is_some()
            || self.generators.contains(&f.name)
        {
            return None;
        }
        let vars = param_names(f);
        let mut env: Bindings = f
            .generics
            .iter()
            .zip(explicit)
            .map(|(p, t)| (p.name.clone(), substitute(t, &scope.substitutions)))
            .collect();
        for (input, parameter) in inputs.iter().zip(&f.params) {
            if expressions::unbound(input, outer, known) {
                continue;
            }
            if !registry::match_type(&parameter.ty, &substitute(input, known), &vars, &mut env) {
                return None;
            }
        }
        // The declared bounds may determine further outputs from those inputs.
        if vars.len() != env.len() {
            self.registry
                .check_bounds_in(&f.generics, &mut env, &scope.assumptions, expr.span)
                .ok()?;
        }
        vars.iter()
            .all(|p| env.contains_key(p))
            .then(|| substitute(&signature(f), &env))
    }

    pub(super) fn named_value(
        &mut self,
        expr: &mut Expr,
        scope: &Scope,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        let span = expr.span;
        let Some(path) = expr_name(expr) else {
            return Ok(None);
        };
        let [segment] = &path.segments[..] else {
            return Ok(expected.cloned());
        };
        if let Some(local) = scope.locals.get(&segment.name) {
            if let (Some(literal), Some(t)) = (local.literal, expected) {
                if matches!(t.kind, TypeKind::Primitive(p) if literal.accepts(p)) {
                    return Ok(Some(t.clone()));
                }
            }
            return Ok(local.ty.clone().or_else(|| expected.cloned()));
        }
        if dynamic::projection_mode(&segment.name).is_some() {
            return Err(error(
                span,
                "checked receiver projections require a direct call",
            ));
        }
        let Some(f) = self.functions.get(&segment.name).cloned() else {
            return Err(crate::frontend::check::unresolved_name(segment));
        };
        let operation = self.registry.operation(&f.name).is_some();
        let explicit = if let ExprKind::Generic(g) = &expr.kind {
            self.record_type_arguments(&g.args, scope)?;
            g.args
                .iter()
                .map(|t| substitute(t, &scope.substitutions))
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        let params = &f.generics[usize::from(operation)..];
        if explicit.len() > params.len() {
            return Err(error(
                span,
                format!("too many type arguments for `{}`", f.name),
            ));
        }
        let mut env = params
            .iter()
            .zip(&explicit)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect::<Bindings>();
        let declared = signature(&f);
        if let Some(expected) = expected {
            if operation {
                if let Some(target) = self.dynamic_callable(&f, expected, &explicit, scope, span)? {
                    *expr = target;
                    return Ok(Some(expected.clone()));
                }
            }
            let mut expected = expected.clone();
            self.resolve_frames(&mut expected, scope)?;
            registry::match_type(&declared, &expected, &param_names(&f), &mut env);
        }
        if self.specializations.reference(&f, operation) {
            *expr = self.resolve_callable_target(
                &f,
                &mut env,
                scope,
                span,
                segment.name_span,
                &Bindings::new(),
            )?;
            if let Some(name) = operators::builtin_callee(expr) {
                self.witnesses.insert(name.to_owned());
            } else if expr_name(expr).is_some_and(|p| p.segments[0].name == frames::FRAME_NEXT) {
                *expr = self.frame_next_function(&f, &env, span)?;
            }
        } else {
            if let ExprKind::Generic(g) = &mut expr.kind {
                for arg in &mut g.args {
                    *arg = self.lower_ty(arg, scope)?;
                }
            }
            if f.generics.iter().any(|p| !env.contains_key(&p.name))
                || self.generators.contains(&f.name)
            {
                return Ok(expected.cloned());
            }
        }
        Ok(Some(substitute(&declared, &env)))
    }

    /// A callable receives a mutable erased reference by value. The dispatch
    /// function reborrows it. Use a normal checked call for that adaptation.
    fn dynamic_callable(
        &mut self,
        operation: &FnDef,
        expected: &Type,
        explicit: &[Type],
        scope: &Scope,
        span: Span,
    ) -> Outcome<Option<Expr>> {
        let TypeKind::Function { params, result } = &expected.kind else {
            return Ok(None);
        };
        let Some(receiver) = params.first() else {
            return Ok(None);
        };
        let Some(dispatch) = self.views.dispatch(
            &operation.name,
            receiver,
            explicit,
            &scope.assumptions,
            &self.registry,
        )?
        else {
            return Ok(None);
        };
        if params.len() != operation.params.len() {
            return Err(error(
                span,
                "dynamic operation has a different parameter count from the expected function type",
            ));
        }
        let mut f = operation.clone();
        f.name = format!("<callable:{}:{}>", dispatch.name, type_key(expected));
        f.generics.clear();
        f.selector = None;
        for (p, t) in f.params.iter_mut().zip(params) {
            p.ty = t.clone();
        }
        f.result = (**result).clone();
        let args = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let value = expr_path(&p.name, span);
                let expr = if i == 0 {
                    value
                } else {
                    Expr {
                        kind: ExprKind::Unary(UnaryExpr {
                            op: UnaryOp::Move,
                            op_span: span,
                            expr: Box::new(value),
                        }),
                        span,
                    }
                };
                CallArg {
                    vacant: p.vacant,
                    expr,
                    span,
                }
            })
            .collect();
        let call = Expr {
            kind: ExprKind::Call(CallExpr {
                callee: Box::new(set_callee(&operation.name, explicit.to_vec(), span)),
                args,
                span,
            }),
            span,
        };
        f.body = Block {
            stmts: vec![Stmt {
                kind: StmtKind::Expr {
                    expr: call,
                    semicolon: false,
                },
                span,
            }],
            span,
            invalid: false,
        };
        Ok(Some(expr_path(
            &self.instance(&f, Bindings::new(), span)?,
            span,
        )))
    }
}
