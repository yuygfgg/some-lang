use super::*;

pub(crate) const FRAME_NEXT: &str = "<generator:next>";

pub(crate) fn reserved(name: &str) -> bool {
    crate::types::prelude::source_declarations()
        .items
        .iter()
        .any(|i| match &i.kind {
            ItemKind::Interface(i) => i.function.name == name,
            ItemKind::InterfaceAlias(a) => a.name == name,
            ItemKind::Marker(m) => m.name == name,
            _ => false,
        })
}

impl Elaborator {
    pub(super) fn frame_next_function(
        &mut self,
        op: &FnDef,
        env: &Bindings,
        span: Span,
    ) -> Outcome<Expr> {
        let mut wrapper = op.clone();
        wrapper.name = format!("<next:{}>", type_key(&env[&op.generics[0].name]));
        wrapper.params[0].ty = substitute(&wrapper.params[0].ty, env);
        wrapper.result = substitute(&wrapper.result, env);
        wrapper.generics.clear();
        wrapper.selector = None;
        let call = Expr {
            span,
            kind: ExprKind::Call(CallExpr {
                span,
                callee: Box::new(expr_path(FRAME_NEXT, span)),
                args: vec![CallArg {
                    span,
                    vacant: false,
                    expr: build::unary(UnaryOp::Move, expr_path(&wrapper.params[0].name, span)),
                }],
            }),
        };
        wrapper.body.stmts = vec![Stmt {
            span,
            kind: StmtKind::Expr {
                expr: call,
                semicolon: false,
            },
        }];
        Ok(expr_path(
            &self.instance(&wrapper, Bindings::new(), span)?,
            span,
        ))
    }
    /// Resolve a named frame with the same generator instance as its constructor.
    pub(super) fn resolve_frames(&mut self, t: &mut Type, scope: &Scope) -> Outcome<()> {
        match &mut t.kind {
            TypeKind::Path(p) if p.segments.len() == 1 && p.segments[0].name == "Frame" => {
                let [arg] = p.segments[0].args.as_slice() else {
                    return Err(error(t.span, "Frame expects one generator declaration"));
                };
                let TypeKind::Path(gen) = &arg.kind else {
                    return Err(error(arg.span, "Frame requires a generator declaration"));
                };
                let [g] = gen.segments.as_slice() else {
                    return Err(error(arg.span, "unresolved generator in Frame"));
                };
                let Some(fun) = self
                    .functions
                    .get(&g.name)
                    .filter(|_| self.generators.contains(&g.name))
                    .cloned()
                else {
                    return Err(error(
                        arg.span,
                        format!("Frame requires a generator declaration, found `{}`", g.name),
                    ));
                };
                if g.args.len() != fun.generics.len() {
                    return Err(error(
                        arg.span,
                        format!(
                            "generator `{}` expects {} type arguments",
                            g.name,
                            fun.generics.len()
                        ),
                    ));
                }
                let mut env = Bindings::new();
                for (param, arg) in fun.generics.iter().zip(&g.args) {
                    env.insert(param.name.clone(), self.lower_ty(arg, scope)?);
                }
                let specialized = self.specializations.reference(&fun, false);
                let target = if specialized {
                    self.bound_function_target(&fun, &mut env, scope, t.span)?
                } else {
                    expr_path(&fun.name, t.span)
                };
                let name = &expr_name(&target).unwrap().segments[0].name;
                t.kind = frame_kind(&fun, name, &env, t.span)
                    .ok_or_else(|| error(t.span, "cannot infer generator type arguments"))?;
            }
            TypeKind::Path(p) | TypeKind::Dyn(p) => {
                for arg in p.segments.iter_mut().flat_map(|s| &mut s.args) {
                    self.resolve_frames(arg, scope)?;
                }
            }
            TypeKind::Reference { target, .. }
            | TypeKind::Slice(target)
            | TypeKind::InlineArray {
                element: target, ..
            } => self.resolve_frames(target, scope)?,
            TypeKind::Tuple(ts) => {
                for t in ts {
                    self.resolve_frames(t, scope)?;
                }
            }
            TypeKind::Function { params, result } => {
                for t in params {
                    self.resolve_frames(t, scope)?;
                }
                self.resolve_frames(result, scope)?;
            }
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn frame_kind(
    fun: &FnDef,
    target: &str,
    env: &Bindings,
    span: Span,
) -> Option<TypeKind> {
    let args = |params: &[GenericParam]| {
        params
            .iter()
            .map(|p| env.get(&p.name).cloned())
            .collect::<Option<Vec<_>>>()
    };
    let identity = named(&fun.name, args(&fun.generics)?, span);
    let arguments = if target == fun.name {
        args(&generics_with_hidden(&fun.generics))?
    } else {
        vec![]
    };
    Some(TypeKind::GeneratorFrame {
        identity: Box::new(identity),
        generator: target.into(),
        arguments,
        yielded: Box::new(substitute(&fun.result, env)),
    })
}
