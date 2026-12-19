//! Bind each operator to one interface. Scalar expressions keep their original
//! syntax through MIR lowering. Other expressions use ordinary checked calls.
mod scalars;
use super::build::{take, Temporaries};
use super::literals::Literal;
use super::*;
use crate::frontend::check::is_place_expr;
use registry::same_type;
pub(super) use scalars::{direct, inline_call, wrapper};

#[derive(Default)]
pub(super) struct Operators {
    names: BTreeMap<Operator, String>,
    checked: BTreeSet<(Operator, PrimitiveType)>,
}

pub(super) fn primitive_signature(op: Operator, inputs: &[Type]) -> bool {
    let Some(Type {
        kind: TypeKind::Primitive(first),
        ..
    }) = inputs.first()
    else {
        return false;
    };
    scalars::supports(op, *first)
        && inputs
            .iter()
            .all(|t| matches!(t.kind, TypeKind::Primitive(p) if p == *first))
}

pub(super) fn builtin(name: &str) -> bool {
    name.starts_with("<builtin:")
}

pub(super) fn builtin_callee(expr: &Expr) -> Option<&str> {
    let name = &expr_name(expr)?.segments.first()?.name;
    builtin(name).then_some(name)
}

pub(super) fn comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    )
}

impl Operators {
    pub(super) fn collect(file: &mut File) -> Result<Self, Vec<Diagnostic>> {
        let mut names = BTreeMap::new();
        let mut signatures = Vec::new();
        for item in &file.items {
            let ItemKind::Interface(decl) = &item.kind else {
                continue;
            };
            let f = &decl.function;
            let Some(selector) = &f.selector else {
                continue;
            };
            let Some(op) = selector.operator else {
                continue;
            };
            names.insert(op, f.name.clone());
            validate(decl, op).map_err(|e| vec![e])?;
            scalars::signatures(op, f, &mut signatures);
        }
        file.items.extend(signatures);
        Ok(Self {
            names,
            ..Self::default()
        })
    }
}

fn validate(decl: &InterfaceDef, op: Operator) -> Outcome<()> {
    let f = &decl.function;
    let inputs = f.params.len();
    let assignment = matches!(op, Operator::Compound(_));
    let dependency = (!assignment).then_some(inputs);
    if f.generics.len() != inputs + usize::from(!assignment)
        || decl.determined_from != dependency
        || f.generics.iter().any(|p| !p.bounds.is_empty())
    {
        let expected = match op {
            Operator::Unary(_) => "<T -> O>",
            Operator::Binary(_) => "<L, R -> O>",
            Operator::Compound(_) => "<L, R>",
        };
        return Err(error(
            f.name_span,
            format!(
                "operator `{}` requires interface parameters `{expected}`",
                op.spelling()
            ),
        ));
    }
    for (i, p) in f.params.iter().enumerate() {
        let ty = named(&f.generics[i].name, vec![], p.span);
        let (ty, mode) = match op {
            Operator::Compound(_) if i == 0 => (reference(true, ty), "&mut "),
            Operator::Binary(b) if comparison(b) => (reference(false, ty), "&"),
            _ => (ty, ""),
        };
        if p.vacant || !same_type(&ty, &p.ty) {
            return Err(error(
                p.ty.span,
                format!(
                    "operator `{}` expects `{mode}{}` here",
                    op.spelling(),
                    f.generics[i].name
                ),
            ));
        }
    }
    let output = if assignment {
        primitive(PrimitiveType::Void, f.span)
    } else {
        named(&f.generics[inputs].name, vec![], f.span)
    };
    if !same_type(&output, &f.result) {
        return Err(error(
            f.result.span,
            if assignment {
                "a compound assignment must return void"
            } else {
                "an operator must return its determined type"
            },
        ));
    }
    Ok(())
}

/// Borrow a comparison operand, keeping the value alive through the call.
fn borrowed(temps: &mut Temporaries, name: &str, value: Expr) -> Expr {
    build::unary(UnaryOp::Ref, temps.place(name, value))
}

fn dereference(expr: &mut Expr) -> Option<&mut Expr> {
    match &mut expr.kind {
        ExprKind::Paren(inner) => dereference(inner),
        ExprKind::Unary(UnaryExpr {
            op: UnaryOp::Deref,
            expr,
            ..
        }) => Some(expr),
        _ => None,
    }
}

struct Pair<'a> {
    op: Operator,
    site: Span,
    span: Span,
    left: &'a mut Expr,
    right: &'a mut Expr,
}

struct Selected {
    callee: Expr,
    result: Type,
}

enum Left {
    Value(Option<Type>),
    View { target: Box<Selected>, right: Type },
}

impl Pair<'_> {
    fn comparison(&self) -> bool {
        matches!(self.op, Operator::Binary(b) if comparison(b))
    }

    fn assignment(&self) -> bool {
        matches!(self.op, Operator::Compound(_))
    }

    fn boolean(&self) -> bool {
        self.comparison() || matches!(self.op, Operator::Binary(BinOp::And | BinOp::Or))
    }

    fn builtin_result(
        &self,
        [left, right]: [Option<Type>; 2],
        literals: [Option<Literal>; 2],
    ) -> Option<Type> {
        if self.assignment() {
            return right;
        }
        if self.boolean() {
            return Some(primitive(PrimitiveType::Bool, self.span));
        }
        let ty = if literals[0].is_some() && literals[1].is_none() {
            right.or(left)
        } else {
            left.or(right)
        }?;
        Some(if self.op == Operator::Binary(BinOp::Range) {
            named("Range", vec![ty], self.span)
        } else {
            ty
        })
    }
}

impl Elaborator {
    fn operator_target(
        &mut self,
        op: Operator,
        inputs: &[Option<Type>],
        literals: &[Option<Literal>],
        expected: Option<&Type>,
        span: Span,
        scope: &Scope,
    ) -> Outcome<Option<Selected>> {
        let Some(name) = self.operators.names.get(&op) else {
            return Ok(None);
        };
        let diverges = |ty: &Type| matches!(ty.kind, TypeKind::Primitive(PrimitiveType::Never));
        let scalar = inputs
            .iter()
            .flatten()
            .all(|t| matches!(t.kind, TypeKind::Primitive(_)));
        if inputs[0].as_ref().is_some_and(diverges)
            || scalar && inputs.iter().any(|t| t.as_ref().is_none_or(diverges))
        {
            return Ok(None);
        }
        let f = &self.functions[name];
        if let Some(kind) = direct(op, inputs, literals, expected) {
            // A blanket impl may overlap a primitive. Check uniqueness once
            // per concrete pair, then keep the original syntax for MIR.
            if !self.operators.checked.contains(&(op, kind)) {
                let mut args = vec![Some(primitive(kind, span)); inputs.len()];
                args.resize(f.generics.len(), None);
                self.registry.select_in(name, &args, &[], span)?;
                self.operators.checked.insert((op, kind));
            }
            if let Some(selections) = &mut self.selections {
                selections.targets.insert(span, f.name_span);
            }
            return Ok(None);
        }
        let f = f.clone();
        let mut args: Vec<_> = inputs
            .iter()
            .map(|t| t.clone().filter(|ty| !diverges(ty)))
            .collect();
        args.resize(f.generics.len(), None);
        if literals.iter().any(Option::is_some) {
            // Only a literal can take a width from the result. Never use
            // the result to disambiguate different outputs for one pair.
            if args.len() > inputs.len() {
                args[inputs.len()] = expected.cloned();
            }
            if let Some(solved) =
                self.registry
                    .literal_inputs(&f, &args, literals, &scope.assumptions, span)?
            {
                for (i, literal) in literals.iter().enumerate() {
                    if literal.is_some() {
                        args[i] = Some(solved[i].clone());
                    }
                }
            }
        }
        if let Some(output) = args.get_mut(inputs.len()) {
            *output = None;
        }
        if scalar && !self.registry.has_overload(name, &args, span)? {
            return Ok(None);
        }
        let mut env = f
            .generics
            .iter()
            .zip(args)
            .filter_map(|(p, t)| t.map(|t| (p.name.clone(), t)))
            .collect();
        self.specializations.require_current();
        let callee = self
            .resolve_callable_target(&f, &mut env, scope, span, span, &Bindings::new())
            .map_err(|e| e.with_note(format!("while resolving operator `{}`", op.spelling())))?;
        if builtin_callee(&callee).is_some() {
            return Ok(None);
        }
        Ok(Some(Selected {
            callee,
            result: substitute(&f.result, &env),
        }))
    }

    pub(super) fn unary_operator(
        &mut self,
        e: &mut Expr,
        s: &mut Scope,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        let ExprKind::Unary(u) = &mut e.kind else {
            unreachable!()
        };
        let hint = expected.filter(|t| matches!(t.kind, TypeKind::Primitive(p) if p.is_numeric()));
        let ty = self.expr(&mut u.expr, s, hint)?;
        if let Some(selected) = self.operator_target(
            Operator::Unary(u.op),
            std::slice::from_ref(&ty),
            &[s.literal(&u.expr)],
            expected,
            u.op_span,
            s,
        )? {
            *e = build::call(
                selected.callee,
                vec![build::argument(take(&mut u.expr), false)],
                e.span,
            );
            return Ok(Some(selected.result));
        }
        Ok(if u.op == UnaryOp::Not {
            Some(primitive(PrimitiveType::Bool, e.span))
        } else {
            ty
        })
    }

    // Borrowing *view passes the view to its ordinary dispatch adapter.
    // The erased value itself cannot be copied or moved.
    fn left_operand(
        &mut self,
        pair: &mut Pair<'_>,
        scope: &mut Scope,
        expected: Option<&Type>,
        temps: &mut Temporaries,
    ) -> Outcome<Left> {
        if !pair.comparison() && !pair.assignment() {
            let hint = expected.filter(|t| {
                !pair.boolean() && matches!(t.kind, TypeKind::Primitive(p) if p.is_numeric())
            });
            return self.expr(pair.left, scope, hint).map(Left::Value);
        }
        let Some(expr) = dereference(pair.left) else {
            return self.expr(pair.left, scope, None).map(Left::Value);
        };
        let Some(outer) = self.expr(expr, scope, None)? else {
            return Ok(Left::Value(None));
        };
        let Some(name) = self.operators.names.get(&pair.op) else {
            return Ok(Left::Value(expressions::deref_type(outer)));
        };
        let Some(dispatch) =
            self.views
                .dispatch(name, &outer, &[], &scope.assumptions, &self.registry)?
        else {
            return Ok(Left::Value(expressions::deref_type(outer)));
        };
        if !dispatch.generics.is_empty() {
            self.specializations.require_current();
        }
        let args = dispatch
            .generics
            .iter()
            .map(|p| named(&p.name, vec![], pair.site))
            .collect();
        let callee = set_callee(&dispatch.name, args, pair.site);
        *pair.left = self.views.receiver_argument(&outer, take(expr), temps);
        let right = &dispatch.params[1].ty;
        let right = match &right.kind {
            TypeKind::Reference { target, .. } if pair.comparison() => (**target).clone(),
            _ => right.clone(),
        };
        Ok(Left::View {
            target: Box::new(Selected {
                callee,
                result: dispatch.result,
            }),
            right,
        })
    }

    fn pair(
        &mut self,
        mut pair: Pair<'_>,
        s: &mut Scope,
        expected: Option<&Type>,
    ) -> Outcome<(Option<Type>, Option<Expr>)> {
        let mut temps = Temporaries::default();
        let (selected, mut a) = match self.left_operand(&mut pair, s, expected, &mut temps)? {
            Left::View { target, right } => {
                self.expr(pair.right, s, Some(&right))?;
                (*target, take(pair.left))
            }
            Left::Value(left) => {
                let hint = left
                    .as_ref()
                    .filter(|t| matches!(t.kind, TypeKind::Primitive(_)));
                let right = self.expr(pair.right, s, hint)?;
                let inputs = [left, right];
                let literals = [s.literal(pair.left), s.literal(pair.right)];
                let Some(target) =
                    self.operator_target(pair.op, &inputs, &literals, expected, pair.site, s)?
                else {
                    return Ok((pair.builtin_result(inputs, literals), None));
                };
                let value = take(pair.left);
                let a = if pair.assignment() {
                    build::unary(UnaryOp::RefMut, value)
                } else if pair.comparison() {
                    borrowed(&mut temps, "<left>", value)
                } else {
                    value
                };
                (target, a)
            }
        };
        let right = take(pair.right);
        let b = if pair.comparison() {
            if !is_place_expr(&right) {
                // Acquire the left loan before the right temporary is evaluated.
                a = temps.bind("<left-ref>", None, a);
            }
            borrowed(&mut temps, "<right>", right)
        } else {
            right
        };
        let call = build::call(
            selected.callee,
            vec![build::argument(a, false), build::argument(b, false)],
            pair.span,
        );
        Ok((Some(selected.result), Some(temps.finish(call))))
    }

    pub(super) fn binary_operator(
        &mut self,
        e: &mut Expr,
        s: &mut Scope,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        let ExprKind::Binary(b) = &mut e.kind else {
            unreachable!()
        };
        let (ty, call) = self.pair(
            Pair {
                op: Operator::Binary(b.op),
                site: b.op_span,
                span: e.span,
                left: &mut b.lhs,
                right: &mut b.rhs,
            },
            s,
            expected,
        )?;
        if let Some(expr) = call {
            *e = expr;
        }
        Ok(ty)
    }

    pub(super) fn assignment(
        &mut self,
        a: &mut AssignStmt,
        s: &mut Scope,
    ) -> Outcome<(Option<Type>, Option<Expr>)> {
        let Some(op) = a.op else {
            let left = self.expr(&mut a.target, s, None)?;
            return Ok((self.expr(&mut a.value, s, left.as_ref())?, None));
        };
        self.pair(
            Pair {
                op: Operator::Compound(op),
                site: a.op_span,
                span: a.span,
                left: &mut a.target,
                right: &mut a.value,
            },
            s,
            None,
        )
    }
}
