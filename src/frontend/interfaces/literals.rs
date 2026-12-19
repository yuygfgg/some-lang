//! A literal fixes a numeric family. Keep the width open until the other
//! operands and the expected output have constrained the operation.
use super::*;
use expressions::unbound;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Literal {
    Integer,
    Float,
}

impl Scope {
    // A let binding with no annotation can still receive a width from use.
    pub(super) fn literal(&self, e: &Expr) -> Option<Literal> {
        match &e.kind {
            ExprKind::Int(_) => Some(Literal::Integer),
            ExprKind::Float(_) => Some(Literal::Float),
            ExprKind::Path(p) if p.segments.len() == 1 => {
                self.locals.get(&p.segments[0].name)?.literal
            }
            ExprKind::Paren(inner) => self.literal(inner),
            ExprKind::Block(block) => self.block_literal(block),
            ExprKind::If(branch) => self.branch_literal(branch),
            ExprKind::Unary(u) if matches!(u.op, UnaryOp::Neg | UnaryOp::Pos | UnaryOp::BitNot) => {
                self.literal(&u.expr)
            }
            ExprKind::Binary(b)
                if !matches!(b.op, BinOp::Range | BinOp::And | BinOp::Or)
                    && !operators::comparison(b.op) =>
            {
                let family = self.literal(&b.lhs)?;
                (self.literal(&b.rhs)? == family).then_some(family)
            }
            _ => None,
        }
    }

    fn block_literal(&self, block: &Block) -> Option<Literal> {
        let [stmt] = &block.stmts[..] else {
            return None;
        };
        match &stmt.kind {
            StmtKind::Expr {
                expr,
                semicolon: false,
            } => self.literal(expr),
            _ => None,
        }
    }

    fn branch_literal(&self, branch: &IfExpr) -> Option<Literal> {
        let first = self.block_literal(&branch.then_branch)?;
        let second = match branch.else_branch.as_ref()? {
            ElseBranch::Block(block) => self.block_literal(block),
            ElseBranch::If(inner) => self.branch_literal(inner),
        }?;
        (first == second).then_some(first)
    }

    /// A declared slot fixes the width of the value placed in it. Keep a
    /// speculative operand hint separate from this type information.
    pub(super) fn constrain_literal(&mut self, expr: &Expr, ty: &Type) {
        let TypeKind::Primitive(kind) = ty.kind else {
            return;
        };
        let Some(path) = expr_name(expr) else {
            return;
        };
        let [var] = &path.segments[..] else {
            return;
        };
        if let Some(local) = self.locals.get_mut(&var.name) {
            if local.literal.is_some_and(|l| l.accepts(kind)) {
                *local = Local::new(Some(ty.clone()));
            }
        }
    }
}

impl Literal {
    pub(super) fn default_type(self) -> PrimitiveType {
        match self {
            Self::Integer => PrimitiveType::I64,
            Self::Float => PrimitiveType::F64,
        }
    }

    pub(super) fn accepts(self, p: PrimitiveType) -> bool {
        p.is_numeric()
            && matches!(p, PrimitiveType::F32 | PrimitiveType::F64) == (self == Self::Float)
    }
}

impl Registry {
    /// A bound on a generic impl can fix a width even when its input pattern
    /// names only a parameter. Use the ordinary solver for such obligations.
    pub(super) fn literal_inputs(
        &self,
        operation: &FnDef,
        args: &[Option<Type>],
        literals: &[Option<Literal>],
        scope: &[GenericParam],
        span: Span,
    ) -> Outcome<Option<Vec<Type>>> {
        let op = &operation.name;
        let mut open = args.to_vec();
        let mut slots = Vec::new();
        for (i, &kind) in literals.iter().enumerate() {
            if let Some(kind) = kind {
                open[i] = None;
                slots.push((i, kind));
            }
        }
        let select = |args: &[Option<Type>]| {
            let (_, types) = self.select_in(op, args, scope, span).ok()?;
            slots.iter().all(|&(i, literal)| {
                matches!(types[i].kind, TypeKind::Primitive(p) if literal.accepts(p))
            }).then_some(types)
        };
        let expected = args.get(literals.len()).and_then(Option::as_ref);
        if let Some(symbol) = operation.selector.as_ref().and_then(|s| s.operator) {
            if let Some(common) = operators::direct(symbol, args, literals, expected) {
                let mut matching = open.clone();
                for &(i, _) in &slots {
                    matching[i] = Some(primitive(common, span));
                }
                return self
                    .select_in(op, &matching, scope, span)
                    .map(|(_, types)| Some(types));
            }
        }
        if let Some(solved) = select(&open) {
            return Ok(Some(solved));
        }

        // Prefer the language defaults when multiple widths can apply.
        for &(i, kind) in &slots {
            open[i] = Some(primitive(kind.default_type(), span));
        }
        let expected = args.get(literals.len()).and_then(Option::as_ref);
        if let Some(symbol) = operation.selector.as_ref().and_then(|s| s.operator) {
            if let Some(common) = operators::direct(symbol, args, literals, expected) {
                let mut matching = open.clone();
                for &(i, _) in &slots {
                    matching[i] = Some(primitive(common, span));
                }
                return self
                    .select_in(op, &matching, scope, span)
                    .map(|(_, types)| Some(types));
            }
        }
        if let Some(solved) = select(&open) {
            return Ok(Some(solved));
        }

        // An operator has at most two inputs. Check the finite set of widths
        // only if neither contextual selection nor the defaults succeeded.
        let mut result = None;
        probe_widths(&slots, &mut open, span, &mut |candidate| {
            if let Some(types) = select(candidate) {
                if result.is_some() {
                    return Err(
                        error(span, format!("ambiguous numeric operands for `{op}`")).with_note(
                            "specify the operand type with an annotation or a numeric conversion",
                        ),
                    );
                }
                result = Some(types);
            }
            Ok(())
        })?;
        Ok(result)
    }
}

fn probe_widths(
    slots: &[(usize, Literal)],
    args: &mut [Option<Type>],
    span: Span,
    visit: &mut impl FnMut(&[Option<Type>]) -> Outcome<()>,
) -> Outcome<()> {
    let Some((&(index, kind), rest)) = slots.split_first() else {
        return visit(args);
    };
    for &p in PrimitiveType::ALL {
        if kind.accepts(p) {
            args[index] = Some(primitive(p, span));
            probe_widths(rest, args, span, visit)?;
        }
    }
    Ok(())
}

impl Elaborator {
    // Keep literal widths open until the other arguments and result have
    // contributed their types. An operation can then determine the missing
    // width, even through a bound on a generic forwarding function.
    pub(super) fn infer_literal_inputs(
        &self,
        f: &FnDef,
        literals: &BTreeMap<String, Literal>,
        env: &mut Bindings,
        scope: &Scope,
        span: Span,
    ) -> Outcome<()> {
        let mut goals = self.registry.requirements(&f.generics)?;
        if self.registry.operation(&f.name).is_some() {
            goals.push(registry::Requirement {
                op: f.name.clone(),
                args: f
                    .generics
                    .iter()
                    .map(|p| named(&p.name, vec![], span))
                    .collect(),
                excluded: false,
            });
        }
        let params = param_names(f);
        for goal in goals {
            let Some(operation) = self.registry.operation(&goal.op) else {
                continue;
            };
            if goal.excluded
                || operation
                    .selector
                    .as_ref()
                    .and_then(|s| s.operator)
                    .is_none()
            {
                continue;
            }
            let kinds: Vec<_> = goal
                .args
                .iter()
                .take(operation.params.len())
                .map(|ty| {
                    let var = registry::bare_name(ty)?;
                    if env.contains_key(var) {
                        None
                    } else {
                        literals.get(var).copied()
                    }
                })
                .collect();
            if kinds.iter().all(Option::is_none) {
                continue;
            }
            let args: Vec<_> = goal
                .args
                .iter()
                .map(|arg| (!unbound(arg, &params, env)).then(|| substitute(arg, env)))
                .collect();
            if let Some(solved) =
                self.registry
                    .literal_inputs(operation, &args, &kinds, &scope.assumptions, span)?
            {
                for ((arg, value), kind) in goal.args.iter().zip(solved).zip(kinds) {
                    if kind.is_some() {
                        registry::match_type(arg, &value, &params, env);
                    }
                }
            }
        }
        Ok(())
    }
}
