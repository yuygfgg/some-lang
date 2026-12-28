use super::*;
use crate::types::RefMode;

pub(super) fn deref_type(ty: Type) -> Option<Type> {
    match ty.kind {
        TypeKind::Reference { target, .. } => Some(*target),
        TypeKind::Path(path) if path.segments[0].name == "Box" => {
            path.segments[0].args.first().cloned()
        }
        _ => None,
    }
}

// Preserve the owner of `&*x` and `&mut *x`. An erased box payload can
// only be borrowed through the active variant of its tag.
pub(super) fn reborrow_source(expr: &mut Expr) -> Option<(RefMode, &mut Expr)> {
    fn kind(mut expr: &mut Expr) -> &mut ExprKind {
        loop {
            match &mut expr.kind {
                ExprKind::Paren(inner) => expr = inner,
                other => return other,
            }
        }
    }
    let ExprKind::Unary(borrow) = kind(expr) else {
        return None;
    };
    let mode = match borrow.op {
        UnaryOp::Ref => RefMode::Shared,
        UnaryOp::RefMut => RefMode::Exclusive,
        _ => return None,
    };
    let ExprKind::Unary(UnaryExpr {
        op: UnaryOp::Deref,
        expr,
        ..
    }) = kind(&mut borrow.expr)
    else {
        return None;
    };
    Some((mode, expr))
}

pub(super) fn element_type(value: &Type) -> Option<Type> {
    match &value.kind {
        TypeKind::Reference { target, .. } => element_type(target),
        TypeKind::InlineArray { element, .. } | TypeKind::Slice(element) => {
            Some((**element).clone())
        }
        TypeKind::Path(p)
            if p.segments
                .last()
                .is_some_and(|s| matches!(s.name.as_str(), "Array" | "Range")) =>
        {
            p.segments.last()?.args.first().cloned()
        }
        _ => None,
    }
}

fn iteration_item(source: &Type, span: Span) -> Outcome<Option<Type>> {
    let (target, borrow) = match &source.kind {
        TypeKind::Reference { mutable, target } => (&**target, Some(*mutable)),
        _ => (source, None),
    };
    if let TypeKind::GeneratorFrame { yielded, .. } = &target.kind {
        if borrow != Some(true) {
            return Err(frames::invalid_loop_source(span));
        }
        return Ok(Some((**yielded).clone()));
    }
    Ok(element_type(target).map(|item| match borrow {
        Some(mutable) => reference(mutable, item),
        None => item,
    }))
}

fn merge_branch_types(first: Option<Type>, next: Option<Type>) -> Option<Type> {
    match first {
        Some(t) if is_never(&t) => next.or(Some(t)),
        _ => first.or(next),
    }
}

fn is_never(t: &Type) -> bool {
    matches!(t.kind, TypeKind::Primitive(PrimitiveType::Never))
}

pub(super) fn result_args(t: &Type) -> Option<&[Type; 2]> {
    let TypeKind::Path(p) = &t.kind else {
        return None;
    };
    let result = p.segments.last().filter(|s| s.name == "Result")?;
    result.args.as_slice().try_into().ok()
}

// A try operand can have only one known payload. Keep both constraints
// through parentheses, block tails and branch results.
#[derive(Clone, Copy, Default)]
pub(super) struct Expectation<'a> {
    pub value: Option<&'a Type>,
    pub infer_return: bool,
    pub nominal: Option<receivers::NominalHint<'a>>,
    pub operation: Option<(&'a FnDef, &'a Bindings)>,
    pub inputs: Option<&'a receivers::ReceiverInputs>,
    pub try_ok: Option<&'a Type>,
    pub try_error: Option<&'a Type>,
}

impl<'a> From<Option<&'a Type>> for Expectation<'a> {
    fn from(value: Option<&'a Type>) -> Self {
        Self {
            value,
            ..Self::default()
        }
    }
}

impl<'a> Expectation<'a> {
    fn returned(value: Option<&'a Type>) -> Self {
        Self {
            value,
            infer_return: value.is_none(),
            ..Self::default()
        }
    }

    // A diverging arm cannot constrain a sibling's result type.
    fn after(self, sibling: Option<&'a Type>) -> Self {
        Self {
            value: self.value.or_else(|| sibling.filter(|ty| !is_never(ty))),
            ..self
        }
    }
}

// A block prefix establishes the scope of its final expression. Only the
// final expression can need the result type of a sibling.
enum Tail<'a> {
    Checked(Option<Type>),
    Expr(&'a mut Expr),
    Pending(Vec<(Tail<'a>, Scope)>),
}

impl Tail<'_> {
    fn needs_context(&self, elab: &Elaborator, scope: &Scope) -> bool {
        match self {
            Self::Checked(_) => false,
            Self::Expr(e) => elab.needs_context(e, scope),
            Self::Pending(_) => true,
        }
    }

    fn infer(
        self,
        elab: &mut Elaborator,
        scope: &mut Scope,
        hint: Expectation<'_>,
    ) -> Outcome<Option<Type>> {
        match self {
            Self::Checked(t) => Ok(t),
            Self::Expr(e) => elab.expr(e, scope, hint),
            Self::Pending(arms) => {
                let mut result = None;
                for (tail, mut local) in arms {
                    let ty = tail.infer(elab, &mut local, hint.after(result.as_ref()))?;
                    result = merge_branch_types(result, ty);
                }
                Ok(result)
            }
        }
    }
}

// All branches have the same result type. When every live arm needs a
// hint, keep the bound arm scopes available to the enclosing expression.
#[derive(Default)]
struct Branches<'a> {
    result: Option<Type>,
    pending: Vec<(Tail<'a>, Scope)>,
}

impl<'a> Branches<'a> {
    fn add(
        &mut self,
        elab: &mut Elaborator,
        tail: Tail<'a>,
        mut scope: Scope,
        context: Expectation<'_>,
    ) -> Outcome<()> {
        if context.value.is_none() && tail.needs_context(elab, &scope) {
            self.pending.push((tail, scope));
        } else {
            let ty = tail.infer(elab, &mut scope, context)?;
            self.result = merge_branch_types(self.result.take(), ty);
        }
        Ok(())
    }

    fn finish(
        self,
        elab: &mut Elaborator,
        operand: Option<Type>,
        scope: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Tail<'a>> {
        let mut result = self.result;
        let never = operand.filter(is_never);
        if !self.pending.is_empty() {
            let pending = Tail::Pending(self.pending);
            let hint = context.after(result.as_ref());
            if hint.value.is_none() && never.is_none() {
                return Ok(pending);
            }
            let ty = pending.infer(elab, scope, hint)?;
            result = merge_branch_types(result, ty);
        }
        Ok(Tail::Checked(
            never.or(result).or_else(|| context.value.cloned()),
        ))
    }
}

fn discarded_type(value: Option<&Type>, span: Span) -> Type {
    value
        .filter(|t| is_never(t))
        .cloned()
        .unwrap_or_else(|| primitive(PrimitiveType::Void, span))
}

fn constructor_arguments(path: &Expr, scope: &Scope) -> Vec<Type> {
    let ExprKind::Generic(generic) = &path.kind else {
        return Vec::new();
    };
    generic
        .args
        .iter()
        .map(|argument| substitute(argument, &scope.substitutions))
        .collect()
}

impl Elaborator {
    pub(super) fn fields_env(&self, t: &Type) -> Bindings {
        let TypeKind::Path(p) = &t.kind else {
            return Bindings::new();
        };
        let Some(s) = p.segments.last() else {
            return Bindings::new();
        };
        let params = self
            .records
            .get(&s.name)
            .map(|r| &r.generics)
            .or_else(|| self.enums.get(&s.name).map(|r| &r.generics));
        let Some(params) = params else {
            return Bindings::new();
        };
        params
            .iter()
            .zip(&s.args)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect()
    }
    // A selector can stand in for a missing callable field. Plain field
    // access must instead report the missing name before checking bounds
    // on the enclosing call.
    pub(super) fn field_type(&self, t: &Type, field: &FieldName, scope: &Scope) -> Option<Type> {
        self.project_field(t, field, scope).ok().flatten()
    }

    fn project_field(&self, t: &Type, field: &FieldName, scope: &Scope) -> Outcome<Option<Type>> {
        match (&t.kind, field) {
            (TypeKind::Tuple(ts), FieldName::Index { index, .. }) => {
                Ok(ts.get(*index as usize).cloned())
            }
            (TypeKind::Path(p), FieldName::Named { name, span }) => {
                let Some(r) = p.segments.last().and_then(|s| self.records.get(&s.name)) else {
                    return Ok(None);
                };
                let f = r.fields.iter().find(|f| f.name == *name).ok_or_else(|| {
                    error(
                        *span,
                        format!("type `{}` has no field named `{name}`", r.name),
                    )
                })?;
                let mut env = self.fields_env(t);
                self.registry
                    .check_bounds_in(&r.generics, &mut env, &scope.assumptions, t.span)?;
                Ok(Some(substitute(&f.ty, &env)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn bind_pattern(
        &mut self,
        p: &mut Pattern,
        value: Option<Type>,
        scope: &mut Scope,
    ) -> Outcome<()> {
        match &mut p.kind {
            PatternKind::Binding { name, .. } => {
                scope.locals.insert(name.clone(), Local::new(value));
            }
            PatternKind::Tuple(parts) => {
                for (i, p) in parts.iter_mut().enumerate() {
                    let t = value.as_ref().and_then(|t| {
                        if let TypeKind::Tuple(ts) = &t.kind {
                            ts.get(i).cloned()
                        } else {
                            None
                        }
                    });
                    self.bind_pattern(p, t, scope)?;
                }
            }
            PatternKind::Struct { fields, path } => {
                self.lower_pattern_path(path, value.as_ref(), scope)?;
                for f in fields {
                    let t = value.as_ref().and_then(|t| {
                        self.field_type(
                            t,
                            &FieldName::Named {
                                name: f.name.clone(),
                                span: f.span,
                            },
                            scope,
                        )
                    });
                    self.bind_pattern(&mut f.pattern, t, scope)?;
                }
            }
            PatternKind::Variant { path, payload } => {
                let view = value.as_ref().and_then(|t| {
                    if let TypeKind::Reference { mutable, target } = &t.kind {
                        Some((*mutable, &**target))
                    } else {
                        None
                    }
                });
                let base = view.map(|v| v.1).or(value.as_ref());
                let mut env = base.map(|t| self.fields_env(t)).unwrap_or_default();
                if let Some(en) = path.segments.first().and_then(|p| self.enums.get(&p.name)) {
                    self.registry
                        .check_bounds_in(&en.generics, &mut env, &scope.assumptions, p.span)
                        .ok();
                }
                let variant = path
                    .segments
                    .first()
                    .and_then(|s| self.enums.get(&s.name))
                    .and_then(|e| {
                        e.variants
                            .iter()
                            .find(|v| Some(&v.name) == path.segments.last().map(|s| &s.name))
                    })
                    .cloned();
                self.lower_pattern_path(path, base, scope)?;
                for (i, p) in payload.iter_mut().flatten().enumerate() {
                    let t = variant
                        .as_ref()
                        .and_then(|v| {
                            if let VariantPayload::Tuple(ts) = &v.payload {
                                ts.get(i)
                            } else {
                                None
                            }
                        })
                        .map(|t| substitute(t, &env));
                    let t = if let Some((m, _)) = view {
                        t.map(|t| reference(m, t))
                    } else {
                        t
                    };
                    self.bind_pattern(p, t, scope)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    pub(super) fn block<'a>(
        &mut self,
        block: &mut Block,
        parent: &mut Scope,
        expected: impl Into<Expectation<'a>>,
    ) -> Outcome<Option<Type>> {
        let mut scope = parent.clone();
        let context = expected.into();
        self.block_tail(block, &mut scope, context)?
            .infer(self, &mut scope, context)
    }

    fn expression_tail<'a>(
        &mut self,
        e: &'a mut Expr,
        scope: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Tail<'a>> {
        match e {
            Expr {
                kind: ExprKind::Paren(inner),
                ..
            } => self.expression_tail(inner, scope, context),
            Expr {
                kind: ExprKind::Block(b) | ExprKind::UnsafeBlock(b),
                ..
            } => self.block_tail(b, scope, context),
            Expr {
                kind: ExprKind::If(i),
                ..
            } => self.if_tail(i, scope, context),
            Expr {
                kind: ExprKind::Match(m),
                ..
            } => self.match_tail(m, scope, context),
            e => Ok(Tail::Expr(e)),
        }
    }

    fn block_tail<'a>(
        &mut self,
        block: &'a mut Block,
        scope: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Tail<'a>> {
        let Some((last, prefix)) = block.stmts.split_last_mut() else {
            return Ok(Tail::Checked(Some(primitive(
                PrimitiveType::Void,
                block.span,
            ))));
        };
        for stmt in prefix {
            self.statement(stmt, scope)?;
        }
        match last {
            Stmt {
                kind:
                    StmtKind::Expr {
                        expr,
                        semicolon: false,
                    },
                ..
            } => self.expression_tail(expr, scope, context),
            Stmt {
                kind: StmtKind::Block(b),
                ..
            } => self.block_tail(b, scope, context),
            stmt => self.statement(stmt, scope).map(Tail::Checked),
        }
    }

    fn statement(&mut self, stmt: &mut Stmt, scope: &mut Scope) -> Outcome<Option<Type>> {
        Ok(match &mut stmt.kind {
            StmtKind::Let(s) => {
                let hint = s.ty.as_ref().map(|t| substitute(t, &scope.substitutions));
                let value = if let Some(e) = &mut s.init {
                    if let Some(ty) = &hint {
                        scope.constrain_literal(e, ty);
                    }
                    self.expr(e, scope, hint.as_ref())?
                } else {
                    None
                };
                let effect = discarded_type(value.as_ref(), stmt.span);
                if let (None, PatternKind::Binding { name, .. }) = (&s.ty, &s.pattern.kind) {
                    let literal = s.init.as_ref().and_then(|e| scope.literal(e));
                    scope.locals.insert(
                        name.clone(),
                        Local {
                            literal,
                            ..Local::new(value)
                        },
                    );
                } else {
                    self.bind_pattern(&mut s.pattern, hint.or(value), scope)?;
                }
                if let Some(t) = &mut s.ty {
                    *t = self.lower_ty(t, scope)?;
                }
                Some(effect)
            }
            StmtKind::Assign(s) => {
                let (value, call) = self.assignment(s, scope)?;
                if let Some(expr) = call {
                    stmt.kind = StmtKind::Expr {
                        expr,
                        semicolon: true,
                    };
                }
                Some(discarded_type(value.as_ref(), stmt.span))
            }
            StmtKind::Return(value) => {
                if let Some(e) = value {
                    let hint = scope.result.clone();
                    let actual = self.expr(e, scope, Expectation::returned(hint.as_ref()))?;
                    if hint.is_none() && self.closure_returns.value.is_none() {
                        self.closure_returns.value = actual.filter(|t| !is_never(t));
                    }
                }
                Some(primitive(PrimitiveType::Never, stmt.span))
            }
            StmtKind::Yield(Some(e)) => {
                let hint = scope.yielded.clone();
                let value = self.expr(e, scope, hint.as_ref())?;
                Some(discarded_type(value.as_ref(), stmt.span))
            }
            StmtKind::Drop(e) => {
                let value = self.expr(e, scope, None)?;
                Some(discarded_type(value.as_ref(), stmt.span))
            }
            StmtKind::Expr { expr, .. } => {
                let value = self.expr(expr, scope, None)?;
                Some(discarded_type(value.as_ref(), stmt.span))
            }
            StmtKind::Block(b) => self.block(b, scope, None)?,
            StmtKind::Break | StmtKind::Continue => {
                Some(primitive(PrimitiveType::Never, stmt.span))
            }
            StmtKind::Yield(None) => Some(primitive(PrimitiveType::Void, stmt.span)),
            StmtKind::Invalid => None,
        })
    }

    fn if_tail<'a>(
        &mut self,
        i: &'a mut IfExpr,
        scope: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Tail<'a>> {
        let condition = self.expr(&mut i.condition, scope, None)?;
        let Some(other) = &mut i.else_branch else {
            self.block(&mut i.then_branch, scope, context)?;
            return Ok(Tail::Checked(Some(discarded_type(
                condition.as_ref(),
                i.span,
            ))));
        };
        let mut branches = Branches::default();
        let mut first = scope.clone();
        let then = self.block_tail(&mut i.then_branch, &mut first, context)?;
        branches.add(self, then, first, context)?;
        let mut second = scope.clone();
        let otherwise = match other {
            ElseBranch::Block(b) => self.block_tail(b, &mut second, context)?,
            ElseBranch::If(i) => self.if_tail(i, &mut second, context)?,
        };
        branches.add(self, otherwise, second, context)?;
        branches.finish(self, condition, scope, context)
    }

    fn match_tail<'a>(
        &mut self,
        m: &'a mut MatchExpr,
        scope: &mut Scope,
        context: Expectation<'_>,
    ) -> Outcome<Tail<'a>> {
        let operand = self.expr(&mut m.operand, scope, None)?;
        let mut branches = Branches::default();
        for arm in &mut m.arms {
            let mut local = scope.clone();
            self.bind_pattern(&mut arm.pattern, operand.clone(), &mut local)?;
            let tail = self.expression_tail(&mut arm.body, &mut local, context)?;
            branches.add(self, tail, local, context)?;
        }
        branches.finish(self, operand, scope, context)
    }

    // Keep the recursive dispatch small. A chain can span the full syntax
    // tree depth, even when each operand needs only a primitive type.
    pub(super) fn expr<'a>(
        &mut self,
        e: &mut Expr,
        s: &mut Scope,
        context: impl Into<Expectation<'a>>,
    ) -> Outcome<Option<Type>> {
        let context = context.into();
        let expected = context.value;
        let span = e.span;
        let t = match &mut e.kind {
            ExprKind::Int(_) => Ok(Some(
                expected
                    .filter(|t| matches!(t.kind, TypeKind::Primitive(p) if literals::Literal::Integer.accepts(p)))
                    .cloned()
                    .unwrap_or_else(|| primitive(PrimitiveType::I64, span)),
            )),
            ExprKind::Float(_) => Ok(Some(
                expected
                    .filter(|t| {
                        matches!(
                            t.kind,
                            TypeKind::Primitive(PrimitiveType::F32 | PrimitiveType::F64)
                        )
                    })
                    .cloned()
                    .unwrap_or_else(|| primitive(PrimitiveType::F64, span)),
            )),
            ExprKind::Bool(_) => Ok(Some(primitive(PrimitiveType::Bool, span))),
            ExprKind::String(_) => Ok(Some(reference(
                false,
                ty(
                    TypeKind::Slice(Box::new(primitive(PrimitiveType::U8, span))),
                    span,
                ),
            ))),
            ExprKind::Path(_) | ExprKind::Generic(_) => self.path_expr(e, s, expected),
            ExprKind::Paren(inner) => self.expr(inner, s, context),
            ExprKind::Tuple(parts) if parts.is_empty() => {
                Ok(Some(primitive(PrimitiveType::Void, span)))
            }
            ExprKind::Tuple(parts) => self.tuple_expr(parts, s, expected, span),
            ExprKind::Array(parts) => self.array_expr(parts, s, context, span),
            ExprKind::Record(r) => self.record_expr(r, s, expected, span),
            ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => self.block(b, s, context),
            ExprKind::Proof(_, None) => Ok(Some(primitive(PrimitiveType::Void, span))),
            ExprKind::Proof(_, Some(condition)) => {
                let expected = primitive(PrimitiveType::Bool, condition.span);
                let value = self.expr(condition, s, Some(&expected))?;
                Ok(Some(discarded_type(value.as_ref(), span)))
            }
            ExprKind::If(i) => self.if_tail(i, s, context)?.infer(self, s, context),
            ExprKind::Match(m) => self.match_tail(m, s, context)?.infer(self, s, context),
            ExprKind::While(w) => self.while_expr(w, s, span),
            ExprKind::For(f) => {
                if let Some(block) = self.for_expr(f, s)? {
                    e.kind = ExprKind::Block(block);
                    return Ok(Some(primitive(PrimitiveType::Void, span)));
                }
                Ok(Some(primitive(PrimitiveType::Void, span)))
            }
            ExprKind::Closure(c) => self.closure_expr(c, s, expected, span),
            ExprKind::Unary(u) if matches!(u.op, UnaryOp::Neg | UnaryOp::Pos | UnaryOp::Not | UnaryOp::BitNot) =>
                self.unary_operator(e, s, expected),
            ExprKind::Unary(_) => self.unary_expr(e, s, expected),
            ExprKind::Binary(_) => self.binary_operator(e, s, expected),
            ExprKind::Call(_) => self.call(e, s, context),
            ExprKind::Field(f) => self.field_expr(f, s),
            ExprKind::Index(i) => self.index_expr(i, s),
            ExprKind::Slice(i) => self.slice_expr(i, s, span),
            ExprKind::Cast(c) => self.cast_expr(c, s, span),
            ExprKind::Try(inner) => self.try_expr(inner, s, expected, span),
            ExprKind::Invalid => Ok(None),
        }?;
        self.finish_expr(e, s, t, expected)
    }

    /// MIR reborrows exclusive parameters at calls. A dynamic view is a
    /// tagged value by then, so reborrow its payload before erasing the type.
    pub(super) fn argument<'a>(
        &mut self,
        expr: &mut Expr,
        scope: &mut Scope,
        context: impl Into<Expectation<'a>>,
        formal: Option<&Type>,
        receiver: Option<&Option<Type>>,
    ) -> Outcome<Option<Type>> {
        let context = context.into();
        let hint = context.value;
        // The declaration controls the calling convention. A value parameter
        // T still consumes its argument when T is an exclusive view.
        let reborrow = formal.or(hint).and_then(dynamic::borrow_mode) == Some(RefMode::Exclusive)
            && crate::frontend::check::place_root_path(expr)
                .and_then(|(_, name)| scope.locals.get(name))
                .is_some_and(|local| local.parameter);
        let actual = match receiver {
            // Selector lookup or callback inference already visited this
            // argument. Its type can still be unknown.
            Some(ty) => ty.clone(),
            None if reborrow => self.expr(expr, scope, None)?,
            None => self.expr(expr, scope, context)?,
        };
        if !reborrow {
            return Ok(actual);
        }
        if let Some(owner) = &actual {
            if dynamic::borrow_mode(owner) == Some(RefMode::Exclusive) {
                let dest = hint.unwrap_or(owner);
                *expr = self.views.borrow_payload(
                    build::take(expr),
                    owner,
                    dest,
                    &scope.assumptions,
                    &self.registry,
                )?;
                return Ok(Some(dest.clone()));
            }
            if matches!(owner.kind, TypeKind::Reference { mutable: true, .. }) {
                let value = build::unary(UnaryOp::Deref, build::take(expr));
                *expr = build::unary(UnaryOp::RefMut, value);
            }
        }
        self.finish_expr(expr, scope, actual, hint)
    }

    fn finish_expr(
        &mut self,
        e: &mut Expr,
        s: &Scope,
        mut t: Option<Type>,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        if let Some(t) = &mut t {
            self.resolve_frames(t, s)?;
        }
        if let (Some(actual), Some(expected)) = (&t, expected) {
            if self
                .views
                .coerce(e, actual, expected, &s.assumptions, &self.registry)?
            {
                self.specializations.require_current();
                return Ok(Some(expected.clone()));
            }
        }
        Ok(t)
    }

    fn path_expr(
        &mut self,
        e: &mut Expr,
        s: &mut Scope,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        let unit_enum = expr_name(e).and_then(|p| match p.segments.as_slice() {
            [n, v] => self
                .enums
                .get(&n.name)
                .filter(|en| {
                    en.variants.iter().any(|var| {
                        var.name == v.name && matches!(var.payload, VariantPayload::Unit)
                    })
                })
                .cloned(),
            _ => None,
        });
        let Some(en) = unit_enum else {
            return self.named_value(e, s, expected);
        };
        let explicit = constructor_arguments(e, s);
        let constructor =
            constructors::Constructor::new(&en.name, &en.generics, &explicit, expected, e.span)?;
        constructor.finish(self, s, e, e.span)
    }

    fn tuple_expr(
        &mut self,
        parts: &mut [Expr],
        s: &mut Scope,
        expected: Option<&Type>,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let mut ts = Vec::new();
        for (i, part) in parts.iter_mut().enumerate() {
            let hint = expected.and_then(|t| {
                if let TypeKind::Tuple(ts) = &t.kind {
                    ts.get(i)
                } else {
                    None
                }
            });
            if let Some(t) = self.expr(part, s, hint)? {
                ts.push(t);
            }
        }
        Ok((ts.len() == parts.len()).then(|| ty(TypeKind::Tuple(ts), span)))
    }

    fn array_expr(
        &mut self,
        parts: &mut [Expr],
        s: &mut Scope,
        context: Expectation<'_>,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let mut element = context.value.and_then(element_type);
        // A later element can supply the type needed to specialize an
        // earlier call. Only postpone elaboration, never evaluation.
        let count = parts.len();
        let mut deferred = Vec::new();
        let mut diverging = None;
        for part in parts.iter_mut() {
            let mut local = matches!(
                crate::frontend::check::strip_parens(part).kind,
                ExprKind::Block(_) | ExprKind::UnsafeBlock(_)
            )
            .then(|| s.clone());
            let scope = local.as_mut().unwrap_or(s);
            let tail = self.expression_tail(part, scope, element.as_ref().into())?;
            if element.is_none() && tail.needs_context(self, scope) {
                deferred.push((tail, local));
                continue;
            }
            let actual = tail.infer(self, scope, element.as_ref().into())?;
            if actual.as_ref().is_some_and(is_never) {
                diverging = actual;
            } else {
                element = element.or(actual);
            }
        }
        // Prefer the actual element type for interface selection. Only
        // consult the operation result if no item can supply that type.
        let mut array = context.value.cloned();
        if element.is_none() && !deferred.is_empty() {
            if let Some((op, known)) = context.operation {
                array = self
                    .registry
                    .receiver_hint(op, known, |ty, _| match &ty.kind {
                        TypeKind::Path(path) => {
                            path.segments.last().is_some_and(|s| s.name == "Array")
                        }
                        TypeKind::InlineArray { length, .. } => length.value == Some(count as u128),
                        _ => false,
                    });
                element = array.as_ref().and_then(element_type);
            }
        }
        for (tail, mut local) in deferred {
            let actual = tail.infer(self, local.as_mut().unwrap_or(s), element.as_ref().into())?;
            element = element.or(actual);
        }
        Ok(array.or_else(|| element.or(diverging).map(|t| named("Array", vec![t], span))))
    }

    fn record_expr(
        &mut self,
        r: &mut RecordExpr,
        s: &mut Scope,
        expected: Option<&Type>,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let name = expr_name(&r.path)
            .and_then(|p| p.segments.first())
            .map(|p| p.name.clone());
        let Some(def) = name.and_then(|n| self.records.get(&n).cloned()) else {
            for field in &mut r.fields {
                self.expr(&mut field.value, s, None)?;
            }
            return Ok(None);
        };
        let explicit = constructor_arguments(&r.path, s);
        let mut constructor =
            constructors::Constructor::new(&def.name, &def.generics, &explicit, expected, span)?;
        for field in &mut r.fields {
            let declared = def
                .fields
                .iter()
                .find(|d| d.name == field.name)
                .map(|d| &d.ty);
            constructor.field(self, &mut field.value, declared, s)?;
        }
        let result = constructor.finish(self, s, &mut r.path, span)?;
        Ok(result.or_else(|| expected.cloned()))
    }

    fn while_expr(
        &mut self,
        w: &mut WhileExpr,
        s: &mut Scope,
        span: Span,
    ) -> Outcome<Option<Type>> {
        self.expr(&mut w.condition, s, None)?;
        self.block(&mut w.body, s, None)?;
        Ok(Some(primitive(PrimitiveType::Void, span)))
    }

    fn for_expr(&mut self, f: &mut ForExpr, s: &mut Scope) -> Outcome<Option<Block>> {
        let source = self.expr(&mut f.iter, s, None)?;
        let item = match &source {
            Some(t) => iteration_item(t, f.iter.span)?,
            None => None,
        };
        if let Some(cursor) = source.filter(|t| {
            item.is_none() && matches!(t.kind, TypeKind::Reference { mutable: true, .. })
        }) {
            return self.cursor_loop(f, cursor, s).map(Some);
        }
        let mut sc = s.clone();
        self.bind_pattern(&mut f.pattern, item, &mut sc)?;
        self.block(&mut f.body, &mut sc, None)?;
        Ok(None)
    }

    fn closure_expr(
        &mut self,
        c: &mut ClosureExpr,
        s: &mut Scope,
        expected: Option<&Type>,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let mut sc = s.clone();
        for outer in sc.locals.values_mut() {
            outer.parameter = false;
        }
        for cap in &mut c.captures {
            let hint = cap.ty.as_ref().map(|t| substitute(t, &s.substitutions));
            let actual = self.expr(&mut cap.init, s, hint.as_ref())?;
            sc.locals
                .insert(cap.name.clone(), Local::new(hint.or(actual)));
            if let Some(t) = &mut cap.ty {
                *t = self.lower_ty(t, s)?;
            }
        }
        let signature = expected.and_then(|t| {
            if let TypeKind::Function { params, result } = &t.kind {
                Some((params, &**result))
            } else {
                None
            }
        });
        let mut params = Vec::new();
        for (i, p) in c.params.iter_mut().enumerate() {
            let t =
                p.ty.as_ref()
                    .map(|t| substitute(t, &s.substitutions))
                    .or_else(|| signature.and_then(|(ps, _)| ps.get(i).cloned()));
            sc.locals
                .insert(p.name.clone(), Local::parameter(t.clone()));
            if let Some(t) = t {
                params.push(t);
            }
            if let Some(t) = &mut p.ty {
                *t = self.lower_ty(t, s)?;
            }
        }
        sc.result = signature
            .filter(|(_, t)| !matches!(t.kind, TypeKind::Invalid))
            .map(|(_, t)| t.clone());
        let hint = sc.result.clone();
        let outer = std::mem::take(&mut self.closure_returns);
        let body = self.expr(&mut c.body, &mut sc, Expectation::returned(hint.as_ref()));
        let returns = std::mem::replace(&mut self.closure_returns, outer);
        let ret = merge_branch_types(body?, returns.value);
        Ok(ret.filter(|_| params.len() == c.params.len()).map(|r| {
            ty(
                TypeKind::Function {
                    params,
                    result: Box::new(r),
                },
                span,
            )
        }))
    }

    fn unary_expr(
        &mut self,
        expr: &mut Expr,
        s: &mut Scope,
        expected: Option<&Type>,
    ) -> Outcome<Option<Type>> {
        let span = expr.span;
        if let Some((mode, source)) = reborrow_source(expr) {
            let Some(owner) = self.expr(source, s, None)? else {
                return Ok(None);
            };
            let Some(target) = deref_type(owner.clone()) else {
                return Ok(None);
            };
            let dynamic = matches!(target.kind, TypeKind::Dyn(_));
            let result = reference(mode == RefMode::Exclusive, target);
            if !dynamic {
                return Ok(Some(result));
            }
            let dest = expected
                .filter(|t| dynamic::borrow_mode(t) == dynamic::borrow_mode(&result))
                .unwrap_or(&result);
            *expr = self.views.borrow_payload(
                build::take(source),
                &owner,
                dest,
                &s.assumptions,
                &self.registry,
            )?;
            return Ok(Some(dest.clone()));
        }
        let ExprKind::Unary(u) = &mut expr.kind else {
            unreachable!()
        };
        let borrow = matches!(u.op, UnaryOp::Ref | UnaryOp::RefMut);
        let borrowed_literal = u.op == UnaryOp::Ref
            && matches!(
                crate::frontend::check::strip_parens(&u.expr).kind,
                ExprKind::Array(_)
            );
        let hint = expected.and_then(|t| match &t.kind {
            TypeKind::Reference { target, .. }
                if borrow && !matches!(target.kind, TypeKind::Dyn(_)) =>
            {
                Some(&**target)
            }
            _ => None,
        });
        let inner = self.expr(&mut u.expr, s, hint)?;
        Ok(match u.op {
            UnaryOp::Ref if borrowed_literal => inner
                .as_ref()
                .and_then(element_type)
                .map(|t| reference(false, ty(TypeKind::Slice(Box::new(t)), span))),
            UnaryOp::Ref | UnaryOp::RefMut => inner.map(|t| reference(u.op == UnaryOp::RefMut, t)),
            UnaryOp::Deref => {
                let target = inner.and_then(deref_type);
                if target
                    .as_ref()
                    .is_some_and(|ty| matches!(ty.kind, TypeKind::Dyn(_)))
                {
                    return Err(error(
                        span,
                        "borrow the interface payload with `&*owner` or `&mut *owner`",
                    ));
                }
                target
            }
            _ => inner,
        })
    }

    fn field_expr(&mut self, f: &mut FieldExpr, s: &mut Scope) -> Outcome<Option<Type>> {
        let Some(base) = self.expr(&mut f.base, s, None)? else {
            return Ok(None);
        };
        self.project_field(&base, &f.field, s)
    }

    fn index_expr(&mut self, i: &mut IndexExpr, s: &mut Scope) -> Outcome<Option<Type>> {
        let t = self.expr(&mut i.base, s, None)?;
        self.expr(&mut i.index, s, None)?;
        Ok(t.as_ref().and_then(element_type))
    }

    fn slice_expr(
        &mut self,
        i: &mut SliceExpr,
        s: &mut Scope,
        span: Span,
    ) -> Outcome<Option<Type>> {
        let t = self.expr(&mut i.base, s, None)?;
        for e in [&mut i.start, &mut i.end].into_iter().flatten() {
            self.expr(e, s, None)?;
        }
        Ok(t.as_ref()
            .and_then(element_type)
            .map(|e| ty(TypeKind::Slice(Box::new(e)), span)))
    }

    fn cast_expr(&mut self, c: &mut CastExpr, s: &mut Scope, span: Span) -> Outcome<Option<Type>> {
        self.expr(&mut c.expr, s, None)?;
        Ok(c.target.map(|p| primitive(p, span)))
    }

    fn try_expr(
        &mut self,
        inner: &mut Expr,
        s: &mut Scope,
        expected: Option<&Type>,
        span: Span,
    ) -> Outcome<Option<Type>> {
        // The use of `?` supplies the success type. The enclosing
        // callable supplies the error type, even inside a closure.
        let error = s
            .result
            .as_ref()
            .and_then(result_args)
            .map(|[_, err]| err.clone());
        let hint = expected
            .zip(error.as_ref())
            .map(|(ok, err)| named("Result", vec![ok.clone(), err.clone()], span));
        let operand = Expectation {
            value: hint.as_ref(),
            try_ok: expected,
            try_error: error.as_ref(),
            ..Expectation::default()
        };
        Ok(self.expr(inner, s, operand)?.and_then(|operand| {
            if is_never(&operand) {
                Some(operand)
            } else {
                result_args(&operand).map(|[ok, _]| ok.clone())
            }
        }))
    }
}

pub(super) fn unbound(t: &Type, vars: &BTreeSet<String>, env: &Bindings) -> bool {
    let mut names = BTreeSet::new();
    registry::names_in(t, &mut names);
    names.intersection(vars).any(|name| !env.contains_key(name))
}
