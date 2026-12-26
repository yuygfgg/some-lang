//! Scope boundaries come from the syntax tree, including recovered blocks.

use some_lang::frontend::ast::{self, ElseBranch, Expr, ExprKind, ItemKind, PatternKind, StmtKind};
use some_lang::frontend::pattern_binding_names;
use some_lang::ids::Span;
use some_lang::types::{as_reference, nominal_info};

use super::{Collector, Kind, Symbol};

impl Collector<'_> {
    pub(super) fn bindings(&mut self, item: &ast::Item) {
        let span = item.span;
        match &item.kind {
            ItemKind::Fn(f)
            | ItemKind::Destructor(f)
            | ItemKind::Interface(ast::InterfaceDef { function: f, .. })
            | ItemKind::Impl(ast::ImplDef { function: f, .. }) => {
                if let Some(ast::ReceiverSelector {
                    operator: Some(op),
                    name_span,
                    ..
                }) = &f.selector
                {
                    self.references.operators.insert(*name_span, *op);
                }
                self.generics(&f.generics, span);
                self.parameters(&f.params, &f.body);
            }
            ItemKind::Gen(g) => {
                self.generics(&g.generics, span);
                self.parameters(&g.params, &g.body);
            }
            ItemKind::Struct(s) => self.generics(&s.generics, span),
            ItemKind::Enum(e) => self.generics(&e.generics, span),
            ItemKind::InterfaceAlias(a) => self.generics(&a.generics, span),
            ItemKind::MarkerImpl(m) => self.generics(&m.generics, span),
            ItemKind::Marker(_) | ItemKind::Invalid => {}
        }
    }

    pub(super) fn generics(&mut self, params: &[ast::GenericParam], scope: Span) {
        for p in ast::GenericParam::with_hidden(params) {
            let end = p.bounds.last().map_or(p.span.end, |b| b.span.end);
            let span = Span { end, ..p.span };
            let mut symbol = Symbol::new(
                Kind::TypeParameter,
                &p.name,
                p.span,
                span,
                self.text(span).into(),
            );
            symbol.scope = Some(scope);
            self.add(symbol);
        }
    }

    fn inferred_type(&self, symbol: &mut Symbol) -> Option<String> {
        let id = self.resolved.get(&symbol.name_span).copied().flatten()?;
        let program = self.program?;
        let mut target = id;
        while let Some((_, inner)) = as_reference(&program.types, target) {
            target = inner;
        }
        if let Ok(info) = nominal_info(&program.definitions, &program.types, target) {
            let module = info.definition.span.file;
            if module.is_valid() {
                let name = program.definitions.type_name(info.definition.id)?;
                symbol.nominal = Some((module, name.rsplit("::").next()?.into()));
            }
        }
        self.describe(id)
    }

    // Only use syntax that fixes the type independently of context. In
    // particular, an integer literal alone does not determine its width.
    fn written_type(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Bool(_) => Some("bool".into()),
            ExprKind::String(_) => Some("&[u8]".into()),
            ExprKind::Cast(cast) => Some(cast.target?.as_str().into()),
            ExprKind::Paren(inner) => self.written_type(inner),
            ExprKind::Record(record) => match &record.path.kind {
                ExprKind::Generic(g) => Some(format!(
                    "{}{}",
                    self.text(g.base.span),
                    self.text(g.args_span)
                )),
                _ => Some(self.text(record.path.span).to_owned()),
            },
            _ => None,
        }
    }

    fn local(&mut self, mut symbol: Symbol, scope: Span, init: Option<&Expr>) {
        if symbol.ty.is_none() {
            symbol.ty = self
                .inferred_type(&mut symbol)
                .or_else(|| self.written_type(init?));
        }
        if let Some(ty) = &symbol.ty {
            symbol.detail.push_str(": ");
            symbol.detail.push_str(ty);
        }
        symbol.scope = Some(scope);
        self.add(symbol);
    }

    pub(super) fn parameter(
        &mut self,
        name: &str,
        name_span: Span,
        span: Span,
        ty: Option<&ast::Type>,
        scope: Span,
    ) {
        let prefix = Span {
            end: name_span.end,
            ..span
        };
        let mut symbol = Symbol::new(
            Kind::Parameter,
            name,
            name_span,
            span,
            self.text(prefix).into(),
        );
        symbol.ty = ty.and_then(|ty| self.annotation(ty));
        self.local(symbol, scope, None);
    }

    fn parameters(&mut self, params: &[ast::Parameter], body: &ast::Block) {
        let mut scope = self.block_scope(body);
        scope.start = body.parameter_scope().start;
        for p in params {
            self.parameter(&p.name, p.name_span, p.span, Some(&p.ty), scope);
        }
        self.block(body);
    }

    fn block_scope(&self, body: &ast::Block) -> Span {
        let mut scope = body.span;
        // Recovery ends an unfinished block at the last token. Keep names
        // visible on the next, still empty line at the end of the buffer.
        if body.invalid
            && !self.text(scope).ends_with('}')
            && self
                .text
                .get(scope.end as usize..)
                .is_some_and(|tail| tail.trim().is_empty())
        {
            scope.end = self.text.len() as u32 + 1;
        }
        scope
    }

    fn block(&mut self, body: &ast::Block) {
        let scope = self.block_scope(body);
        for stmt in &body.stmts {
            match &stmt.kind {
                StmtKind::Let(decl) => {
                    if let Some(init) = &decl.init {
                        self.expr(init);
                    }
                    self.pattern(
                        &decl.pattern,
                        Span {
                            start: stmt.span.end,
                            ..scope
                        },
                        Some(decl),
                    );
                }
                StmtKind::Assign(a) => {
                    if let Some(op) = a.op {
                        self.references
                            .operators
                            .insert(a.op_span, ast::Operator::Compound(op));
                    }
                    self.expr(&a.target);
                    self.expr(&a.value);
                }
                StmtKind::Drop(expr) | StmtKind::Expr { expr, .. } => self.expr(expr),
                StmtKind::Yield(expr) | StmtKind::Return(expr) => {
                    if let Some(value) = expr {
                        self.expr(value);
                    }
                }
                StmtKind::Block(block) => self.block(block),
                StmtKind::Break | StmtKind::Continue | StmtKind::Invalid => {}
            }
        }
    }

    fn pattern(&mut self, pattern: &ast::Pattern, scope: Span, decl: Option<&ast::LetStmt>) {
        let unannotated = decl.is_some_and(|d| d.ty.is_none());
        // Only a direct binding inherits the type of the entire pattern.
        let decl = decl.filter(|_| matches!(pattern.kind, PatternKind::Binding { .. }));
        for binding in pattern_binding_names(pattern) {
            let prefix = if binding.mutable { "let @" } else { "let " };
            let mut symbol = Symbol::new(
                Kind::Variable,
                &binding.name,
                binding.span,
                pattern.span,
                format!("{prefix}{}", binding.name),
            );
            symbol.inferred_let = unannotated
                && self
                    .resolved
                    .get(&binding.span)
                    .is_some_and(Option::is_some);
            symbol.ty = decl
                .and_then(|d| d.ty.as_ref())
                .and_then(|ty| self.annotation(ty));
            self.local(symbol, scope, decl.and_then(|d| d.init.as_ref()));
        }
    }

    fn closure(&mut self, closure: &ast::ClosureExpr) {
        let scope = closure.body.span;
        for p in &closure.params {
            self.parameter(&p.name, p.name_span, p.span, p.ty.as_ref(), scope);
        }
        for cap in &closure.captures {
            self.expr(&cap.init);
            let mut symbol = Symbol::new(
                Kind::Variable,
                &cap.name,
                cap.name_span,
                cap.span,
                cap.name.clone(),
            );
            symbol.ty = cap.ty.as_ref().and_then(|t| self.annotation(t));
            self.local(symbol, scope, Some(&cap.init));
        }
        self.expr(&closure.body);
    }

    fn branch(&mut self, branch: &ast::IfExpr) {
        self.expr(&branch.condition);
        self.block(&branch.then_branch);
        match &branch.else_branch {
            Some(ElseBranch::Block(b)) => self.block(b),
            Some(ElseBranch::If(next)) => self.branch(next),
            None => {}
        }
    }

    fn expr(&mut self, e: &Expr) {
        use ExprKind::*;
        match &e.kind {
            Block(b) | UnsafeBlock(b) => self.block(b),
            Closure(c) => self.closure(c),
            If(branch) => self.branch(branch),
            Match(m) => {
                self.expr(&m.operand);
                for arm in &m.arms {
                    self.pattern(&arm.pattern, arm.body.span, None);
                    self.expr(&arm.body);
                }
            }
            While(w) => {
                self.expr(&w.condition);
                self.block(&w.body);
            }
            For(f) => {
                self.expr(&f.iter);
                self.pattern(&f.pattern, self.block_scope(&f.body), None);
                self.block(&f.body);
            }
            Array(values) | Tuple(values) => {
                for item in values {
                    self.expr(item);
                }
            }
            Record(record) => {
                let base = match &record.path.kind {
                    Generic(g) => &*g.base,
                    _ => &*record.path,
                };
                for field in &record.fields {
                    if let Path(path) = &base.kind {
                        if let Some(segment) = path.segments.last() {
                            self.references
                                .record_fields
                                .insert(field.name_span, segment.name_span);
                        }
                    }
                    self.expr(&field.value);
                }
            }
            Call(call) => {
                self.expr(&call.callee);
                for arg in &call.args {
                    self.expr(&arg.expr);
                }
                // Process the receiver of a selector before the enclosing call.
                self.references.calls.push(call.into());
            }
            Binary(b) => {
                self.references
                    .operators
                    .insert(b.op_span, ast::Operator::Binary(b.op));
                self.expr(&b.lhs);
                self.expr(&b.rhs);
            }
            Index(i) => {
                self.expr(&i.base);
                self.expr(&i.index);
            }
            Slice(s) => {
                self.expr(&s.base);
                for bound in s.start.iter().chain(&s.end) {
                    self.expr(bound);
                }
            }
            Field(f) => {
                if let Paren(inner) = &f.base.kind {
                    if let Some(name) = receiver_name(inner) {
                        let span = f.base.span;
                        self.references
                            .receivers
                            .insert(Span::empty(span.file, span.end), name.into());
                    }
                }
                self.expr(&f.base);
            }
            Generic(g) => self.expr(&g.base),
            Cast(c) => self.expr(&c.expr),
            Unary(u) => {
                self.references
                    .operators
                    .insert(u.op_span, ast::Operator::Unary(u.op));
                self.expr(&u.expr);
            }
            Proof(_, Some(e)) | Try(e) | Paren(e) => self.expr(e),
            Proof(_, None) | Int(_) | Float(_) | String(_) | Bool(_) | Path(_) | Invalid => {}
        }
    }
}

/// Parentheses, moves and reference operations preserve the nominal owner.
fn receiver_name(expr: &Expr) -> Option<&str> {
    use ast::UnaryOp::{Deref, Move, Ref, RefMut};
    match &expr.kind {
        ExprKind::Path(path) if path.segments.len() == 1 => Some(&path.segments[0].name),
        ExprKind::Paren(inner) => receiver_name(inner),
        ExprKind::Unary(op) if matches!(op.op, Deref | Move | Ref | RefMut) => {
            receiver_name(&op.expr)
        }
        _ => None,
    }
}
