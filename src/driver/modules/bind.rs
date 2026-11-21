//! Bind source paths to declaration names before lowering. Fields, variants,
//! generic parameters and local bindings keep their source spellings.

use super::{name_error, Candidates, Names, Namespace};
use crate::diagnostic::Diagnostic;
use crate::frontend::ast::*;
use crate::ids::{FileId, Span};
use std::collections::BTreeMap;

pub(super) fn bind(
    items: &mut [Item],
    visible: &Names,
    exports: &BTreeMap<FileId, Names>,
    prefixes: &BTreeMap<FileId, String>,
) -> Result<(), Vec<Diagnostic>> {
    let mut binder = Binder {
        visible,
        exports,
        prefixes,
        locals: Vec::new(),
        generics: &[],
        diagnostics: Vec::new(),
    };
    for item in items {
        binder.item(item);
    }
    if binder.diagnostics.is_empty() {
        Ok(())
    } else {
        Err(binder.diagnostics)
    }
}

struct Binder<'a> {
    visible: &'a Names,
    exports: &'a BTreeMap<FileId, Names>,
    prefixes: &'a BTreeMap<FileId, String>,
    locals: Vec<String>,
    generics: &'a [GenericParam],
    diagnostics: Vec<Diagnostic>,
}

fn unique(name: &str, span: Span, candidates: &Candidates) -> Result<FileId, Diagnostic> {
    if candidates.len() == 1 {
        return Ok(*candidates.keys().next().expect("one candidate"));
    }
    let mut error = name_error(span, format!("ambiguous name `{name}`"));
    for &declaration in candidates.values() {
        error = error.with_related(declaration, "candidate declared here");
    }
    Err(error.with_note("use a module alias to select a declaration"))
}

trait Segment {
    fn name(&self) -> (&str, Span);
    fn set_name(&mut self, name: String);
    fn has_arguments(&self) -> bool {
        false
    }
}

impl Segment for PathExprSegment {
    fn name(&self) -> (&str, Span) {
        (&self.name, self.name_span)
    }
    fn set_name(&mut self, name: String) {
        self.name = name;
    }
}

impl Segment for TypePathSegment {
    fn name(&self) -> (&str, Span) {
        (&self.name, self.name_span)
    }
    fn set_name(&mut self, name: String) {
        self.name = name;
    }
    fn has_arguments(&self) -> bool {
        self.args_span.is_some()
    }
}

impl<'a> Binder<'a> {
    fn path<S: Segment>(&mut self, segments: &mut Vec<S>, space: Namespace) {
        let result = self.resolve(segments, space);
        match result {
            Ok(Some((index, canonical))) => {
                segments.drain(..index);
                segments[0].set_name(canonical);
            }
            Ok(None) => {}
            Err(error) => self.diagnostics.push(error),
        }
    }

    fn resolve<S: Segment>(
        &self,
        segments: &[S],
        space: Namespace,
    ) -> Result<Option<(usize, String)>, Diagnostic> {
        let mut names = self.visible;
        for (index, segment) in segments.iter().enumerate() {
            let (name, span) = segment.name();
            let remaining = segments.len() - index;
            if remaining > 1 {
                if let Some(modules) = names.get(Namespace::Module, name) {
                    if let Some(types) = names.get(Namespace::Type, name) {
                        let mut error = name_error(span, format!("ambiguous qualifier `{name}`"));
                        for &declaration in types.values() {
                            error = error.with_related(declaration, "type declared here");
                        }
                        for &alias in modules.values() {
                            error = error.with_related(alias, "module alias declared here");
                        }
                        return Err(error.with_note("use a distinct module alias"));
                    }
                    if segment.has_arguments() {
                        return Err(name_error(
                            span,
                            "a module alias does not take type arguments",
                        ));
                    }
                    names = &self.exports[&unique(name, span, modules)?];
                    continue;
                }
            }
            // A value path may end in an enum type and its variant.
            let namespace = if remaining > 1 {
                Namespace::Type
            } else {
                space
            };
            if index == 0 && remaining == 1 {
                if namespace == Namespace::Value
                    && self.locals.iter().rev().any(|local| local == name)
                    || namespace == Namespace::Type
                        && self.generics.iter().any(|generic| generic.name == name)
                {
                    return Ok(None);
                }
            }
            if let Some(candidates) = names.get(namespace, name) {
                let file = unique(name, span, candidates)?;
                return Ok(Some((index, format!("{}::{name}", self.prefixes[&file]))));
            }
            if index != 0 {
                return Err(name_error(span, format!("module does not export `{name}`")));
            }
            // Ordinary unresolved names, including the prelude, pass to the
            // existing type and value resolvers with their source spelling.
            return Ok(None);
        }
        Ok(None)
    }

    fn item(&mut self, item: &'a mut Item) {
        self.locals.clear();
        match &mut item.kind {
            ItemKind::Struct(def) => {
                self.generics = &def.generics;
                for field in &mut def.fields {
                    self.ty(&mut field.ty);
                }
            }
            ItemKind::Enum(def) => {
                self.generics = &def.generics;
                for variant in &mut def.variants {
                    if let VariantPayload::Tuple(types) = &mut variant.payload {
                        for ty in types {
                            self.ty(ty);
                        }
                    }
                }
            }
            ItemKind::Fn(def) | ItemKind::Destructor(def) => {
                self.generics = &def.generics;
                self.callable(&mut def.params, &mut def.result, &mut def.body);
            }
            ItemKind::Gen(def) => {
                self.generics = &def.generics;
                self.callable(&mut def.params, &mut def.yielded, &mut def.body);
            }
            ItemKind::Invalid => {}
        }
    }

    fn callable(&mut self, params: &mut [Parameter], result: &mut Type, body: &mut Block) {
        for param in params {
            self.ty(&mut param.ty);
            self.locals.push(param.name.clone());
        }
        self.ty(result);
        self.block(body);
    }

    fn ty(&mut self, ty: &mut Type) {
        match &mut ty.kind {
            TypeKind::Path(path) => {
                for segment in &mut path.segments {
                    for arg in &mut segment.args {
                        self.ty(arg);
                    }
                }
                self.path(&mut path.segments, Namespace::Type);
            }
            TypeKind::Tuple(types) => {
                for ty in types {
                    self.ty(ty);
                }
            }
            TypeKind::Function { params, result } => {
                for ty in params {
                    self.ty(ty);
                }
                self.ty(result);
            }
            TypeKind::InlineArray { element, .. }
            | TypeKind::Slice(element)
            | TypeKind::Reference {
                target: element, ..
            } => self.ty(element),
            TypeKind::Primitive(_) | TypeKind::Invalid => {}
        }
    }

    fn block(&mut self, block: &mut Block) {
        let outer = self.locals.len();
        for stmt in &mut block.stmts {
            match &mut stmt.kind {
                StmtKind::Let(stmt) => {
                    if let Some(ty) = &mut stmt.ty {
                        self.ty(ty);
                    }
                    if let Some(init) = &mut stmt.init {
                        self.expr(init);
                    }
                    self.pattern(&mut stmt.pattern);
                }
                StmtKind::Assign(stmt) => {
                    self.expr(&mut stmt.target);
                    self.expr(&mut stmt.value);
                }
                StmtKind::Drop(expr)
                | StmtKind::Expr { expr, .. }
                | StmtKind::Yield(Some(expr))
                | StmtKind::Return(Some(expr)) => self.expr(expr),
                StmtKind::Block(block) => self.block(block),
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Yield(None)
                | StmtKind::Return(None)
                | StmtKind::Invalid => {}
            }
        }
        self.locals.truncate(outer);
    }

    fn pattern(&mut self, pattern: &mut Pattern) {
        match &mut pattern.kind {
            PatternKind::Binding { name, .. } => self.locals.push(name.clone()),
            PatternKind::Tuple(children) => {
                for part in children {
                    self.pattern(part);
                }
            }
            PatternKind::Struct { path, fields } => {
                self.path(&mut path.segments, Namespace::Type);
                for field in fields {
                    self.pattern(&mut field.pattern);
                }
            }
            PatternKind::Variant { path, payload } => {
                self.path(&mut path.segments, Namespace::Type);
                if let Some(parts) = payload {
                    for part in parts {
                        self.pattern(part);
                    }
                }
            }
            PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Invalid => {}
        }
    }

    fn if_expr(&mut self, expr: &mut IfExpr) {
        self.expr(&mut expr.condition);
        self.block(&mut expr.then_branch);
        match &mut expr.else_branch {
            Some(ElseBranch::Block(block)) => self.block(block),
            Some(ElseBranch::If(expr)) => self.if_expr(expr),
            None => {}
        }
    }

    fn expr_path(&mut self, expr: &mut Expr, space: Namespace) {
        match &mut expr.kind {
            ExprKind::Path(path) => self.path(&mut path.segments, space),
            ExprKind::Generic(generic) => {
                self.expr_path(&mut generic.base, space);
                for arg in &mut generic.args {
                    self.ty(arg);
                }
            }
            ExprKind::Paren(inner) => self.expr_path(inner, space),
            _ => self.expr(expr),
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Path(_) | ExprKind::Generic(_) | ExprKind::Paren(_) => {
                self.expr_path(expr, Namespace::Value)
            }
            ExprKind::Record(record) => {
                self.expr_path(&mut record.path, Namespace::Type);
                for field in &mut record.fields {
                    self.expr(&mut field.value);
                }
            }
            ExprKind::Tuple(parts) | ExprKind::Array(parts) => {
                for part in parts {
                    self.expr(part);
                }
            }
            ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => self.block(block),
            ExprKind::If(expr) => self.if_expr(expr),
            ExprKind::Match(expr) => {
                self.expr(&mut expr.operand);
                for arm in &mut expr.arms {
                    let outer = self.locals.len();
                    self.pattern(&mut arm.pattern);
                    self.expr(&mut arm.body);
                    self.locals.truncate(outer);
                }
            }
            ExprKind::While(expr) => {
                self.expr(&mut expr.condition);
                self.block(&mut expr.body);
            }
            ExprKind::For(expr) => {
                self.expr(&mut expr.iter);
                let outer = self.locals.len();
                self.pattern(&mut expr.pattern);
                self.block(&mut expr.body);
                self.locals.truncate(outer);
            }
            ExprKind::Closure(closure) => {
                let outer = self.locals.len();
                for capture in &mut closure.captures {
                    if let Some(ty) = &mut capture.ty {
                        self.ty(ty);
                    }
                    self.expr(&mut capture.init);
                }
                self.locals
                    .extend(closure.captures.iter().map(|capture| capture.name.clone()));
                for param in &mut closure.params {
                    if let Some(ty) = &mut param.ty {
                        self.ty(ty);
                    }
                    self.locals.push(param.name.clone());
                }
                self.expr(&mut closure.body);
                self.locals.truncate(outer);
            }
            ExprKind::Call(call) => {
                self.expr(&mut call.callee);
                for arg in &mut call.args {
                    self.expr(&mut arg.expr);
                }
            }
            ExprKind::Unary(expr) => self.expr(&mut expr.expr),
            ExprKind::Binary(expr) => {
                self.expr(&mut expr.lhs);
                self.expr(&mut expr.rhs);
            }
            ExprKind::Field(expr) => self.expr(&mut expr.base),
            ExprKind::Index(expr) => {
                self.expr(&mut expr.base);
                self.expr(&mut expr.index);
            }
            ExprKind::Slice(expr) => {
                self.expr(&mut expr.base);
                if let Some(start) = &mut expr.start {
                    self.expr(start);
                }
                if let Some(end) = &mut expr.end {
                    self.expr(end);
                }
            }
            ExprKind::Cast(expr) => self.expr(&mut expr.expr),
            ExprKind::Try(inner) => self.expr(inner),
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Bool(_)
            | ExprKind::Invalid => {}
        }
    }
}
