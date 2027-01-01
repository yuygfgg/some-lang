//! Bind source paths to declaration names before lowering. Fields, variants,
//! generic parameters and local bindings keep their source spellings.

use super::{name_error, Candidates, Names, Namespace};
use crate::diagnostic::Diagnostic;
use crate::frontend::assumption::AssumptionKind;
use crate::frontend::ast::*;
use crate::ids::{FileId, Span};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Uses {
    pub(super) interfaces: bool,
    pub(super) defaults: BTreeSet<FileId>,
    pub(super) shadowed_assumptions: BTreeSet<(Span, AssumptionKind)>,
}

pub(super) fn bind(
    items: &mut [Item],
    visible: &Names,
    exports: &BTreeMap<FileId, Names>,
    prefixes: &BTreeMap<FileId, String>,
    defaults: &[(FileId, &Names)],
) -> Result<(Uses, Vec<Diagnostic>), Vec<Diagnostic>> {
    let mut binder = Binder::new(visible, exports, prefixes, defaults);
    for item in items {
        binder.item(item);
    }
    if binder.body_errors == binder.diagnostics.len() {
        Ok((binder.uses, binder.diagnostics))
    } else {
        Err(binder.diagnostics)
    }
}

/// A proof names an entire declaration. A suffix that denotes a variant or
/// selector is not a separate type, function or interface.
pub(super) fn proof_name(
    visible: &Names,
    exports: &BTreeMap<FileId, Names>,
    prefixes: &BTreeMap<FileId, String>,
    defaults: &[(FileId, &Names)],
    name: &str,
    space: Namespace,
) -> Result<Option<String>, String> {
    let segments: Vec<_> = name
        .split("::")
        .map(|name| PathExprSegment {
            name: name.to_owned(),
            name_span: Span::synthetic(),
        })
        .collect();
    match Binder::new(visible, exports, prefixes, defaults)
        .resolve(&segments, space)
        .map_err(|e| e.message)?
    {
        Some((i, canonical)) if i + 1 == segments.len() => Ok(Some(canonical)),
        None if segments.len() == 1 => Ok(None),
        _ => Err(format!("unknown proof target '{name}'")),
    }
}

pub(super) fn law_types(
    visible: &Names,
    exports: &BTreeMap<FileId, Names>,
    prefixes: &BTreeMap<FileId, String>,
    defaults: &[(FileId, &Names)],
    params: &mut [LawParam],
) -> Result<(), String> {
    let mut binder = Binder::new(visible, exports, prefixes, defaults);
    for p in params.iter() {
        if matches!(p.kind, LawParamKind::Type(_)) {
            binder.generics.insert(p.name.name.clone());
        }
    }
    for p in params {
        match &mut p.kind {
            LawParamKind::Callable(ty) => binder.ty(ty),
            LawParamKind::Type(bounds) => {
                for term in bounds {
                    for arg in &mut term.args {
                        let ConstraintArg::Type(ty) = arg else {
                            return Err("hidden type parameters in a law signature".into());
                        };
                        binder.ty(ty);
                    }
                }
            }
        }
    }
    match binder.diagnostics.into_iter().next() {
        Some(error) => Err(error.message),
        None => Ok(()),
    }
}

struct Binder<'a> {
    defaults: &'a [(FileId, &'a Names)],
    uses: Uses,
    visible: &'a Names,
    exports: &'a BTreeMap<FileId, Names>,
    prefixes: &'a BTreeMap<FileId, String>,
    locals: Vec<String>,
    generics: BTreeSet<String>,
    diagnostics: Vec<Diagnostic>,
    body_errors: usize,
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
    fn new(
        visible: &'a Names,
        exports: &'a BTreeMap<FileId, Names>,
        prefixes: &'a BTreeMap<FileId, String>,
        defaults: &'a [(FileId, &'a Names)],
    ) -> Self {
        Self {
            uses: Uses::default(),
            defaults,
            visible,
            exports,
            prefixes,
            locals: Vec::new(),
            generics: BTreeSet::new(),
            diagnostics: Vec::new(),
            body_errors: 0,
        }
    }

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
        &mut self,
        segments: &[S],
        space: Namespace,
    ) -> Result<Option<(usize, String)>, Diagnostic> {
        let mut names = self.visible;
        for (index, segment) in segments.iter().enumerate() {
            let (name, span) = segment.name();
            if name == "Frame" || crate::frontend::interfaces::reserved(name) {
                self.uses.interfaces = true;
            }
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
            if index == 0
                && remaining == 1
                && (namespace == Namespace::Value
                    && self.locals.iter().rev().any(|local| local == name)
                    || namespace == Namespace::Type && self.generics.contains(name))
            {
                return Ok(None);
            }
            if namespace == Namespace::Value && names.overloaded.contains(name) {
                return Err(name_error(span, format!("ambiguous function `{name}`"))
                    .with_note("use a receiver selector to choose an overload"));
            }
            if let Some(candidates) = names.get(namespace, name) {
                let file = unique(name, span, candidates)?;
                return Ok(Some((index, super::qualified(&self.prefixes[&file], name))));
            }
            // A default type can also qualify a variant, as in Ordering::Less.
            if index == 0 {
                if let Some(candidates) = self
                    .defaults
                    .iter()
                    .find_map(|(_, d)| d.get(namespace, name))
                {
                    let file = unique(name, span, candidates)?;
                    self.uses.defaults.insert(file);
                    return Ok(Some((index, super::qualified(&self.prefixes[&file], name))));
                }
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

    fn item(&mut self, item: &mut Item) {
        self.locals.clear();
        self.uses.interfaces |= matches!(
            &item.kind,
            ItemKind::Interface(_)
                | ItemKind::Impl(_)
                | ItemKind::InterfaceAlias(_)
                | ItemKind::Marker(_)
                | ItemKind::MarkerImpl(_)
        ) || matches!(&item.kind, ItemKind::Fn(f) if f.selector.is_some())
            || matches!(&item.kind, ItemKind::Gen(g) if g.selector.is_some());
        let generics = match &mut item.kind {
            ItemKind::Fn(f) | ItemKind::Destructor(f) => &mut f.generics,
            ItemKind::Gen(g) => &mut g.generics,
            ItemKind::Struct(s) => &mut s.generics,
            ItemKind::Enum(e) => &mut e.generics,
            ItemKind::Interface(i) => &mut i.function.generics,
            ItemKind::Impl(i) => &mut i.function.generics,
            ItemKind::MarkerImpl(i) => &mut i.generics,
            ItemKind::Marker(_) => return,
            ItemKind::InterfaceAlias(a) => &mut a.generics,
            ItemKind::Invalid => return,
        };
        self.generics.clear();
        fn names(param: &GenericParam, scope: &mut BTreeSet<String>) {
            scope.insert(param.name.clone());
            for arg in param.bounds.iter().flat_map(|term| &term.args) {
                if let ConstraintArg::Hidden(hidden) = arg {
                    names(hidden, scope);
                }
            }
        }
        for param in generics.iter() {
            names(param, &mut self.generics);
        }
        for param in generics {
            self.bounds(&mut param.bounds);
        }
        match &mut item.kind {
            ItemKind::Struct(def) => {
                for field in &mut def.fields {
                    self.ty(&mut field.ty);
                }
            }
            ItemKind::Enum(def) => {
                for variant in &mut def.variants {
                    if let VariantPayload::Tuple(types) = &mut variant.payload {
                        for ty in types {
                            self.ty(ty);
                        }
                    }
                }
            }
            ItemKind::Fn(def) | ItemKind::Destructor(def) => {
                self.callable(&mut def.params, &mut def.result, &mut def.body);
            }
            ItemKind::Gen(def) => {
                self.callable(&mut def.params, &mut def.yielded, &mut def.body);
            }
            ItemKind::Interface(def) => {
                let f = &mut def.function;
                self.callable(&mut f.params, &mut f.result, &mut f.body);
            }
            ItemKind::InterfaceAlias(def) => self.bounds(&mut def.terms),
            ItemKind::Marker(_) => {}
            ItemKind::MarkerImpl(def) => {
                self.path(&mut def.interface.segments, Namespace::Interface);
                self.ty(&mut def.receiver);
            }
            ItemKind::Impl(def) => {
                self.path(&mut def.interface.segments, Namespace::Interface);
                for arg in &mut def.arguments {
                    self.ty(arg);
                }
                let f = &mut def.function;
                self.callable(&mut f.params, &mut f.result, &mut f.body);
            }
            ItemKind::Invalid => {}
        }
    }

    fn bounds(&mut self, terms: &mut [ConstraintTerm]) {
        self.uses.interfaces |= !terms.is_empty();
        for term in terms {
            self.path(&mut term.path.segments, Namespace::Interface);
            for arg in &mut term.args {
                match arg {
                    ConstraintArg::Type(ty) => self.ty(ty),
                    ConstraintArg::Hidden(g) => self.bounds(&mut g.bounds),
                }
            }
        }
    }

    fn callable(&mut self, params: &mut [Parameter], result: &mut Type, body: &mut Block) {
        for param in params {
            self.ty(&mut param.ty);
            self.locals.push(param.name.clone());
        }
        self.ty(result);
        // Preserve a callable's signature even when parsing or binding its
        // body failed. Interface elaboration must never see a partial body.
        if !body.invalid {
            let before = self.diagnostics.len();
            self.block(body);
            self.body_errors += self.diagnostics.len() - before;
            body.invalid = self.diagnostics.len() != before;
        }
        if body.invalid {
            body.stmts.clear();
        }
    }

    fn ty(&mut self, ty: &mut Type) {
        match &mut ty.kind {
            TypeKind::Path(_) | TypeKind::Dyn(_) => {
                self.uses.interfaces |= matches!(&ty.kind, TypeKind::Dyn(_));
                let (space, path) = match &mut ty.kind {
                    TypeKind::Path(path) => (Namespace::Type, path),
                    TypeKind::Dyn(path) => (Namespace::Interface, path),
                    _ => unreachable!(),
                };
                for segment in &mut path.segments {
                    if segment.name == "Frame" {
                        for arg in &mut segment.args {
                            if let TypeKind::Path(producer) = &mut arg.kind {
                                for part in &mut producer.segments {
                                    for ty in &mut part.args {
                                        self.ty(ty);
                                    }
                                }
                                self.path(&mut producer.segments, Namespace::Value);
                            }
                        }
                        continue;
                    }
                    for arg in &mut segment.args {
                        self.ty(arg);
                    }
                }
                self.path(&mut path.segments, space);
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
            TypeKind::GeneratorFrame { .. } | TypeKind::Primitive(_) | TypeKind::Invalid => {}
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

    /// A new call can capture an outer binding or select an interface
    /// that disappears during elaboration. Check the proposed spelling
    /// here without recording a use or loading another default module.
    fn record_shadowing(&mut self, access: Span) {
        for kind in AssumptionKind::ALL {
            let name = kind.name();
            if self.locals.iter().rev().any(|local| local == name)
                || self.visible.overloaded.contains(name)
                || self.visible.get(Namespace::Value, name).is_some()
                || self
                    .defaults
                    .iter()
                    .any(|(_, d)| d.get(Namespace::Value, name).is_some())
            {
                self.uses.shadowed_assumptions.insert((access, kind));
            }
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
            ExprKind::Unary(unary) => {
                if matches!(unary.op, UnaryOp::Ref | UnaryOp::RefMut | UnaryOp::Move) {
                    self.record_shadowing(expr.span);
                }
                self.expr(&mut unary.expr);
            }
            ExprKind::Binary(expr) => {
                self.expr(&mut expr.lhs);
                self.expr(&mut expr.rhs);
            }
            ExprKind::Field(expr) => {
                self.expr(&mut expr.base);
                if let FieldName::Named { name, span } = &expr.field {
                    match self.visible_selectors(name, *span, &expr.qualifier) {
                        Ok(candidates) => {
                            self.uses.interfaces |=
                                !candidates.is_empty() || !expr.qualifier.is_empty();
                            expr.candidates = Some(candidates);
                        }
                        Err(error) => self.diagnostics.push(error),
                    }
                }
            }
            ExprKind::Index(expr) => {
                self.record_shadowing(expr.span);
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
            ExprKind::Proof(_, Some(inner)) | ExprKind::Try(inner) => self.expr(inner),
            ExprKind::Proof(_, None)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Bool(_)
            | ExprKind::Invalid => {}
        }
    }

    fn visible_selectors(
        &mut self,
        name: &str,
        span: Span,
        qualifier: &[PathExprSegment],
    ) -> Result<Vec<String>, Diagnostic> {
        let mut names = self.visible;
        for part in qualifier {
            let modules = names.get(Namespace::Module, &part.name).ok_or_else(|| {
                name_error(
                    part.name_span,
                    format!("unknown module alias `{}`", part.name),
                )
            })?;
            names = &self.exports[&unique(&part.name, part.name_span, modules)?];
        }
        if let Some(functions) = names.selectors.get(name) {
            Ok(functions.iter().cloned().collect())
        } else if qualifier.is_empty() {
            if let Some((id, functions)) = self
                .defaults
                .iter()
                .find_map(|(id, d)| d.selectors.get(name).map(|functions| (*id, functions)))
            {
                self.uses.defaults.insert(id);
                return Ok(functions.iter().cloned().collect());
            }
            Ok(Vec::new())
        } else {
            Err(name_error(
                span,
                format!("module does not export selector `{name}`"),
            ))
        }
    }
}
