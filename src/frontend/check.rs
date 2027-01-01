//! Pre-lowering source checks.
//!
//! These checks run after declaration collection and before MIR lowering. They
//! reject source-level name and place errors as ordinary diagnostics so the
//! driver never has to turn invalid recovery MIR into an internal defect.

use std::collections::{BTreeMap, BTreeSet};

use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::ids::Span;
use crate::types::definitions::{Definitions, ValueDef};
use crate::types::prelude::IntrinsicKind;
use crate::types::BuiltinType;

use super::assumption::AssumptionKind;
use super::ast::{self, ExprKind, PatternKind, StmtKind};
use super::resolve::pattern_binding_names;

const MAX_SOURCE_CHECK_DEPTH: usize = 512;

pub(super) fn unresolved_name(segment: &ast::PathExprSegment) -> Diagnostic {
    Diagnostic::new(
        DiagnosticCode::Type(TypeCode::UnknownName),
        format!("unresolved name `{}`", segment.name),
        segment.name_span,
    )
    .with_note("no local binding or global value has this name")
}

/// Run structural source checks for a parsed file.
///
/// These checks reject place errors and duplicate pattern bindings before MIR
/// lowering. Name resolution stays in lowering so its existing diagnostics and
/// recovery notes are preserved.
pub fn check_source(file: &ast::File, definitions: &Definitions) -> Vec<Diagnostic> {
    check_bodies(file, definitions).diagnostics
}

/// Item indices are local to this elaborated file. Generated items can
/// share source spans, so a diagnostic location cannot identify a body.
pub(crate) struct BodyChecks {
    pub diagnostics: Vec<Diagnostic>,
    pub failed: BTreeSet<usize>,
}

pub(crate) fn check_bodies(file: &ast::File, definitions: &Definitions) -> BodyChecks {
    let mut checker = SourceChecker {
        definitions,
        diagnostics: Vec::new(),
        scopes: Vec::new(),
        capture_boundary: 0,
        depth: 0,
        unsafe_scope: None,
        in_foreign_model: false,
    };
    let mut failed = BTreeSet::new();
    for (index, item) in file.items.iter().enumerate() {
        let (params, body, foreign) = match &item.kind {
            ast::ItemKind::Fn(f) | ast::ItemKind::Destructor(f) => {
                (&f.params, &f.body, f.foreign.is_some())
            }
            ast::ItemKind::Gen(g) => (&g.params, &g.body, false),
            _ => continue,
        };
        let before = checker.diagnostics.len();
        checker.check_body(params, body, foreign);
        if body.invalid || checker.diagnostics.len() != before {
            failed.insert(index);
        }
    }
    BodyChecks {
        diagnostics: checker.diagnostics,
        failed,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Reference,
    Box,
    Plain,
}

impl Shape {
    fn dereferenceable(self) -> bool {
        matches!(self, Shape::Reference | Shape::Box)
    }
}

#[derive(Clone, Copy)]
struct BindingInfo {
    shape: Option<Shape>,
    mutable: bool,
}

struct SourceChecker<'a> {
    definitions: &'a Definitions,
    diagnostics: Vec<Diagnostic>,
    scopes: Vec<BTreeMap<String, BindingInfo>>,
    capture_boundary: usize,
    depth: usize,
    unsafe_scope: Option<usize>,
    in_foreign_model: bool,
}

impl SourceChecker<'_> {
    fn check_body(&mut self, params: &[ast::Parameter], body: &ast::Block, in_foreign_model: bool) {
        self.in_foreign_model = in_foreign_model;
        let mut scope = BTreeMap::new();
        for parameter in params.iter().filter(|param| param.name != "_") {
            scope.insert(
                parameter.name.clone(),
                BindingInfo {
                    shape: self.type_shape(&parameter.ty),
                    mutable: parameter.mutable,
                },
            );
        }
        self.scopes.push(scope);
        self.walk_block(body);
        self.scopes.pop();
    }

    fn walk_block(&mut self, block: &ast::Block) -> Option<Shape> {
        self.scopes.push(BTreeMap::new());
        let mut tail = Some(Shape::Plain);
        for statement in &block.stmts {
            tail = self.walk_stmt(statement);
        }
        self.scopes.pop();
        tail
    }

    fn walk_stmt(&mut self, statement: &ast::Stmt) -> Option<Shape> {
        match &statement.kind {
            StmtKind::Let(let_stmt) => {
                let inferred = let_stmt.init.as_ref().and_then(|init| self.walk_expr(init));
                if let_stmt.init.is_none() && matches!(let_stmt.pattern.kind, PatternKind::Wildcard)
                {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "a wildcard let statement requires an initializer",
                            let_stmt.span,
                        )
                        .with_note(
                            "use `let _ = expression;` to evaluate and explicitly discard a value",
                        ),
                    );
                }
                let annotated = let_stmt.ty.as_ref().and_then(|ty| self.type_shape(ty));
                let shape = annotated.or(inferred);
                self.declare_pattern(&let_stmt.pattern, shape);
            }
            StmtKind::Assign(assign) => {
                if !is_place_expr(&assign.target) {
                    self.non_place(
                        &assign.target.span,
                        "assignment target is not a place expression",
                    );
                } else {
                    self.check_place_root(&assign.target);
                    self.check_owned_mutation_allowed(&assign.target, assign.span, "assign");
                }
                self.walk_expr(&assign.target);
                let shape = self.walk_expr(&assign.value);
                self.rebind(&assign.target, shape);
            }
            StmtKind::Drop(expr) => {
                if !is_place_expr(expr) {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "drop requires a place expression",
                            expr.span,
                        )
                        .with_note(
                            "`drop` destroys an existing variable, field, index, or dereference",
                        ),
                    );
                } else {
                    self.check_place_root(expr);
                }
                self.walk_expr(expr);
            }
            StmtKind::Yield(expr) | StmtKind::Return(expr) => {
                if let Some(expr) = expr {
                    self.walk_expr(expr);
                }
            }
            StmtKind::Expr { expr, semicolon } => {
                let shape = self.walk_expr(expr);
                if !semicolon {
                    return shape;
                }
            }
            StmtKind::Block(block) => return self.walk_block(block),
            StmtKind::Break | StmtKind::Continue | StmtKind::Invalid => {}
        }
        Some(Shape::Plain)
    }

    fn walk_expr(&mut self, expr: &ast::Expr) -> Option<Shape> {
        if self.depth >= MAX_SOURCE_CHECK_DEPTH {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::ResourceLimit(
                        crate::diagnostic::ResourceLimitCode::Preparation,
                    ),
                    "source nesting depth limit exceeded",
                    expr.span,
                )
                .with_note("this is a structured source rejection, not an internal defect"),
            );
            return None;
        }
        self.depth += 1;
        let shape = self.walk_expr_inner(expr);
        self.depth -= 1;
        shape
    }

    fn walk_expr_inner(&mut self, expr: &ast::Expr) -> Option<Shape> {
        match &expr.kind {
            ExprKind::Unary(unary) => {
                let borrowable = is_place_expr(&unary.expr)
                    || matches!(strip_parens(&unary.expr).kind, ExprKind::Slice(_))
                    || (unary.op == ast::UnaryOp::Ref
                        && matches!(strip_parens(&unary.expr).kind, ExprKind::Array(_)));
                if matches!(
                    unary.op,
                    ast::UnaryOp::Move
                        | ast::UnaryOp::Ref
                        | ast::UnaryOp::RefMut
                        | ast::UnaryOp::ReborrowView
                ) && borrowable
                {
                    self.check_place_root(&unary.expr);
                }
                if unary.op == ast::UnaryOp::RefMut && borrowable {
                    self.check_owned_mutation_allowed(
                        &unary.expr,
                        unary.op_span,
                        "borrow exclusively",
                    );
                }
                if unary.op == ast::UnaryOp::Move && !is_place_expr(&unary.expr) {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "move requires a place expression",
                            unary.expr.span,
                        )
                        .with_note(
                            "`move` transfers an existing variable, field, index, or dereference",
                        ),
                    );
                }
                if matches!(unary.op, ast::UnaryOp::Ref | ast::UnaryOp::RefMut) && !borrowable {
                    self.non_place(&unary.expr.span, "cannot borrow a non-place expression");
                }
                let operand = self.walk_expr(&unary.expr);
                if unary.op == ast::UnaryOp::Deref {
                    if let Some(shape) = operand {
                        if !shape.dereferenceable() {
                            self.diagnostics.push(
                                Diagnostic::new(
                                    DiagnosticCode::Type(TypeCode::Mismatch),
                                    "cannot dereference a non-reference value",
                                    expr.span,
                                )
                                .with_note("`*` requires a reference or `Box` operand"),
                            );
                        }
                    }
                }

                match unary.op {
                    ast::UnaryOp::Ref | ast::UnaryOp::RefMut | ast::UnaryOp::ReborrowView => {
                        Some(Shape::Reference)
                    }
                    ast::UnaryOp::Deref => None,
                    ast::UnaryOp::Move => operand,
                    _ => Some(Shape::Plain),
                }
            }
            ExprKind::Binary(binary) => {
                self.walk_expr(&binary.lhs);
                self.walk_expr(&binary.rhs);
                Some(Shape::Plain)
            }
            ExprKind::Tuple(elements) | ExprKind::Array(elements) => {
                for element in elements {
                    self.walk_expr(element);
                }
                Some(Shape::Plain)
            }
            ExprKind::Record(record) => {
                self.check_record_path(&record.path, record.span);
                for field in &record.fields {
                    self.walk_expr(&field.value);
                }
                Some(Shape::Plain)
            }
            ExprKind::Block(block) => self.walk_block(block),
            ExprKind::UnsafeBlock(block) => {
                let previous = self.unsafe_scope.replace(self.scopes.len());
                let shape = self.walk_block(block);
                self.unsafe_scope = previous;
                shape
            }
            ExprKind::If(if_expr) => self.walk_if(if_expr),
            ExprKind::Match(match_expr) => {
                self.walk_expr(&match_expr.operand);
                let mut shapes = match_expr.arms.iter().map(|arm| {
                    self.scopes.push(BTreeMap::new());
                    self.declare_pattern(&arm.pattern, None);
                    let shape = self.walk_expr(&arm.body);
                    self.scopes.pop();
                    shape
                });
                let first = shapes.next().flatten();
                shapes.fold(
                    first,
                    |common, shape| if common == shape { common } else { None },
                )
            }
            ExprKind::While(while_expr) => {
                self.walk_expr(&while_expr.condition);
                self.walk_block(&while_expr.body);
                Some(Shape::Plain)
            }
            ExprKind::For(for_expr) => {
                self.walk_expr(&for_expr.iter);
                self.scopes.push(BTreeMap::new());
                self.declare_pattern(&for_expr.pattern, None);
                self.walk_block(&for_expr.body);
                self.scopes.pop();
                Some(Shape::Plain)
            }
            ExprKind::Closure(closure) => {
                for capture in &closure.captures {
                    self.walk_expr(&capture.init);
                }
                let mut scope = BTreeMap::new();
                for parameter in closure.params.iter().filter(|param| param.name != "_") {
                    let shape = parameter.ty.as_ref().and_then(|ty| self.type_shape(ty));
                    scope.insert(
                        parameter.name.clone(),
                        BindingInfo {
                            shape,
                            mutable: parameter.mutable,
                        },
                    );
                }
                for capture in &closure.captures {
                    let shape = capture.ty.as_ref().and_then(|ty| self.type_shape(ty));
                    scope.insert(
                        capture.name.clone(),
                        BindingInfo {
                            shape,
                            // Capture fields are part of the closure
                            // environment; whether writing them is permitted is
                            // decided by the callable's mutable control.
                            mutable: true,
                        },
                    );
                }
                let enclosing = std::mem::replace(&mut self.capture_boundary, self.scopes.len());
                self.scopes.push(scope);
                self.walk_expr(&closure.body);
                self.scopes.pop();
                self.capture_boundary = enclosing;
                Some(Shape::Plain)
            }
            ExprKind::Call(call) => {
                if let Some(kind) = self.assumption_kind(call) {
                    return self.check_assumption(kind, call);
                }
                // Lowering resolves direct callees, including the compiler-provided
                // frame step selected during interface elaboration.
                let callee = strip_parens(&call.callee);
                let direct_path = match &callee.kind {
                    ExprKind::Path(path) => Some(path),
                    ExprKind::Generic(generic) => match &strip_parens(&generic.base).kind {
                        ExprKind::Path(path) => Some(path),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(path) = direct_path {
                    self.check_direct_call(path);
                } else {
                    self.walk_expr(&call.callee);
                }
                for argument in &call.args {
                    self.walk_expr(&argument.expr);
                }
                None
            }
            ExprKind::Field(field) => {
                self.walk_expr(&field.base);
                None
            }
            ExprKind::Index(index) => {
                self.walk_expr(&index.base);
                self.walk_expr(&index.index);
                None
            }
            ExprKind::Slice(slice) => {
                self.walk_expr(&slice.base);
                if let Some(start) = &slice.start {
                    self.walk_expr(start);
                }
                if let Some(end) = &slice.end {
                    self.walk_expr(end);
                }
                None
            }
            ExprKind::Generic(generic) => {
                self.walk_expr(&generic.base);
                None
            }
            ExprKind::Cast(cast) => {
                self.walk_expr(&cast.expr);
                Some(Shape::Plain)
            }
            ExprKind::Proof(_, condition) => {
                if self.in_foreign_model {
                    self.diagnostics.push(
                        Diagnostic::new(
                            DiagnosticCode::Type(TypeCode::Mismatch),
                            "proof markers are not allowed in a foreign model",
                            expr.span,
                        )
                        .with_note("models describe ownership effects and never execute"),
                    );
                }
                if let Some(condition) = condition {
                    self.walk_expr(condition);
                }
                Some(Shape::Plain)
            }
            ExprKind::Try(inner) => {
                self.walk_expr(inner);
                None
            }
            ExprKind::Paren(inner) => self.walk_expr(inner),
            ExprKind::Path(path) => {
                self.check_value_path(path);
                if self
                    .global_value(path)
                    .is_some_and(|value| value.foreign.is_some())
                {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "an external C function requires a direct call inside an `unsafe` block",
                        path.span,
                    ).with_note("use a some-lang wrapper to expose a checked callable"));
                }
                match path.segments.as_slice() {
                    [segment] => self.lookup(&segment.name),
                    _ => Some(Shape::Plain),
                }
            }
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => Some(Shape::Plain),
            ExprKind::String(_) => Some(Shape::Reference),
            ExprKind::Invalid => None,
        }
    }

    fn walk_if(&mut self, if_expr: &ast::IfExpr) -> Option<Shape> {
        self.walk_expr(&if_expr.condition);
        let then_shape = self.walk_block(&if_expr.then_branch);
        let else_shape = match if_expr.else_branch.as_ref()? {
            ast::ElseBranch::Block(block) => self.walk_block(block),
            ast::ElseBranch::If(nested) => self.walk_if(nested),
        };
        if then_shape == else_shape {
            then_shape
        } else {
            None
        }
    }

    fn check_pattern_declarations(&mut self, pattern: &ast::Pattern) {
        let error = match &pattern.kind {
            PatternKind::Tuple(children) => {
                for child in children {
                    self.check_pattern_declarations(child);
                }
                None
            }
            PatternKind::Struct { path, fields } => {
                for field in fields {
                    self.check_pattern_declarations(&field.pattern);
                }
                let [name] = path.segments.as_slice() else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "record patterns require a struct name",
                        path.span,
                    ));
                    return;
                };
                match self.definitions.type_by_name(&name.name) {
                    None => Some((
                        TypeCode::UnknownName,
                        format!("unknown record type `{}`", name.name),
                    )),
                    Some(def) if def.fields().is_none() => Some((
                        TypeCode::Mismatch,
                        format!("`{}` is not a record", name.name),
                    )),
                    Some(def) => fields
                        .iter()
                        .find(|field| {
                            self.definitions
                                .field_by_name(def.id, &field.name)
                                .filter(|decl| decl.visible_at(field.span))
                                .is_none()
                        })
                        .map(|field| {
                            (
                                TypeCode::UnknownName,
                                format!(
                                    "unknown field `{}` in `{}` pattern",
                                    field.name, name.name
                                ),
                            )
                        }),
                }
            }
            PatternKind::Variant { path, payload } => {
                for child in payload.iter().flatten() {
                    self.check_pattern_declarations(child);
                }
                let [name, variant] = path.segments.as_slice() else {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        "variant patterns require an enum name and a variant name",
                        path.span,
                    ));
                    return;
                };
                match self.definitions.type_by_name(&name.name) {
                    None => Some((
                        TypeCode::UnknownName,
                        format!("unknown enum type `{}`", name.name),
                    )),
                    Some(def) if def.variants().is_none() => Some((
                        TypeCode::Mismatch,
                        format!("`{}` is not an enum", name.name),
                    )),
                    Some(def) => match self.definitions.variant_by_name(def.id, &variant.name) {
                        None => Some((
                            TypeCode::UnknownName,
                            format!("unknown variant `{}` in `{}`", variant.name, name.name),
                        )),
                        Some(decl)
                            if decl.payload.len() != payload.as_ref().map_or(0, Vec::len) =>
                        {
                            Some((
                                TypeCode::ArityMismatch,
                                format!(
                                    "variant `{}` expects {} payload pattern(s)",
                                    variant.name,
                                    decl.payload.len()
                                ),
                            ))
                        }
                        _ => None,
                    },
                }
            }
            _ => None,
        };
        if let Some((code, message)) = error {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(code),
                message,
                pattern.span,
            ));
        }
    }

    fn declare_pattern(&mut self, pattern: &ast::Pattern, shape: Option<Shape>) {
        self.check_pattern_declarations(pattern);
        let Some(scope) = self.scopes.last_mut() else {
            return;
        };
        let shape = if matches!(pattern.kind, PatternKind::Binding { .. }) {
            shape
        } else {
            None
        };
        let mut names = BTreeMap::new();
        for binding in pattern_binding_names(pattern) {
            if let Some(previous) = names.insert(binding.name.clone(), binding.span) {
                self.diagnostics.push(
                    Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!("duplicate binding `{}` in the same scope", binding.name),
                        binding.span,
                    )
                    .with_related(previous, "previous declaration here"),
                );
            }
            scope.insert(
                binding.name,
                BindingInfo {
                    shape,
                    mutable: binding.mutable,
                },
            );
        }
    }

    fn rebind(&mut self, target: &ast::Expr, shape: Option<Shape>) {
        let ast::ExprKind::Path(path) = &strip_parens(target).kind else {
            return;
        };
        let [segment] = path.segments.as_slice() else {
            return;
        };
        // An implicit capture is a separate field in this closure.
        if let Some(mut binding) = self.lookup_binding(&segment.name) {
            binding.shape = shape;
            let scopes = &mut self.scopes[self.capture_boundary..];
            if let Some(declared) = scopes
                .iter_mut()
                .rev()
                .find_map(|s| s.get_mut(&segment.name))
            {
                *declared = binding;
            } else if let Some(environment) = scopes.first_mut() {
                environment.insert(segment.name.clone(), binding);
            }
        }
    }

    fn lookup(&self, name: &str) -> Option<Shape> {
        self.lookup_binding(name).and_then(|binding| binding.shape)
    }

    fn lookup_binding(&self, name: &str) -> Option<BindingInfo> {
        for (index, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(value) = scope.get(name) {
                return Some(BindingInfo {
                    mutable: value.mutable || index < self.capture_boundary,
                    ..*value
                });
            }
        }
        None
    }

    fn type_shape(&self, ty: &ast::Type) -> Option<Shape> {
        match &ty.kind {
            ast::TypeKind::Reference { .. } => Some(Shape::Reference),
            ast::TypeKind::Primitive(_)
            | ast::TypeKind::Tuple(_)
            | ast::TypeKind::InlineArray { .. }
            | ast::TypeKind::Slice(_)
            | ast::TypeKind::Function { .. } => Some(Shape::Plain),
            ast::TypeKind::Path(path) => {
                let name = path.segments.last()?.name.as_str();
                let definition = self.definitions.type_by_name(name)?;
                if definition.builtin() == Some(BuiltinType::Box) {
                    Some(Shape::Box)
                } else {
                    Some(Shape::Plain)
                }
            }
            ast::TypeKind::Dyn(_)
            | ast::TypeKind::GeneratorFrame { .. }
            | ast::TypeKind::Invalid => None,
        }
    }

    fn check_owned_mutation_allowed(&mut self, target: &ast::Expr, span: Span, action: &str) {
        // A dereference may reach a reference held inside an owned value. Only
        // lowering has the resolved field types to tell that referent storage
        // from an owned `Box` payload, so defer the decision to it.
        if place_has_deref(target) {
            return;
        }
        // A field, index, or slice projection may pass through a reference held
        // inside an owned value. Only lowering has the resolved field types to
        // distinguish that referent from owned storage, so defer those places to
        // the lowering-time mutation check (which also consults solved types).
        if !matches!(strip_parens(target).kind, ExprKind::Path(_)) {
            return;
        }
        let Some((root, name)) = place_root_path(target) else {
            return;
        };
        if self.definitions.value(name).is_some() && !self.scope_contains(name) {
            return;
        }
        let Some(binding) = self.lookup_binding(name) else {
            return;
        };
        if binding.mutable {
            return;
        }
        match binding.shape {
            Some(Shape::Reference) | None => return,
            Some(Shape::Plain | Shape::Box) => {}
        }
        let _ = root;
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("cannot {action} through an immutable binding"),
                span,
            )
            .with_note("use `let @name` (or a mutable parameter) to permit owned mutation"),
        );
    }

    fn global_value(&self, path: &ast::PathExpr) -> Option<&ValueDef> {
        let [segment] = path.segments.as_slice() else {
            return None;
        };
        if self.scope_contains(&segment.name) {
            return None;
        }
        self.definitions.value(&segment.name)
    }

    fn assumption_kind(&self, call: &ast::CallExpr) -> Option<AssumptionKind> {
        AssumptionKind::for_call(call, |name| {
            self.scope_contains(name) || self.definitions.value(name).is_some()
        })
    }

    fn check_assumption(&mut self, kind: AssumptionKind, call: &ast::CallExpr) -> Option<Shape> {
        if self
            .unsafe_scope
            .is_none_or(|depth| depth < self.capture_boundary)
        {
            self.diagnostics.push(kind.needs_unsafe(call.span));
        }
        let input = match kind.operands(call, |inner| self.assumption_kind(inner)) {
            Ok(operands) => operands,
            Err(error) => {
                self.diagnostics.push(error);
                return None;
            }
        };
        for claim in input.claims {
            for anchor in claim.bindings {
                if self.scopes[self.capture_boundary..]
                    .iter()
                    .any(|scope| scope.contains_key(&anchor.name))
                {
                    continue;
                }
                self.diagnostics.push(
                    if self.scope_contains(&anchor.name)
                        || self.definitions.value(&anchor.name).is_some()
                    {
                        claim.kind.needs_binding(anchor.name_span)
                    } else {
                        unresolved_name(anchor)
                    },
                );
            }
        }
        self.walk_expr(input.expression)
    }

    fn check_direct_call(&mut self, path: &ast::PathExpr) {
        let Some(value) = self.global_value(path) else {
            return;
        };
        if value.foreign.is_some() && self.unsafe_scope.is_none() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "calling an external C function requires an `unsafe` block",
                path.span,
            ));
        } else {
            self.check_model_intrinsic(path);
        }
    }

    fn check_model_intrinsic(&mut self, path: &ast::PathExpr) {
        if self.in_foreign_model {
            return;
        }
        if let Some(intrinsic) = self
            .global_value(path)
            .and_then(|value| value.intrinsic)
            .and_then(|id| self.definitions.intrinsic(id))
        {
            if intrinsic.intrinsic_kind == IntrinsicKind::ModelUnknown {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    format!(
                        "{} is only available in the model of an extern function",
                        intrinsic.name
                    ),
                    path.span,
                ));
            }
        }
    }

    fn check_value_path(&mut self, path: &ast::PathExpr) {
        self.check_model_intrinsic(path);
        let Some(first) = path.segments.first() else {
            return;
        };
        if path.segments.len() == 1 {
            if self.scope_contains(&first.name) || self.definitions.value(&first.name).is_some() {
                return;
            }
            if let Some(kind) = AssumptionKind::from_name(&first.name) {
                self.diagnostics.push(kind.needs_direct_call(path.span));
                return;
            }
            self.diagnostics.push(unresolved_name(first));
        } else if let Some(definition) = self.definitions.type_by_name(&first.name) {
            if let [_, variant] = path.segments.as_slice() {
                if definition.variants().is_some()
                    && self
                        .definitions
                        .variant_by_name(definition.id, &variant.name)
                        .is_none()
                {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::UnknownName),
                        format!("unknown variant `{}`", variant.name),
                        variant.name_span,
                    ));
                }
            }
        } else {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    format!("unknown type or value `{}`", first.name),
                    first.name_span,
                )
                .with_note("the first path segment must name a local or a type"),
            );
        }
    }

    fn check_record_path(&mut self, path: &ast::Expr, span: Span) {
        let path = strip_parens(path);
        let path = match &path.kind {
            ExprKind::Generic(generic) => strip_parens(&generic.base),
            _ => path,
        };
        let ExprKind::Path(path) = &path.kind else {
            return;
        };
        let Some(first) = path.segments.first() else {
            return;
        };
        if let Some(definition) = self.definitions.type_by_name(&first.name) {
            if matches!(definition.kind, crate::types::TypeDefKind::ForeignHandle) {
                self.diagnostics.push(Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::Mismatch),
                    "an opaque C handle cannot be constructed as a record",
                    span,
                ));
            }
        } else {
            self.diagnostics.push(
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::UnknownName),
                    format!("unknown type `{}`", first.name),
                    first.name_span,
                )
                .with_note("record construction requires a declared struct or enum type"),
            );
        }
    }

    fn check_place_root(&mut self, expr: &ast::Expr) {
        let Some((root, name)) = place_root_path(expr) else {
            return;
        };
        if !self.scope_contains(name) && self.definitions.value(name).is_some() {
            self.diagnostics.push(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("`{name}` is a global value, not a place"),
                root.span,
            ));
        }
    }

    fn scope_contains(&self, name: &str) -> bool {
        self.scopes
            .iter()
            .rev()
            .any(|scope| scope.contains_key(name))
    }

    fn non_place(&mut self, span: &Span, message: &str) {
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                message.to_owned(),
                *span,
            )
            .with_note("borrows and assignments require a variable, field, index, or dereference"),
        );
    }
}

pub(super) fn strip_parens(expr: &ast::Expr) -> &ast::Expr {
    match &expr.kind {
        ExprKind::Paren(inner) => strip_parens(inner),
        _ => expr,
    }
}

fn place_has_deref(expr: &ast::Expr) -> bool {
    match &expr.kind {
        ExprKind::Paren(inner) => place_has_deref(inner),
        ExprKind::Field(field) => place_has_deref(&field.base),
        ExprKind::Index(index) => place_has_deref(&index.base),
        ExprKind::Slice(slice) => place_has_deref(&slice.base),
        ExprKind::Unary(unary) if unary.op == ast::UnaryOp::Deref => true,
        _ => false,
    }
}

pub(super) fn place_root_path(expr: &ast::Expr) -> Option<(&ast::Expr, &str)> {
    match &expr.kind {
        ExprKind::Path(path) => {
            let [segment] = path.segments.as_slice() else {
                return None;
            };
            Some((expr, segment.name.as_str()))
        }
        ExprKind::Paren(inner) => place_root_path(inner),
        ExprKind::Field(field) => place_root_path(&field.base),
        ExprKind::Index(index) => place_root_path(&index.base),
        ExprKind::Slice(slice) => place_root_path(&slice.base),
        ExprKind::Unary(unary) if unary.op == ast::UnaryOp::Deref => place_root_path(&unary.expr),
        _ => None,
    }
}

pub(crate) fn is_place_expr(expr: &ast::Expr) -> bool {
    match &expr.kind {
        ExprKind::Path(path) => path.segments.len() == 1,
        ExprKind::Paren(inner) => is_place_expr(inner),
        ExprKind::Field(_) | ExprKind::Index(_) => true,
        ExprKind::Unary(unary) if unary.op == ast::UnaryOp::Deref => true,
        _ => false,
    }
}
