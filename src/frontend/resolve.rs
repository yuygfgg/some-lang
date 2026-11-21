//! Lexical name resolution and closure capture collection.
//!
//! This module owns a value-namespace scope stack. Type names are resolved by
//! [`crate::types::definitions::Definitions`] and are deliberately not stored
//! here. Top-level function and generator names enter the outer value scope as
//! globals so calls need no capture.
//!
//! Resolution is a pure frontend operation: no MIR, inference, or runtime state
//! is consulted. Local binding IDs are allocated deterministically per
//! [`ScopeStack`] in declaration order. Capture binding IDs are allocated in
//! the deterministic order needed to initialize nested environments.

use std::collections::BTreeMap;
use std::fmt;

use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode, TypeCode};
use crate::frontend::ast::{self, PatternKind};
use crate::ids::{DefId, Span};
use crate::types::definitions::Definitions;

const MAX_RESOLVE_DEPTH: usize = 512;

/// A deterministic identity for one lexical value binding.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(u32);

impl BindingId {
    pub const fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn raw(self) -> u32 {
        self.0
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Debug for BindingId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BindingId({})", self.0)
    }
}

impl fmt::Display for BindingId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BindingId({})", self.0)
    }
}

/// Whether a binding may be assigned or have its owned fields modified.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BindingMutability {
    Immutable,
    Mutable,
    VacantMutable,
}

/// Where a local binding came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BindingKind {
    Param,
    Let,
    Pattern,
    LoopItem,
    Capture,
    Global,
}

/// One value binding in a lexical scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Binding {
    pub id: BindingId,
    pub mutability: BindingMutability,
    pub declaration: Span,
    pub kind: BindingKind,
}

impl Binding {
    pub const fn new(
        id: BindingId,
        mutability: BindingMutability,
        declaration: Span,
        kind: BindingKind,
    ) -> Self {
        Self {
            id,
            mutability,
            declaration,
            kind,
        }
    }
}

/// A resolved local binding together with its lexical distance from the use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocalRef {
    pub binding: BindingId,
    pub mutability: BindingMutability,
    pub declaration: Span,
    /// Number of lexical scopes crossed to reach the declaration. Zero means
    /// the declaration is in the current scope.
    pub depth: u32,
}

/// The result of resolving one value name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Resolution {
    /// A local visible without crossing a closure boundary.
    Local(LocalRef),
    /// A local reached across one or more closure boundaries. The capture
    /// binding has already been materialized in the innermost crossed closure.
    Capture { binding: Binding, via_depth: u32 },
    /// A top-level function or generator declaration. Globals are never
    /// captured.
    Global(DefId),
}

impl Resolution {
    /// The value binding identity, for locals, captures, and globals alike.
    pub fn binding_id(self) -> Option<BindingId> {
        match self {
            Resolution::Local(local) => Some(local.binding),
            Resolution::Capture { binding, .. } => Some(binding.id),
            Resolution::Global(_) => None,
        }
    }
}

/// One explicit `name = expression` capture, prepared in the enclosing scope.
///
/// `source` is the local binding named by the initializer when the initializer
/// is a simple place such as `x`, `move x`, or `&mut x`. Arbitrary initializers
/// use `None`; they still create a capture field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExplicitCaptureInput {
    pub name: String,
    pub name_span: Span,
    pub source: Option<BindingId>,
}

impl ExplicitCaptureInput {
    pub fn new(name: impl Into<String>, name_span: Span, source: Option<BindingId>) -> Self {
        Self {
            name: name.into(),
            name_span,
            source,
        }
    }
}

/// One capture use recorded while finishing a closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureUse {
    pub name: String,
    /// The capture name span for an explicit capture; the first-use span for an
    /// implicit capture.
    pub span: Span,
    /// The local that supplied the value in the immediately enclosing scope.
    pub source: BindingId,
    /// The environment-field binding declared by the closure.
    pub capture: BindingId,
    pub explicit: bool,
}

/// Captures collected for one closure, in deterministic environment order.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ClosureCaptures {
    /// Explicit captures in written order. The ID is the source local when the
    /// initializer names one, otherwise the created capture field.
    pub explicit: Vec<(String, BindingId)>,
    /// Implicit captures in first-resolved-use order.
    pub implicit: Vec<BindingId>,
    /// Explicit captures first (written order), then implicit captures
    /// (first-use order), with full source/capture details for lowering.
    pub uses: Vec<CaptureUse>,
}

impl ClosureCaptures {
    pub fn is_empty(&self) -> bool {
        self.explicit.is_empty() && self.implicit.is_empty()
    }

    pub fn len(&self) -> usize {
        self.explicit.len() + self.implicit.len()
    }
}

/// The mutability of a `let` binding from its optional `@` and initializer.
pub fn let_mutability(
    mutable: bool,
    has_explicit_type: bool,
    has_initializer: bool,
) -> BindingMutability {
    match (mutable, has_explicit_type, has_initializer) {
        (false, _, _) => BindingMutability::Immutable,
        (true, true, false) => BindingMutability::VacantMutable,
        (true, _, _) => BindingMutability::Mutable,
    }
}

/// One name introduced by a pattern, in written order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PatternBindingName {
    pub name: String,
    pub span: Span,
    pub mutable: bool,
}

/// Walk a pattern in written order and return every binding name.
pub fn pattern_binding_names(pattern: &ast::Pattern) -> Vec<PatternBindingName> {
    let mut names = Vec::new();
    collect_pattern_names(pattern, &mut names);
    names
}

fn collect_pattern_names(pattern: &ast::Pattern, names: &mut Vec<PatternBindingName>) {
    match &pattern.kind {
        PatternKind::Binding {
            name,
            mutable,
            name_span,
        } => names.push(PatternBindingName {
            name: name.clone(),
            span: *name_span,
            mutable: *mutable,
        }),
        PatternKind::Tuple(elements) => {
            for element in elements {
                collect_pattern_names(element, names);
            }
        }
        PatternKind::Struct { fields, .. } => {
            for field in fields {
                collect_pattern_names(&field.pattern, names);
            }
        }
        PatternKind::Variant { payload, .. } => {
            if let Some(payload) = payload {
                for element in payload {
                    collect_pattern_names(element, names);
                }
            }
        }
        PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Invalid => {}
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    Outer,
    Function,
    Block,
    Closure,
}

#[derive(Debug, Clone)]
enum NameEntry {
    Global(DefId),
    Local(Binding),
}

#[derive(Debug, Clone)]
struct Scope {
    kind: ScopeKind,
    names: BTreeMap<String, NameEntry>,
}

impl Scope {
    fn new(kind: ScopeKind) -> Self {
        Self {
            kind,
            names: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone)]
struct ExplicitRecord {
    name: String,
    span: Span,
    source: Option<BindingId>,
    capture: Binding,
}

#[derive(Debug, Clone)]
struct ImplicitRecord {
    name: String,
    span: Span,
    source: BindingId,
    capture: Binding,
}

#[derive(Debug, Clone)]
struct ClosureFrame {
    scope_index: usize,
    explicit: Vec<ExplicitRecord>,
    explicit_names: BTreeMap<String, Span>,
    implicit: Vec<ImplicitRecord>,
    params: Vec<(String, Span)>,
}

/// A value-namespace scope stack used by lowering.
///
/// A fresh stack starts with a single outer scope containing the top-level
/// function and generator names from [`Definitions`]. Callers normally enter a
/// function, resolve each statement in source order, and enter a closure when a
/// closure expression is encountered.
#[derive(Debug, Clone)]
pub struct ScopeStack {
    scopes: Vec<Scope>,
    closures: Vec<ClosureFrame>,
    next_binding: u128,
    resolve_depth: usize,
}

impl ScopeStack {
    /// Create a stack whose outer scope contains every top-level value in
    /// `definitions` as a global.
    pub fn new(definitions: &Definitions) -> Self {
        let mut stack = Self::empty();
        for value in definitions.values() {
            if let Some(name) = definitions.symbol_name(value.name) {
                stack.add_global(name, value.def_id);
            }
        }
        stack
    }

    /// Create a stack with no globals. Useful for isolated resolution tests.
    pub fn empty() -> Self {
        Self {
            scopes: vec![Scope::new(ScopeKind::Outer)],
            closures: Vec::new(),
            next_binding: 0,
            resolve_depth: 0,
        }
    }

    /// Insert or replace one top-level value name in the outer scope.
    pub fn add_global(&mut self, name: &str, def_id: DefId) {
        if let Some(outer) = self.scopes.first_mut() {
            outer
                .names
                .insert(name.to_string(), NameEntry::Global(def_id));
        }
    }

    /// Enter a function body boundary. Any local scopes and open closures from a
    /// previous function are discarded, so nested bodies resolve independently.
    pub fn enter_function(&mut self) {
        self.scopes.truncate(1);
        self.closures.clear();
        self.scopes.push(Scope::new(ScopeKind::Function));
    }

    /// Leave the current function boundary and all scopes nested inside it.
    pub fn exit_function(&mut self) -> Result<(), Diagnostic> {
        if self.closures.last().is_some() {
            return Err(internal("cannot exit a function with an open closure"));
        }
        let Some(top) = self.scopes.last() else {
            return Err(internal("scope stack is empty"));
        };
        if top.kind != ScopeKind::Function {
            return Err(internal("current boundary is not a function"));
        }
        let function_index = self.scopes.len() - 1;
        self.scopes.truncate(function_index);
        Ok(())
    }

    /// Push one lexical block scope.
    pub fn push_scope(&mut self) {
        self.scopes.push(Scope::new(ScopeKind::Block));
    }

    /// Pop the innermost block scope. Function and closure boundaries are not
    /// removed by this method.
    pub fn pop_scope(&mut self) -> Result<(), Diagnostic> {
        match self.scopes.last() {
            Some(scope) if scope.kind == ScopeKind::Block => {
                self.scopes.pop();
                Ok(())
            }
            Some(_) => Err(internal("cannot pop a non-block scope")),
            None => Err(internal("scope stack is empty")),
        }
    }

    /// Enter a closure boundary and declare its explicit capture fields.
    ///
    /// Callers must resolve every capture initializer in the enclosing scope
    /// before calling this method. Capture names become visible only in the
    /// closure body, never in another initializer.
    pub fn enter_closure(&mut self, explicit: &[ExplicitCaptureInput]) -> Result<(), Diagnostic> {
        let mut names = BTreeMap::new();
        for capture in explicit {
            if let Some(previous) = names.get(&capture.name) {
                return Err(capture_duplicate(
                    &capture.name,
                    capture.name_span,
                    *previous,
                ));
            }
            names.insert(capture.name.clone(), capture.name_span);
        }

        let scope_index = self.scopes.len();
        self.scopes.push(Scope::new(ScopeKind::Closure));

        let mut records = Vec::with_capacity(explicit.len());
        for capture in explicit {
            let source_binding = capture.source.and_then(|id| self.find_binding_by_id(id));
            let mutability = source_binding
                .map(|binding| binding.mutability)
                .unwrap_or(BindingMutability::Mutable);
            let binding =
                self.allocate_binding(mutability, capture.name_span, BindingKind::Capture)?;
            if let Some(scope) = self.scopes.get_mut(scope_index) {
                scope
                    .names
                    .insert(capture.name.clone(), NameEntry::Local(binding));
            }
            records.push(ExplicitRecord {
                name: capture.name.clone(),
                span: capture.name_span,
                source: capture.source,
                capture: binding,
            });
        }

        self.closures.push(ClosureFrame {
            scope_index,
            explicit: records,
            explicit_names: names,
            implicit: Vec::new(),
            params: Vec::new(),
        });
        Ok(())
    }

    /// Enter a closure with no explicit captures.
    pub fn enter_closure_empty(&mut self) -> Result<(), Diagnostic> {
        self.enter_closure(&[])
    }

    /// Finish the innermost closure, pop its body scopes, and return captures.
    pub fn finish_closure(&mut self) -> Result<ClosureCaptures, Diagnostic> {
        let Some(frame_index) = self.closures.len().checked_sub(1) else {
            return Err(internal("no closure is open"));
        };
        let frame = self.closures[frame_index].clone();
        if frame.scope_index >= self.scopes.len()
            || self.scopes[frame.scope_index].kind != ScopeKind::Closure
        {
            return Err(internal("closure boundary is not on the scope stack"));
        }

        let outcome = validate_closure(&frame);
        self.scopes.truncate(frame.scope_index);
        self.closures.pop();
        outcome
    }

    /// Alias for [`ScopeStack::finish_closure`].
    pub fn exit_closure(&mut self) -> Result<ClosureCaptures, Diagnostic> {
        self.finish_closure()
    }

    /// Allocate a deterministic binding identity.
    pub fn allocate_binding(
        &mut self,
        mutability: BindingMutability,
        declaration: Span,
        kind: BindingKind,
    ) -> Result<Binding, Diagnostic> {
        if self.next_binding > u128::from(u32::MAX) {
            return Err(internal("local binding identifier space exhausted"));
        }
        let id = BindingId::from_u32(self.next_binding as u32);
        self.next_binding += 1;
        Ok(Binding::new(id, mutability, declaration, kind))
    }

    /// Declare one value binding in the current scope.
    ///
    /// Names in different scopes may shadow each other. A duplicate in the same
    /// scope is rejected.
    pub fn declare(&mut self, name: &str, binding: Binding) -> Result<(), Diagnostic> {
        let span = binding.declaration;
        let Some(scope) = self.scopes.last_mut() else {
            return Err(internal("scope stack is empty"));
        };
        if let Some(existing) = scope.names.get(name) {
            let (previous, message) = match existing {
                NameEntry::Global(_) => (
                    span,
                    format!("duplicate binding `{name}` in the outer scope"),
                ),
                NameEntry::Local(existing) => {
                    let collision =
                        binding.kind == BindingKind::Param && existing.kind == BindingKind::Capture;
                    let message = if collision {
                        format!("parameter `{name}` conflicts with a capture name")
                    } else {
                        format!("duplicate binding `{name}` in the same scope")
                    };
                    (existing.declaration, message)
                }
            };
            return Err(
                Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
                    .with_related(previous, "previous declaration here"),
            );
        }
        scope
            .names
            .insert(name.to_string(), NameEntry::Local(binding));
        Ok(())
    }

    /// Declare a `let` binding with an already chosen mutability.
    pub fn declare_let(
        &mut self,
        name: &str,
        name_span: Span,
        mutability: BindingMutability,
    ) -> Result<Binding, Diagnostic> {
        let binding = self.allocate_binding(mutability, name_span, BindingKind::Let)?;
        self.declare(name, binding)?;
        Ok(binding)
    }

    /// Resolve a name as it appears before a new binding is inserted.
    ///
    /// This is the same operation as [`ScopeStack::resolve`]; it exists to make
    /// initializer ordering explicit at lowering call sites.
    pub fn resolve_before_declare(
        &mut self,
        name: &str,
        span: Span,
    ) -> Result<Resolution, Diagnostic> {
        self.resolve(name, span)
    }

    /// Resolve one value name.
    pub fn resolve(&mut self, name: &str, span: Span) -> Result<Resolution, Diagnostic> {
        let Some((declaration_index, entry)) = self.lookup(name) else {
            return Err(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::UnknownName),
                format!("unresolved name `{name}`"),
                span,
            ));
        };
        let declaration = match entry {
            NameEntry::Global(def_id) => return Ok(Resolution::Global(def_id)),
            NameEntry::Local(binding) => binding,
        };

        let current = self.scopes.len() - 1;
        let depth = u32::try_from(current - declaration_index).unwrap_or(u32::MAX);
        let crossed: Vec<usize> = self
            .closures
            .iter()
            .enumerate()
            .filter(|(_, frame)| frame.scope_index > declaration_index)
            .map(|(index, _)| index)
            .collect();
        if crossed.is_empty() {
            return Ok(Resolution::Local(LocalRef {
                binding: declaration.id,
                mutability: declaration.mutability,
                declaration: declaration.declaration,
                depth,
            }));
        }

        let via_depth = u32::try_from(crossed.len()).unwrap_or(u32::MAX);
        let mut source = declaration;
        let mut result = declaration;
        for closure_index in crossed {
            let frame_scope = self.closures[closure_index].scope_index;
            if let Some(record) = self.closures[closure_index]
                .implicit
                .iter()
                .find(|record| record.source == source.id)
                .cloned()
            {
                source = record.capture;
                result = record.capture;
                continue;
            }

            let capture = self.allocate_binding(source.mutability, span, BindingKind::Capture)?;
            if let Some(scope) = self.scopes.get_mut(frame_scope) {
                scope
                    .names
                    .insert(name.to_string(), NameEntry::Local(capture));
            }
            self.closures[closure_index].implicit.push(ImplicitRecord {
                name: name.to_string(),
                span,
                source: source.id,
                capture,
            });
            source = capture;
            result = capture;
        }

        Ok(Resolution::Capture {
            binding: result,
            via_depth,
        })
    }

    /// Resolve the base name of a place. This is value resolution; field,
    /// index, and dereference handling belong to lowering.
    pub fn resolve_place_base(&mut self, name: &str, span: Span) -> Result<Resolution, Diagnostic> {
        self.resolve(name, span)
    }

    /// Declare function parameters in order, rejecting duplicates.
    pub fn declare_params(
        &mut self,
        params: &[ast::Parameter],
    ) -> Result<Vec<Binding>, Diagnostic> {
        let mut bindings = Vec::with_capacity(params.len());
        for parameter in params {
            let mutability = if parameter.mutable {
                BindingMutability::Mutable
            } else {
                BindingMutability::Immutable
            };
            let binding =
                self.allocate_binding(mutability, parameter.name_span, BindingKind::Param)?;
            if parameter.name != "_" {
                self.declare(&parameter.name, binding)?;
            }
            bindings.push(binding);
        }
        Ok(bindings)
    }

    /// Declare closure parameters in order, rejecting duplicates and capture
    /// name collisions.
    pub fn declare_closure_params(
        &mut self,
        params: &[ast::ClosureParam],
    ) -> Result<Vec<Binding>, Diagnostic> {
        let mut bindings = Vec::with_capacity(params.len());
        for parameter in params {
            if let Some(frame) = self.closures.last() {
                if let Some(capture_span) = frame.explicit_names.get(&parameter.name) {
                    return Err(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!(
                            "closure parameter `{}` conflicts with a capture name",
                            parameter.name
                        ),
                        parameter.name_span,
                    )
                    .with_related(*capture_span, "capture name declared here"));
                }
            }
            let mutability = if parameter.mutable {
                BindingMutability::Mutable
            } else {
                BindingMutability::Immutable
            };
            let binding =
                self.allocate_binding(mutability, parameter.name_span, BindingKind::Param)?;
            if parameter.name != "_" {
                self.declare(&parameter.name, binding)?;
            }
            if let Some(frame) = self.closures.last_mut() {
                frame
                    .params
                    .push((parameter.name.clone(), parameter.name_span));
            }
            bindings.push(binding);
        }
        Ok(bindings)
    }

    /// Declare every binding in a pattern, in written order.
    ///
    /// Duplicate names inside the pattern, or against an existing name in the
    /// same scope, are rejected. `@` pattern bindings are mutable; every other
    /// binding uses `mutability_default`.
    pub fn declare_pattern_bindings(
        &mut self,
        pattern: &ast::Pattern,
        mutability_default: BindingMutability,
    ) -> Result<Vec<Binding>, Diagnostic> {
        self.declare_pattern_bindings_as(pattern, mutability_default, BindingKind::Pattern)
    }

    /// Like [`ScopeStack::declare_pattern_bindings`] with an explicit kind.
    pub fn declare_pattern_bindings_as(
        &mut self,
        pattern: &ast::Pattern,
        mutability_default: BindingMutability,
        kind: BindingKind,
    ) -> Result<Vec<Binding>, Diagnostic> {
        let mut bindings = Vec::new();
        self.declare_pattern_walk(
            pattern,
            mutability_default,
            kind,
            false,
            false,
            false,
            &mut bindings,
        )?;
        Ok(bindings)
    }

    /// Declare the pattern of a `let` statement after its initializer has been
    /// resolved. A single `@` binding with an explicit type and no initializer
    /// becomes vacant-mutable.
    pub fn declare_let_pattern(
        &mut self,
        pattern: &ast::Pattern,
        has_explicit_type: bool,
        has_initializer: bool,
    ) -> Result<Vec<Binding>, Diagnostic> {
        let kind = if matches!(pattern.kind, PatternKind::Binding { .. }) {
            BindingKind::Let
        } else {
            BindingKind::Pattern
        };
        let mut bindings = Vec::new();
        self.declare_pattern_walk(
            pattern,
            BindingMutability::Immutable,
            kind,
            true,
            has_explicit_type,
            has_initializer,
            &mut bindings,
        )?;
        Ok(bindings)
    }

    #[allow(clippy::too_many_arguments)]
    fn declare_pattern_walk(
        &mut self,
        pattern: &ast::Pattern,
        default: BindingMutability,
        kind: BindingKind,
        vacant_allowed: bool,
        has_explicit_type: bool,
        has_initializer: bool,
        bindings: &mut Vec<Binding>,
    ) -> Result<(), Diagnostic> {
        match &pattern.kind {
            PatternKind::Binding {
                name,
                mutable,
                name_span,
            } => {
                let mutability = if *mutable {
                    if vacant_allowed && has_explicit_type && !has_initializer {
                        BindingMutability::VacantMutable
                    } else {
                        BindingMutability::Mutable
                    }
                } else {
                    default
                };
                let binding = self.allocate_binding(mutability, *name_span, kind)?;
                self.declare(name, binding)?;
                bindings.push(binding);
                Ok(())
            }
            PatternKind::Tuple(elements) => {
                for element in elements {
                    self.declare_pattern_walk(
                        element,
                        default,
                        kind,
                        false,
                        has_explicit_type,
                        has_initializer,
                        bindings,
                    )?;
                }
                Ok(())
            }
            PatternKind::Struct { fields, .. } => {
                for field in fields {
                    self.declare_pattern_walk(
                        &field.pattern,
                        default,
                        kind,
                        false,
                        has_explicit_type,
                        has_initializer,
                        bindings,
                    )?;
                }
                Ok(())
            }
            PatternKind::Variant { payload, .. } => {
                if let Some(payload) = payload {
                    for element in payload {
                        self.declare_pattern_walk(
                            element,
                            default,
                            kind,
                            false,
                            has_explicit_type,
                            has_initializer,
                            bindings,
                        )?;
                    }
                }
                Ok(())
            }
            PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Invalid => Ok(()),
        }
    }

    /// Resolve a block expression, pushing its lexical scope. The initializer of
    /// each `let` is resolved before its pattern bindings are declared.
    pub fn resolve_block_expr(&mut self, block: &ast::Block) -> Result<(), Diagnostic> {
        self.push_scope();
        let result = self.resolve_block_contents(block);
        if result.is_ok() {
            self.pop_scope()
        } else {
            let _ = self.pop_scope();
            result
        }
    }

    /// Resolve one expression, declaring locals and collecting captures where
    /// the syntax introduces them. Type paths are left to declaration
    /// resolution.
    pub fn resolve_expr(&mut self, expr: &ast::Expr) -> Result<(), Diagnostic> {
        if self.resolve_depth >= MAX_RESOLVE_DEPTH {
            return Err(Diagnostic::new(
                DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation),
                "name resolution nesting depth limit exceeded",
                expr.span,
            )
            .with_note("this is a structured source rejection, not an internal defect"));
        }
        self.resolve_depth += 1;
        let result = self.resolve_expr_inner(expr);
        self.resolve_depth = self.resolve_depth.saturating_sub(1);
        result
    }

    fn resolve_expr_inner(&mut self, expr: &ast::Expr) -> Result<(), Diagnostic> {
        match &expr.kind {
            ast::ExprKind::Int(_)
            | ast::ExprKind::Float(_)
            | ast::ExprKind::String(_)
            | ast::ExprKind::Bool(_)
            | ast::ExprKind::Invalid => Ok(()),
            ast::ExprKind::Path(path) => {
                if let [segment] = path.segments.as_slice() {
                    self.resolve(&segment.name, segment.name_span)?;
                }
                Ok(())
            }
            ast::ExprKind::Tuple(elements) | ast::ExprKind::Array(elements) => {
                for element in elements {
                    self.resolve_expr(element)?;
                }
                Ok(())
            }
            ast::ExprKind::Record(record) => {
                for field in &record.fields {
                    self.resolve_expr(&field.value)?;
                }
                Ok(())
            }
            ast::ExprKind::Block(block) | ast::ExprKind::UnsafeBlock(block) => {
                self.resolve_block_expr(block)
            }
            ast::ExprKind::If(if_expr) => {
                self.resolve_expr(&if_expr.condition)?;
                self.resolve_block_expr(&if_expr.then_branch)?;
                if let Some(else_branch) = &if_expr.else_branch {
                    match else_branch {
                        ast::ElseBranch::Block(block) => self.resolve_block_expr(block)?,
                        ast::ElseBranch::If(if_expr) => self.resolve_expr(&ast::Expr {
                            kind: ast::ExprKind::If(if_expr.clone()),
                            span: if_expr.span,
                        })?,
                    }
                }
                Ok(())
            }
            ast::ExprKind::Match(match_expr) => {
                self.resolve_expr(&match_expr.operand)?;
                for arm in &match_expr.arms {
                    self.push_scope();
                    let result = (|| {
                        self.declare_pattern_bindings(&arm.pattern, BindingMutability::Immutable)?;
                        self.resolve_expr(&arm.body)
                    })();
                    let popped = self.pop_scope();
                    result?;
                    popped?;
                }
                Ok(())
            }
            ast::ExprKind::While(while_expr) => {
                self.resolve_expr(&while_expr.condition)?;
                self.resolve_block_expr(&while_expr.body)
            }
            ast::ExprKind::For(for_expr) => {
                self.resolve_expr(&for_expr.iter)?;
                self.push_scope();
                let result = (|| {
                    self.declare_pattern_bindings_as(
                        &for_expr.pattern,
                        BindingMutability::Immutable,
                        BindingKind::LoopItem,
                    )?;
                    self.resolve_block_expr(&for_expr.body)
                })();
                let popped = self.pop_scope();
                result?;
                popped
            }
            ast::ExprKind::Closure(closure) => {
                self.resolve_closure_expr(closure)?;
                Ok(())
            }
            ast::ExprKind::Unary(unary) => self.resolve_expr(&unary.expr),
            ast::ExprKind::Binary(binary) => {
                self.resolve_expr(&binary.lhs)?;
                self.resolve_expr(&binary.rhs)
            }
            ast::ExprKind::Call(call) => {
                self.resolve_expr(&call.callee)?;
                for argument in &call.args {
                    self.resolve_expr(&argument.expr)?;
                }
                Ok(())
            }
            ast::ExprKind::Field(field) => self.resolve_expr(&field.base),
            ast::ExprKind::Index(index) => {
                self.resolve_expr(&index.base)?;
                self.resolve_expr(&index.index)
            }
            ast::ExprKind::Slice(slice) => {
                self.resolve_expr(&slice.base)?;
                if let Some(start) = &slice.start {
                    self.resolve_expr(start)?;
                }
                if let Some(end) = &slice.end {
                    self.resolve_expr(end)?;
                }
                Ok(())
            }
            ast::ExprKind::Generic(generic) => self.resolve_expr(&generic.base),
            ast::ExprKind::Cast(cast) => self.resolve_expr(&cast.expr),
            ast::ExprKind::Try(inner) | ast::ExprKind::Paren(inner) => self.resolve_expr(inner),
        }
    }

    /// Resolve a closure expression. Explicit initializers run in the enclosing
    /// scope; parameters and the body run inside the new closure scope.
    pub fn resolve_closure_expr(
        &mut self,
        closure: &ast::ClosureExpr,
    ) -> Result<ClosureCaptures, Diagnostic> {
        let mut explicit = Vec::with_capacity(closure.captures.len());
        for capture in &closure.captures {
            self.resolve_expr(&capture.init)?;
            let source = self.simple_binding_for_expr(&capture.init);
            explicit.push(ExplicitCaptureInput::new(
                capture.name.clone(),
                capture.name_span,
                source,
            ));
        }

        self.enter_closure(&explicit)?;
        let result = (|| {
            self.declare_closure_params(&closure.params)?;
            self.resolve_expr(&closure.body)?;
            self.finish_closure()
        })();

        if result.is_err() {
            let _ = self.abort_closure();
        }
        result
    }

    fn resolve_block_contents(&mut self, block: &ast::Block) -> Result<(), Diagnostic> {
        for statement in &block.stmts {
            match &statement.kind {
                ast::StmtKind::Let(let_stmt) => {
                    if let Some(init) = &let_stmt.init {
                        self.resolve_expr(init)?;
                    }
                    self.declare_let_pattern(
                        &let_stmt.pattern,
                        let_stmt.ty.is_some(),
                        let_stmt.init.is_some(),
                    )?;
                }
                ast::StmtKind::Assign(assign) => {
                    self.resolve_expr(&assign.target)?;
                    self.resolve_expr(&assign.value)?;
                }
                ast::StmtKind::Drop(expr) => self.resolve_expr(expr)?,
                ast::StmtKind::Yield(expr) | ast::StmtKind::Return(expr) => {
                    if let Some(expr) = expr {
                        self.resolve_expr(expr)?;
                    }
                }
                ast::StmtKind::Break | ast::StmtKind::Continue | ast::StmtKind::Invalid => {}
                ast::StmtKind::Expr { expr, .. } => self.resolve_expr(expr)?,
                ast::StmtKind::Block(block) => self.resolve_block_expr(block)?,
            }
        }
        Ok(())
    }

    fn lookup(&self, name: &str) -> Option<(usize, NameEntry)> {
        for (index, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(entry) = scope.names.get(name) {
                return Some((index, entry.clone()));
            }
        }
        None
    }

    fn find_binding_by_id(&self, id: BindingId) -> Option<Binding> {
        for scope in self.scopes.iter().rev() {
            for entry in scope.names.values() {
                if let NameEntry::Local(binding) = entry {
                    if binding.id == id {
                        return Some(*binding);
                    }
                }
            }
        }
        None
    }

    fn simple_binding_for_expr(&mut self, expr: &ast::Expr) -> Option<BindingId> {
        match &expr.kind {
            ast::ExprKind::Path(path) => {
                let [segment] = path.segments.as_slice() else {
                    return None;
                };
                match self.resolve(&segment.name, segment.name_span) {
                    Ok(Resolution::Local(local)) => Some(local.binding),
                    Ok(Resolution::Capture { binding, .. }) => Some(binding.id),
                    Ok(Resolution::Global(_)) | Err(_) => None,
                }
            }
            ast::ExprKind::Paren(inner) => self.simple_binding_for_expr(inner),
            ast::ExprKind::Unary(unary)
                if matches!(
                    unary.op,
                    ast::UnaryOp::Move
                        | ast::UnaryOp::Ref
                        | ast::UnaryOp::RefMut
                        | ast::UnaryOp::Pos
                        | ast::UnaryOp::Neg
                ) =>
            {
                self.simple_binding_for_expr(&unary.expr)
            }
            _ => None,
        }
    }

    fn abort_closure(&mut self) -> Result<(), Diagnostic> {
        let Some(frame) = self.closures.last().cloned() else {
            return Ok(());
        };
        self.scopes.truncate(frame.scope_index);
        self.closures.pop();
        Ok(())
    }
}

fn validate_closure(frame: &ClosureFrame) -> Result<ClosureCaptures, Diagnostic> {
    for (name, span) in &frame.params {
        if let Some(capture_span) = frame.explicit_names.get(name) {
            return Err(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("closure parameter `{name}` conflicts with a capture name"),
                *span,
            )
            .with_related(*capture_span, "capture name declared here"));
        }
    }

    let mut names: BTreeMap<&str, Span> = BTreeMap::new();
    for capture in &frame.explicit {
        if let Some(previous) = names.insert(&capture.name, capture.span) {
            return Err(capture_duplicate(&capture.name, capture.span, previous));
        }
    }
    for capture in &frame.implicit {
        if let Some(previous) = names.insert(&capture.name, capture.span) {
            return Err(capture_duplicate(&capture.name, capture.span, previous));
        }
    }

    let mut explicit = Vec::with_capacity(frame.explicit.len());
    let mut uses = Vec::with_capacity(frame.explicit.len() + frame.implicit.len());
    for capture in &frame.explicit {
        let source = capture.source.unwrap_or(capture.capture.id);
        explicit.push((capture.name.clone(), source));
        uses.push(CaptureUse {
            name: capture.name.clone(),
            span: capture.span,
            source,
            capture: capture.capture.id,
            explicit: true,
        });
    }

    let implicit = frame
        .implicit
        .iter()
        .map(|capture| capture.source)
        .collect::<Vec<_>>();
    for capture in &frame.implicit {
        uses.push(CaptureUse {
            name: capture.name.clone(),
            span: capture.span,
            source: capture.source,
            capture: capture.capture.id,
            explicit: false,
        });
    }

    Ok(ClosureCaptures {
        explicit,
        implicit,
        uses,
    })
}

fn capture_duplicate(name: &str, span: Span, previous: Span) -> Diagnostic {
    Diagnostic::new(
        DiagnosticCode::Type(TypeCode::Mismatch),
        format!("duplicate capture name `{name}`"),
        span,
    )
    .with_related(previous, "first capture with this name is here")
}

fn internal(message: &str) -> Diagnostic {
    Diagnostic::new(
        DiagnosticCode::Internal(InternalCode::InvariantViolation),
        message,
        Span::synthetic(),
    )
}
