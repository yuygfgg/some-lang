//! An erased interface stores a reference or an owned payload under a tag.
//! A Box<dyn I> keeps both the tag and its concrete payload in the allocation.
//! Only reference views dispatch operations.

mod projection;

use super::build::{argument, binding, call, path, take, unary};
use super::registry::{same_type, substitute, type_key, Bindings, Registry};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::*;
use crate::ids::Span;
use crate::types::{markers::Marker, RefMode};
pub(super) use projection::projection_mode;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct DynamicViews {
    views: Vec<View>,
    indices: BTreeMap<String, usize>,
    layouts: BTreeMap<String, Layout>,
    conversions: BTreeSet<(usize, usize, Conversion)>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Conversion {
    Narrow,
    Borrow,
}

impl Conversion {
    fn name(self, source: usize, dest: usize) -> String {
        let op = match self {
            Self::Narrow => "as",
            Self::Borrow => "borrow",
        };
        format!("<dyn:{source}:{op}:{dest}>")
    }
}

// All instantiations of an interface share the enum and its variant numbers.
// Only receivers erased to a particular instantiation can reach its methods.
struct Layout {
    span: Span,
    storage: Storage,
    parameters: Vec<GenericParam>,
    receivers: Vec<Type>,
    /// Missing thread guarantees stay inaccessible after erasure.
    excluded_markers: Vec<&'static str>,
}

impl Layout {
    fn member(&mut self, ty: &Type) -> usize {
        if let Some(id) = self.receivers.iter().position(|r| same_type(r, ty)) {
            return id;
        }
        self.receivers.push(ty.clone());
        self.receivers.len() - 1
    }
}

struct View {
    name: String,
    erased: Type,
    syntax: Type,
    interface: String,
    arguments: Vec<Type>,
    storage: Storage,
    operations: Vec<(String, Vec<Type>)>,
    members: BTreeSet<usize>,
    methods: BTreeMap<usize, FnDef>,
    projections: BTreeMap<(RefMode, Option<String>), projection::Projection>,
    abstract_erasure: bool,
    parameters: Vec<GenericParam>,
}

impl View {
    fn match_members(&self, operand: Expr, mut arms: Vec<MatchArm>, layout: &Layout) -> Block {
        if !arms.is_empty() && self.members.len() < layout.receivers.len() {
            let span = operand.span;
            arms.push(MatchArm {
                pattern: Pattern {
                    kind: PatternKind::Wildcard,
                    span,
                },
                body: call(var("abort", span), vec![], span),
                span,
            });
        }
        match_body(operand, arms)
    }

    // Restore the exclusive reference after the implementation's reborrow.
    // A second call can then use the same view. The ordinary loan checker
    // validates the returned value together with the restored reference.
    fn restore_after_dispatch(&self, id: usize, f: &FnDef, invoke: Expr) -> Expr {
        let span = invoke.span;
        let returns_value = !matches!(
            f.result.kind,
            TypeKind::Primitive(crate::frontend::token::PrimitiveType::Void)
        );
        let first = if returns_value {
            StmtKind::Let(LetStmt {
                pattern: binding("<result>", span),
                ty: None,
                init: Some(invoke),
                span,
            })
        } else {
            StmtKind::Expr {
                expr: invoke,
                semicolon: true,
            }
        };
        let restore = StmtKind::Assign(AssignStmt {
            target: unary(UnaryOp::Deref, var(&f.params[0].name, span)),
            op: None,
            op_span: span,
            value: self.construct(id, unary(UnaryOp::Move, var("<receiver>", span))),
            span,
        });
        let mut stmts = vec![
            Stmt { kind: first, span },
            Stmt {
                kind: restore,
                span,
            },
        ];
        if returns_value {
            stmts.push(Stmt {
                kind: StmtKind::Expr {
                    expr: unary(UnaryOp::Move, var("<result>", span)),
                    semicolon: false,
                },
                span,
            });
        }
        Expr {
            kind: ExprKind::Block(Block {
                stmts,
                span,
                invalid: false,
            }),
            span,
        }
    }

    fn construct(&self, id: usize, value: Expr) -> Expr {
        let span = value.span;
        let callee = Expr {
            kind: ExprKind::Path(path(&[&self.name, &format!("R{id}")], span)),
            span,
        };
        let TypeKind::Path(layout) = &self.erased.kind else {
            unreachable!()
        };
        let callee = super::apply_type_arguments(callee, layout.segments[0].args.clone(), span);
        call(callee, vec![argument(value, false)], span)
    }

    fn arm(&self, id: usize, body: Expr) -> MatchArm {
        let span = body.span;
        let payload = binding("<receiver>", span);
        let pattern = Pattern {
            kind: PatternKind::Variant {
                path: path(&[&self.name, &format!("R{id}")], span),
                payload: Some(vec![payload]),
            },
            span,
        };
        MatchArm {
            pattern,
            body,
            span,
        }
    }
}

fn match_body(operand: Expr, arms: Vec<MatchArm>) -> Block {
    let span = operand.span;
    // The view is uninhabited if the program has no erasure sites for it.
    let expr = if arms.is_empty() {
        call(var("abort", span), vec![], span)
    } else {
        Expr {
            kind: ExprKind::Match(Box::new(MatchExpr {
                operand: Box::new(operand),
                arms,
                span,
            })),
            span,
        }
    };
    Block {
        stmts: vec![Stmt {
            kind: StmtKind::Expr {
                expr,
                semicolon: false,
            },
            span,
        }],
        span,
        invalid: false,
    }
}

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
}

fn ident_type(name: &str, span: Span) -> Type {
    super::named(name, vec![], span)
}

fn reference(mutable: bool, target: Type, span: Span) -> Type {
    Type {
        kind: TypeKind::Reference {
            mutable,
            target: Box::new(target),
        },
        span,
        vacant: false,
    }
}

fn var(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Path(path(&[name], span)),
        span,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Storage {
    Shared,
    Exclusive,
    Owned,
}

impl Storage {
    fn borrow(mutable: bool) -> Self {
        if mutable {
            Self::Exclusive
        } else {
            Self::Shared
        }
    }

    fn wrap(self, ty: Type, span: Span) -> Type {
        match self {
            Self::Owned => ty,
            Self::Shared | Self::Exclusive => reference(self == Self::Exclusive, ty, span),
        }
    }

    // Borrow the tagged payload in place. A view already holds a reference,
    // so the loan must cover both the tag and the reborrow of its payload.
    fn loan(
        self,
        value: Expr,
        mutable: bool,
        temps: &mut super::build::Temporaries,
    ) -> Result<Expr, Diagnostic> {
        if self == Self::Owned {
            let op = if mutable {
                UnaryOp::RefMut
            } else {
                UnaryOp::Ref
            };
            return Ok(unary(op, unary(UnaryOp::Deref, value)));
        }
        Self::borrow(mutable).check_source(self, value.span)?;
        let op = if mutable {
            UnaryOp::ReborrowView
        } else {
            UnaryOp::Ref
        };
        Ok(unary(op, temps.place("<view>", value)))
    }

    fn borrowed_receiver(self, value: Expr, mutable: bool) -> Expr {
        if self == Self::Owned {
            return unary(UnaryOp::Move, value);
        }
        // A pattern over a borrowed view lends a reference to its reference.
        let op = if mutable {
            UnaryOp::RefMut
        } else {
            UnaryOp::Ref
        };
        unary(op, unary(UnaryOp::Deref, unary(UnaryOp::Deref, value)))
    }

    fn check_source(self, source: Self, span: Span) -> Result<(), Diagnostic> {
        match (source, self) {
            (Self::Owned, Self::Owned) => Ok(()),
            (_, Self::Owned) => Err(error(
                span,
                "a borrowed view cannot supply an owned interface",
            )),
            (Self::Owned, _) => Err(error(span, "borrow the boxed receiver with &* or &mut *")),
            (Self::Shared, Self::Exclusive) => Err(error(
                span,
                "a shared reference cannot provide a mutable interface view",
            )),
            _ => Ok(()),
        }
    }
}

fn view_syntax(ty: &Type) -> Option<(Storage, &PathType)> {
    match &ty.kind {
        TypeKind::Dyn(path) => Some((Storage::Owned, path)),
        TypeKind::Reference { mutable, target } => {
            let TypeKind::Dyn(path) = &target.kind else {
                return None;
            };
            Some((Storage::borrow(*mutable), path))
        }
        _ => None,
    }
}

pub(super) fn borrow_mode(ty: &Type) -> Option<RefMode> {
    match view_syntax(ty)?.0 {
        Storage::Owned => None,
        Storage::Shared => Some(RefMode::Shared),
        Storage::Exclusive => Some(RefMode::Exclusive),
    }
}

fn boxed_payload(ty: &Type) -> Option<&Type> {
    let TypeKind::Path(path) = &ty.kind else {
        return None;
    };
    let [head] = path.segments.as_slice() else {
        return None;
    };
    let [payload] = head.args.as_slice() else {
        return None;
    };
    (head.name == "Box").then_some(payload)
}

fn contains_param(ty: &Type, param: &str) -> bool {
    let mut bindings = Bindings::new();
    bindings.insert(param.into(), ident_type("<erased receiver>", ty.span));
    !same_type(ty, &substitute(ty, &bindings))
}

fn conversion_parameters(from: &View, to: &View) -> Vec<GenericParam> {
    let mut names = BTreeSet::new();
    from.parameters
        .iter()
        .chain(&to.parameters)
        .filter(|param| names.insert(&param.name))
        .cloned()
        .collect()
}

impl DynamicViews {
    fn index(&self, ty: &Type) -> Option<usize> {
        self.indices.get(&type_key(ty)).copied()
    }

    fn register(
        &mut self,
        ty: &Type,
        assumptions: &[GenericParam],
        reg: &Registry,
    ) -> Result<Option<usize>, Diagnostic> {
        if let Some(index) = self.index(ty) {
            return Ok(Some(index));
        }
        let Some((storage, path)) = view_syntax(ty) else {
            return Ok(None);
        };
        let last = path
            .segments
            .last()
            .ok_or_else(|| error(ty.span, "missing interface name"))?;
        let interface = path
            .segments
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>()
            .join("::");
        let operations = reg.view(&interface, &last.args, ty.span)?;
        for (name, _) in &operations {
            let f = reg
                .operation(name)
                .ok_or_else(|| error(ty.span, "missing interface operation"))?;
            let receiver = &f.generics[0].name;
            for hidden in super::generics_with_hidden(&f.generics)
                .iter()
                .skip(f.generics.len())
            {
                if f.params.iter().any(|p| contains_param(&p.ty, &hidden.name))
                    || contains_param(&f.result, &hidden.name)
                {
                    return Err(error(ty.span,format!("dynamic operation `{name}` uses hidden type `{}` in its signature; expose that type as an interface argument",hidden.name)));
                }
            }
            let Some(first) = f.params.first() else {
                return Err(error(
                    ty.span,
                    format!("dynamic operation `{name}` needs a borrowed receiver"),
                ));
            };
            let TypeKind::Reference {
                mutable: exclusive,
                target,
            } = &first.ty.kind
            else {
                return Err(error(
                    ty.span,
                    format!("dynamic operation `{name}` needs a borrowed receiver"),
                ));
            };
            if !same_type(target, &ident_type(receiver, ty.span))
                || f.params
                    .iter()
                    .skip(1)
                    .any(|p| contains_param(&p.ty, receiver))
                || contains_param(&f.result, receiver)
            {
                return Err(error(ty.span, format!("dynamic operation `{name}` must use its erased type only in the receiver parameter")));
            }
            if *exclusive && storage == Storage::Shared {
                return Err(error(
                    ty.span,
                    format!("dynamic operation `{name}` requires a mutable interface reference"),
                ));
            }
        }
        let mode = match storage {
            Storage::Shared => "ref",
            Storage::Exclusive => "mut",
            Storage::Owned => "box",
        };
        let name = format!("<dyn:{mode}:{interface}>");
        let parameters = super::generics_with_hidden(assumptions)
            .into_iter()
            .filter(|p| contains_param(ty, &p.name))
            .collect();
        let mut specializes = false;
        let arguments = last
            .args
            .iter()
            .map(|arg| self.lower_type(arg, assumptions, reg, &mut specializes))
            .collect::<Result<Vec<_>, _>>()?;
        let erased = super::named(&name, arguments, ty.span);
        let markers = reg.view_marker_facts(path, ty.span)?;
        let excluded_markers = [Marker::Send, Marker::Sync]
            .into_iter()
            .filter(|&m| {
                let required = match storage {
                    Storage::Shared => m.through_reference(RefMode::Shared),
                    Storage::Exclusive | Storage::Owned => m,
                };
                markers.get(required.name()) != Some(&true)
            })
            .map(Marker::name)
            .collect();
        self.layouts.entry(name.clone()).or_insert_with(|| Layout {
            span: ty.span,
            storage,
            parameters: (0..last.args.len())
                .map(|i| GenericParam {
                    name: format!("<type:{i}>"),
                    bounds: vec![],
                    span: ty.span,
                })
                .collect(),
            receivers: vec![],
            excluded_markers,
        });
        let index = self.views.len();
        self.indices.insert(type_key(ty), index);
        self.indices.insert(type_key(&erased), index);
        self.views.push(View {
            name,
            erased,
            syntax: ty.clone(),
            interface,
            arguments: last.args.clone(),
            storage,
            operations,
            members: BTreeSet::new(),
            methods: BTreeMap::new(),
            projections: BTreeMap::new(),
            abstract_erasure: false,
            parameters,
        });
        Ok(Some(index))
    }

    pub(crate) fn lower_type(
        &mut self,
        ty: &Type,
        assumptions: &[GenericParam],
        reg: &Registry,
        specializes: &mut bool,
    ) -> Result<Type, Diagnostic> {
        // The owning representation is valid only as the immediate payload of a box.
        if matches!(ty.kind, TypeKind::Dyn(_)) {
            return Err(error(
                ty.span,
                "a dynamic interface requires a reference or Box",
            ));
        }
        let payload = boxed_payload(ty).filter(|t| matches!(t.kind, TypeKind::Dyn(_)));
        if let Some(index) = self.register(payload.unwrap_or(ty), assumptions, reg)? {
            *specializes |= !self.views[index].parameters.is_empty();
            let mut lowered = self.views[index].erased.clone();
            if payload.is_some() {
                lowered = super::named("Box", vec![lowered], ty.span);
            }
            lowered.vacant = ty.vacant;
            return Ok(lowered);
        }
        let mut result = ty.clone();
        let mut lower = |component: &mut Type| -> Result<(), Diagnostic> {
            *component = self.lower_type(component, assumptions, reg, specializes)?;
            Ok(())
        };
        match &mut result.kind {
            TypeKind::Dyn(_) => unreachable!(),
            TypeKind::Path(p) => {
                for arg in p.segments.iter_mut().flat_map(|s| &mut s.args) {
                    lower(arg)?;
                }
            }
            TypeKind::Reference { target, .. }
            | TypeKind::Slice(target)
            | TypeKind::InlineArray {
                element: target, ..
            } => lower(target)?,
            TypeKind::Function { params, result } => {
                for p in params {
                    lower(p)?;
                }
                lower(result)?;
            }
            TypeKind::Tuple(items) => {
                for item in items {
                    lower(item)?;
                }
            }
            TypeKind::GeneratorFrame {
                arguments, yielded, ..
            } => {
                for arg in arguments {
                    lower(arg)?;
                }
                lower(yielded)?;
            }
            TypeKind::Primitive(_) | TypeKind::Invalid => {}
        }
        Ok(result)
    }

    pub(crate) fn coerce(
        &mut self,
        expr: &mut Expr,
        actual: &Type,
        expected: &Type,
        assumptions: &[GenericParam],
        reg: &Registry,
    ) -> Result<bool, Diagnostic> {
        if matches!(
            actual.kind,
            TypeKind::Primitive(crate::frontend::token::PrimitiveType::Never)
        ) {
            return Ok(false);
        }
        let Some(index) = self.register(expected, assumptions, reg)? else {
            if let (Some(from), Some(to)) = (boxed_payload(actual), boxed_payload(expected)) {
                if matches!(to.kind, TypeKind::Dyn(_)) && !same_type(from, to) {
                    return Err(error(expr.span, "construct the interface box with `boxed(value)` to select its payload layout"));
                }
            }
            return Ok(false);
        };
        if let Some(source) = self.register(actual, assumptions, reg)? {
            if source == index {
                return Ok(false);
            }
            let (src, dst) = (&self.views[source], &self.views[index]);
            dst.storage.check_source(src.storage, expr.span)?;
            self.check_subset(source, index, expr.span, reg)?;
            self.convert(expr, source, index, Conversion::Narrow);
            return Ok(true);
        }
        let view = &mut self.views[index];
        let (source, target) = match (&actual.kind, view.storage) {
            (_, Storage::Owned) => (Storage::Owned, actual),
            (TypeKind::Reference { mutable, target }, _) => (Storage::borrow(*mutable), &**target),
            _ => {
                return Err(error(
                    expr.span,
                    "borrow the receiver before converting it to an interface view",
                ))
            }
        };
        view.storage.check_source(source, expr.span)?;
        reg.check_view_in(
            &view.interface,
            &view.arguments,
            target,
            assumptions,
            expr.span,
        )?;
        let abstract_receiver = !view.parameters.is_empty()
            || super::generics_with_hidden(assumptions)
                .iter()
                .any(|p| contains_param(target, &p.name));
        let span = expr.span;
        let mut value = take(expr);
        if source == Storage::Exclusive && view.storage == Storage::Shared {
            value = unary(UnaryOp::Ref, unary(UnaryOp::Deref, value));
        }
        if abstract_receiver {
            view.abstract_erasure = true;
            *expr = call(
                var(&format!("<dyn:{index}:erase>"), span),
                vec![argument(value, false)],
                span,
            );
        } else {
            let id = self.layouts.get_mut(&view.name).unwrap().member(target);
            view.members.insert(id);
            *expr = view.construct(id, value);
        }
        Ok(true)
    }

    fn check_subset(
        &self,
        source: usize,
        dest: usize,
        span: Span,
        reg: &Registry,
    ) -> Result<(), Diagnostic> {
        let (src, dst) = (&self.views[source], &self.views[dest]);
        if source != dest
            && !reg.view_contains(
                (&src.interface, &src.arguments),
                (&dst.interface, &dst.arguments),
                span,
            )?
        {
            return Err(error(
                span,
                "the source interface does not guarantee the requested interface view",
            ));
        }
        Ok(())
    }

    fn convert(&mut self, expr: &mut Expr, source: usize, dest: usize, kind: Conversion) {
        self.conversions.insert((source, dest, kind));
        let span = expr.span;
        *expr = call(
            var(&kind.name(source, dest), span),
            vec![argument(take(expr), false)],
            span,
        );
    }

    /// Borrow a box payload or reborrow a reference stored in a dynamic view.
    /// The generated conversion receives a loan of the tag in both cases.
    pub(super) fn borrow_payload(
        &mut self,
        value: Expr,
        owner: &Type,
        result: &Type,
        assumptions: &[GenericParam],
        reg: &Registry,
    ) -> Result<Expr, Diagnostic> {
        let source = self
            .register(boxed_payload(owner).unwrap_or(owner), assumptions, reg)?
            .expect("dynamic owner");
        let dest = self
            .register(result, assumptions, reg)?
            .expect("borrowed interface");
        self.check_subset(source, dest, value.span, reg)?;
        let storage = self.views[source].storage;
        let mutable = self.views[dest].storage == Storage::Exclusive;
        let mut temps = super::build::Temporaries::default();
        let mut loan = storage.loan(value, mutable, &mut temps)?;
        self.convert(&mut loan, source, dest, Conversion::Borrow);
        Ok(temps.finish(loan))
    }

    pub(crate) fn dispatch(
        &mut self,
        name: &str,
        receiver: &Type,
        explicit: &[Type],
        assumptions: &[GenericParam],
        reg: &Registry,
    ) -> Result<Option<FnDef>, Diagnostic> {
        let Some(index) = self.register(receiver, assumptions, reg)? else {
            return Ok(None);
        };
        let view = &mut self.views[index];
        if view.storage == Storage::Owned {
            return Ok(None);
        }
        let mut candidates = view
            .operations
            .iter()
            .enumerate()
            .filter(|(_, (op, args))| {
                op == name
                    && args.len() >= explicit.len()
                    && args.iter().zip(explicit).all(|(t, u)| same_type(t, u))
            });
        let Some((slot, (_, args))) = candidates.next() else {
            return Err(error(
                receiver.span,
                format!("operation `{name}` is absent from the dynamic interface"),
            ));
        };
        if candidates.next().is_some() {
            return Err(error(receiver.span, format!("supply type arguments to select an instantiation of dynamic operation `{name}`")));
        }
        if let Some(f) = view.methods.get(&slot) {
            return Ok(Some(f.clone()));
        }
        let mut f = reg.operation(name).unwrap().clone();
        let bindings: Bindings = f
            .generics
            .iter()
            .skip(1)
            .zip(args)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect();
        f.generics = view.parameters.clone();
        f.selector = None;
        f.name = format!("<dyn:{index}:call:{slot}>");
        f.span = view.syntax.span;
        f.result = substitute(&f.result, &bindings);
        for (i, p) in f.params.iter_mut().enumerate() {
            p.name = format!("<arg:{i}>");
            p.ty = substitute(&p.ty, &bindings);
        }
        let erased = view.erased.clone();
        f.params[0].ty = if view.storage == Storage::Exclusive {
            reference(true, erased, receiver.span)
        } else {
            erased
        };
        view.methods.insert(slot, f.clone());
        Ok(Some(f))
    }

    pub(super) fn receiver_argument(
        &self,
        receiver: &Type,
        value: Expr,
        temps: &mut super::build::Temporaries,
    ) -> Expr {
        if self
            .index(receiver)
            .is_some_and(|i| self.views[i].storage == Storage::Exclusive)
        {
            unary(UnaryOp::ReborrowView, temps.place("<view>", value))
        } else {
            value
        }
    }

    pub(crate) fn adapt_dispatch_receiver(&self, receiver: &Type, call: &mut Expr) {
        let ExprKind::Call(c) = &mut call.kind else {
            unreachable!()
        };
        let mut temps = super::build::Temporaries::default();
        let arg = &mut c.args[0].expr;
        *arg = self.receiver_argument(receiver, take(arg), &mut temps);
        *call = temps.finish(take(call));
    }

    pub(crate) fn finish(&mut self, reg: &Registry) -> Result<Vec<Item>, Diagnostic> {
        let mut items = Vec::new();
        // A concrete receiver can reach a narrower view through a chain of
        // conversions. Keep tag ordinals stable as new members are discovered.
        loop {
            let mut changed = false;
            for &(src, dst, _) in &self.conversions {
                let source = &self.views[src];
                let receivers: Vec<_> = source
                    .members
                    .iter()
                    .map(|&id| self.layouts[&source.name].receivers[id].clone())
                    .collect();
                let target = &mut self.views[dst];
                let layout = self.layouts.get_mut(&target.name).unwrap();
                for ty in &receivers {
                    changed |= target.members.insert(layout.member(ty));
                }
            }
            if !changed {
                break;
            }
        }
        for &(src, dst, conversion) in &self.conversions {
            let (from, to) = (&self.views[src], &self.views[dst]);
            let span = to.syntax.span;
            let layout = &self.layouts[&from.name];
            let target = &self.layouts[&to.name];
            let arms = from
                .members
                .iter()
                .map(|&id| {
                    let ty = &layout.receivers[id];
                    let target_id = target
                        .receivers
                        .iter()
                        .position(|r| same_type(r, ty))
                        .unwrap();
                    let v = var("<receiver>", span);
                    let v = match (conversion, from.storage, to.storage) {
                        (Conversion::Borrow, src, dst) => {
                            src.borrowed_receiver(v, dst == Storage::Exclusive)
                        }
                        (_, Storage::Shared, _) => v,
                        (_, Storage::Exclusive, Storage::Shared) => {
                            unary(UnaryOp::Ref, unary(UnaryOp::Deref, v))
                        }
                        _ => unary(UnaryOp::Move, v),
                    };
                    from.arm(id, to.construct(target_id, v))
                })
                .collect();
            let name = "<source>";
            let f = FnDef {
                name: conversion.name(src, dst),
                selector: None,
                foreign: None,
                name_span: span,
                generics: conversion_parameters(from, to),
                params: vec![Parameter {
                    name: name.into(),
                    name_span: span,
                    mutable: false,
                    vacant: false,
                    ty: if conversion == Conversion::Borrow {
                        to.storage.wrap(from.erased.clone(), span)
                    } else {
                        from.erased.clone()
                    },
                    span,
                }],
                result: to.erased.clone(),
                body: from.match_members(unary(UnaryOp::Move, var(name, span)), arms, layout),
                span,
            };
            items.push(Item {
                kind: ItemKind::Fn(f),
                span,
                exported: false,
            });
        }
        for (name, layout) in &self.layouts {
            let span = layout.span;
            let variants = layout
                .receivers
                .iter()
                .enumerate()
                .map(|(id, ty)| EnumVariant {
                    name: format!("R{id}"),
                    name_span: span,
                    span,
                    payload: VariantPayload::Tuple(vec![layout.storage.wrap(ty.clone(), span)]),
                })
                .collect();
            items.push(Item {
                kind: ItemKind::Enum(EnumDef {
                    name: name.clone(),
                    name_span: span,
                    generics: layout.parameters.clone(),
                    variants,
                    span,
                }),
                exported: false,
                span,
            });
            for &marker in &layout.excluded_markers {
                let args = layout
                    .parameters
                    .iter()
                    .map(|p| ident_type(&p.name, span))
                    .collect();
                items.push(super::build::marker_impl(
                    marker,
                    super::named(name, args, span),
                    layout.parameters.clone(),
                    false,
                    true,
                ));
            }
        }
        for (index, view) in self.views.iter().enumerate() {
            let span = view.syntax.span;
            let layout = &self.layouts[&view.name];
            for projection in view.projections.values() {
                items.push(super::fn_item(projection.definition(view, layout)));
            }
            if view.abstract_erasure {
                // The generic checker needs only the signature. Reachable
                // instantiations construct concrete tagged values instead.
                let ty_name = "<input>";
                let mut parameters = view.parameters.clone();
                parameters.push(GenericParam {
                    name: ty_name.into(),
                    bounds: vec![],
                    span,
                });
                items.push(super::fn_item(FnDef {
                    name: format!("<dyn:{index}:erase>"),
                    name_span: span,
                    span,
                    selector: None,
                    foreign: None,
                    generics: parameters,
                    params: vec![Parameter {
                        name: "<source>".into(),
                        name_span: span,
                        mutable: false,
                        vacant: false,
                        ty: ident_type(ty_name, span),
                        span,
                    }],
                    result: view.erased.clone(),
                    body: match_body(var("<source>", span), vec![]),
                }));
            }
            for (&slot, signature) in &view.methods {
                let mut f = signature.clone();
                let (operation, args) = &view.operations[slot];
                let mut arms = Vec::new();
                for &id in &view.members {
                    let ty = &layout.receivers[id];
                    let arguments = std::iter::once(ty)
                        .chain(args)
                        .cloned()
                        .map(Some)
                        .collect::<Vec<_>>();
                    let selected = reg.select(operation, &arguments, span)?;
                    let mut callee = var(&selected.function, span);
                    if !selected.generics.is_empty() {
                        callee = Expr {
                            kind: ExprKind::Generic(GenericExpr {
                                base: Box::new(callee),
                                args: selected.generics,
                                args_span: span,
                                span,
                            }),
                            span,
                        };
                    }
                    let mut recv = var("<receiver>", span);
                    if view.storage == Storage::Exclusive {
                        let exclusive = matches!(
                            reg.operation(operation).unwrap().params[0].ty.kind,
                            TypeKind::Reference { mutable: true, .. }
                        );
                        recv = unary(
                            if exclusive {
                                UnaryOp::RefMut
                            } else {
                                UnaryOp::Ref
                            },
                            unary(UnaryOp::Deref, recv),
                        );
                    }
                    let mut actuals = vec![argument(recv, f.params[0].vacant)];
                    for p in f.params.iter().skip(1) {
                        let val = var(&p.name, span);
                        actuals.push(argument(unary(UnaryOp::Move, val), p.vacant));
                    }
                    let invoke = call(callee, actuals, span);
                    let body = if view.storage == Storage::Exclusive {
                        view.restore_after_dispatch(id, &f, invoke)
                    } else {
                        invoke
                    };
                    arms.push(view.arm(id, body));
                }
                let mut operand = var(&f.params[0].name, span);
                if view.storage == Storage::Exclusive {
                    operand = unary(UnaryOp::Move, unary(UnaryOp::Deref, operand));
                }
                f.body = view.match_members(operand, arms, layout);
                items.push(Item {
                    kind: ItemKind::Fn(f),
                    exported: false,
                    span,
                });
            }
        }
        Ok(items)
    }
}
