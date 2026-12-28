//! Resolve interface operations before ordinary type and resource checking.
//! Concrete calls use the same function bodies in every backend. The generic
//! definition is also checked with opaque operation signatures.
mod annotations;
mod callable_values;
mod calls;
mod constructors;
mod dynamic;
mod expressions;
pub(crate) mod frames;
mod iteration;
mod layouts;
mod literals;
mod navigation;
mod operators;
pub(crate) mod proofs;
mod receivers;
pub(crate) mod registry;
mod selectors;
mod specializations;

use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::*;
use crate::frontend::build::{self, expr_path};
use crate::frontend::token::PrimitiveType;
use crate::ids::Span;
pub use navigation::Navigation;
use registry::{substitute, type_key, Bindings, Registry};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Outcome<T> = Result<T, Diagnostic>;
pub(crate) const INSTANCE_LIMIT: usize = 1024;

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

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
}
fn ty(kind: TypeKind, span: Span) -> Type {
    Type {
        kind,
        span,
        vacant: false,
    }
}
fn primitive(p: PrimitiveType, span: Span) -> Type {
    ty(TypeKind::Primitive(p), span)
}
fn named(name: &str, args: Vec<Type>, span: Span) -> Type {
    ty(
        TypeKind::Path(PathType {
            segments: vec![TypePathSegment {
                name: name.into(),
                name_span: span,
                args_span: (!args.is_empty()).then_some(span),
                args,
            }],
            span,
        }),
        span,
    )
}
fn reference(mutable: bool, inner: Type) -> Type {
    let span = inner.span;
    ty(
        TypeKind::Reference {
            mutable,
            target: Box::new(inner),
        },
        span,
    )
}
fn set_callee(name: &str, args: Vec<Type>, span: Span) -> Expr {
    apply_type_arguments(expr_path(name, span), args, span)
}
fn apply_type_arguments(base: Expr, args: Vec<Type>, span: Span) -> Expr {
    if args.is_empty() {
        return base;
    }
    Expr {
        kind: ExprKind::Generic(GenericExpr {
            base: Box::new(base),
            args,
            args_span: span,
            span,
        }),
        span,
    }
}
fn expr_name(expr: &Expr) -> Option<&PathExpr> {
    match &expr.kind {
        ExprKind::Path(path) => Some(path),
        ExprKind::Generic(g) => expr_name(&g.base),
        ExprKind::Paren(e) => expr_name(e),
        _ => None,
    }
}
fn generics_with_hidden(params: &[GenericParam]) -> Vec<GenericParam> {
    GenericParam::with_hidden(params)
        .map(|p| GenericParam {
            name: p.name.clone(),
            span: p.span,
            bounds: Vec::new(),
        })
        .collect()
}
fn param_names(f: &FnDef) -> BTreeSet<String> {
    GenericParam::with_hidden(&f.generics)
        .map(|p| p.name.clone())
        .collect()
}
#[derive(Clone)]
struct Local {
    ty: Option<Type>,
    literal: Option<literals::Literal>,
    parameter: bool,
}

impl Local {
    fn new(ty: Option<Type>) -> Self {
        Self {
            ty,
            literal: None,
            parameter: false,
        }
    }

    fn parameter(ty: Option<Type>) -> Self {
        Self {
            parameter: true,
            ..Self::new(ty)
        }
    }
}

#[derive(Default, Clone)]
struct Scope {
    // A binding shadows globals even before its type is inferred.
    locals: BTreeMap<String, Local>,
    substitutions: Bindings,
    assumptions: Vec<GenericParam>,
    result: Option<Type>,
    yielded: Option<Type>,
}

struct Elaborator {
    registry: Registry,
    operators: operators::Operators,
    selections: Option<navigation::Selections>,
    annotations: annotations::Annotations,
    layouts: layouts::Layouts,
    specializations: specializations::Specializations,
    functions: BTreeMap<String, FnDef>,
    generators: BTreeSet<String>,
    records: BTreeMap<String, StructDef>,
    enums: BTreeMap<String, EnumDef>,
    instances: BTreeMap<(String, Vec<String>), String>,
    pending: VecDeque<(String, FnDef, Bindings)>,
    closure_returns: constructors::ClosureReturns,
    views: dynamic::DynamicViews,
    witnesses: BTreeSet<String>,
    /// Free type parameters of an isolated proof instantiation.
    proof_parameters: Vec<GenericParam>,
    split: Option<(String, String)>,
}

pub(crate) fn elaborate(
    mut file: File,
    owners: crate::package::ModuleOwners,
    mut navigation: Option<&mut Navigation>,
    mut proof: Option<&mut proofs::ProofPlan>,
) -> Result<(File, annotations::Annotations), Vec<Diagnostic>> {
    let source_items = file.items.len();
    let prelude = crate::types::prelude::source_declarations();
    file.items.extend(
        prelude
            .items
            .iter()
            .filter(|i| match &i.kind {
                // The compiler projects a receiver by matching its tag.
                // A program cannot supply implementations for these operations.
                ItemKind::Interface(op) => dynamic::projection_mode(&op.function.name).is_none(),
                ItemKind::InterfaceAlias(_) | ItemKind::Marker(_) => true,
                _ => false,
            })
            .cloned(),
    );
    let operators = operators::Operators::collect(&mut file)?;
    let mut members = registry::AliasMembers::new();
    let registry =
        Registry::collect_in(&file, owners, navigation.is_some().then_some(&mut members));
    let selections = navigation
        .as_deref_mut()
        .map(|links| links.collect(&file.items[..source_items], members));
    let registry = registry?;
    let mut this = Elaborator {
        operators,
        selections,
        functions: BTreeMap::new(),
        generators: BTreeSet::new(),
        records: BTreeMap::new(),
        enums: BTreeMap::new(),
        instances: BTreeMap::new(),
        pending: VecDeque::new(),
        closure_returns: Default::default(),
        views: Default::default(),
        witnesses: Default::default(),
        proof_parameters: vec![],
        split: None,
        specializations: Default::default(),
        annotations: Default::default(),
        layouts: Default::default(),
        registry,
    };
    let mut out = Vec::new();
    for item in prelude
        .items
        .iter()
        .filter(|i| !matches!(i.kind, ItemKind::Interface(_)))
        .chain(&file.items)
    {
        match &item.kind {
            ItemKind::Fn(f) => {
                this.functions.insert(f.name.clone(), f.clone());
            }
            ItemKind::Destructor(f) => this.register_layout_hook(f),
            ItemKind::Interface(i) => {
                this.functions
                    .insert(i.function.name.clone(), i.function.clone());
            }
            ItemKind::Struct(s) => {
                this.records.insert(s.name.clone(), s.clone());
            }
            ItemKind::Enum(e) => {
                this.enums.insert(e.name.clone(), e.clone());
            }
            ItemKind::Gen(g) => {
                this.generators.insert(g.name.clone());
                this.functions.insert(g.name.clone(), gen_function(g));
            }
            _ => {}
        }
    }
    for f in this.registry.functions() {
        this.functions.insert(f.name.clone(), f.clone());
    }
    selectors::validate(this.functions.values())?;
    let mut errors = Vec::new();
    for item in &file.items {
        if let Err(e) = annotations::Annotations::collect(item, &mut this) {
            errors.push(e);
        }
    }
    let mut declarations = std::mem::take(&mut file.items);
    declarations.extend(
        this.registry
            .functions()
            .filter(|f| !operators::builtin(&f.name))
            .cloned()
            .map(fn_item),
    );
    let (templates, roots): (Vec<_>, Vec<_>) = declarations
        .into_iter()
        .partition(|item| specializations::generic_body(item).is_some());
    // Generic bodies can contain closed uses, such as Guard<i64> inside
    // use<T>. Discover the implicit cleanup dependencies before rewriting
    // those uses, even when the destructor is declared after the caller.
    if !this.layouts.hooks.is_empty() {
        for mut item in templates.iter().cloned() {
            this.specializations.current = specializations::generic_body(&item);
            if let Err(e) = this.declaration(&mut item) {
                errors.push(e);
            }
        }
        this.specializations.close();
        if !errors.is_empty() {
            return Err(errors);
        }
    }
    for items in [templates, roots] {
        for mut item in items {
            this.specializations.current = specializations::generic_body(&item);
            match this.declaration(&mut item) {
                Ok(true) => out.push(item),
                Ok(false) => {}
                Err(e) => errors.push(e),
            }
        }
        this.specializations.close();
    }
    // The remaining passes specialize templates. Their choices depend on the
    // caller and must not narrow queries inside the original generic body.
    if let (Some(links), Some(selections)) = (navigation, this.selections.take()) {
        links.selected = selections.targets;
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut resolving_proof = false;
    // Dispatch bodies can introduce another concrete generic implementation.
    // Rebuild the generated view declarations after draining that work.
    loop {
        while let Some(layout) = this.layouts.pending.pop_front() {
            this.emit_layout(layout, &mut out).map_err(|e| vec![e])?;
        }
        while let Some((name, mut f, env)) = this.pending.pop_front() {
            let generator = this.generators.contains(&f.name);
            f.name = name;
            this.function(&mut f, env, generator).map_err(|e| vec![e])?;
            let mut item = fn_item(f);
            if generator {
                if let ItemKind::Fn(f) = item.kind {
                    item.kind = ItemKind::Gen(into_gen(f));
                }
            }
            out.push(item);
        }
        let mut views = this.views.finish(&this.registry).map_err(|e| vec![e])?;
        for item in &views {
            if let ItemKind::Enum(e) = &item.kind {
                this.enums.insert(e.name.clone(), e.clone());
            }
        }
        for item in &mut views {
            // Pattern inference uses the source receiver types above. Lower
            // the emitted payloads like ordinary fields, including hidden
            // arguments and layouts that own a specialized destructor.
            match &mut item.kind {
                ItemKind::Fn(f) => this.function(f, Bindings::new(), false),
                ItemKind::Enum(_) => this.aggregate(item, None),
                _ => Ok(()),
            }
            .map_err(|e| vec![e])?;
        }
        if this.pending.is_empty() && this.layouts.pending.is_empty() {
            if let Some(plan) = proof.as_deref_mut().filter(|_| !resolving_proof) {
                resolving_proof = true;
                this.resolve_proof(plan, &mut out).map_err(|e| vec![e])?;
                if !this.pending.is_empty() || !this.layouts.pending.is_empty() {
                    continue;
                }
            }
            out.extend(views);
            break;
        }
    }
    if let Some(plan) = proof {
        plan.split = this.split;
    }
    out.retain(|item| !matches!(&item.kind, ItemKind::Fn(f) if f.name.starts_with("<interface:") && !this.witnesses.contains(&f.name)));
    // Only function values and non-inlined calls need callable bodies.
    for name in this.witnesses.iter().filter(|n| operators::builtin(n)) {
        out.push(fn_item(operators::wrapper(this.functions[name].clone())));
    }
    file.items = out;
    Ok((file, this.annotations))
}

fn witness(name: &str) -> String {
    format!("<interface:{name}>")
}
fn fn_item(f: FnDef) -> Item {
    Item {
        span: f.span,
        exported: false,
        kind: ItemKind::Fn(f),
    }
}
fn gen_function(g: &GenDef) -> FnDef {
    FnDef {
        name: g.name.clone(),
        name_span: g.name_span,
        foreign: None,
        selector: g.selector.clone(),
        generics: g.generics.clone(),
        params: g.params.clone(),
        result: g.yielded.clone(),
        body: g.body.clone(),
        span: g.span,
    }
}
fn into_gen(f: FnDef) -> GenDef {
    GenDef {
        name: f.name,
        selector: f.selector,
        name_span: f.name_span,
        generics: f.generics,
        params: f.params,
        yielded: f.result,
        body: f.body,
        span: f.span,
    }
}
impl Elaborator {
    fn declaration(&mut self, item: &mut Item) -> Outcome<bool> {
        match &mut item.kind {
            ItemKind::Interface(i) => {
                let mut f = i.function.clone();
                f.name = witness(&f.name);
                let span = f.span;
                f.body = Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Expr {
                            expr: build::call(expr_path("abort", span), vec![], span),
                            semicolon: false,
                        },
                        span,
                    }],
                    span,
                    invalid: false,
                };
                self.function(&mut f, Bindings::new(), false)?;
                *item = fn_item(f);
            }
            ItemKind::Impl(_) | ItemKind::InterfaceAlias(_) => return Ok(false),
            ItemKind::Marker(_) | ItemKind::MarkerImpl(_) => {}
            ItemKind::Fn(f) | ItemKind::Destructor(f) => {
                self.function(f, Bindings::new(), false)?
            }
            ItemKind::Gen(g) => {
                let mut f = gen_function(g);
                self.function(&mut f, Bindings::new(), true)?;
                *g = into_gen(f);
            }
            ItemKind::Struct(_) | ItemKind::Enum(_) => self.aggregate(item, None)?,
            ItemKind::Invalid => {}
        }
        Ok(true)
    }

    fn lower_ty(&mut self, input: &Type, scope: &Scope) -> Outcome<Type> {
        self.lower_type_for(input, scope, true)
    }

    // Source annotations keep their nominal arguments for the type resolver.
    // Executable code uses the concrete layout selected for implicit cleanup.
    fn lower_type_for(&mut self, input: &Type, scope: &Scope, executable: bool) -> Outcome<Type> {
        let mut t = substitute(input, &scope.substitutions);
        self.resolve_frames(&mut t, scope)?;
        self.expand_at(&mut t, &scope.assumptions, 0, executable)?;
        let mut specializes = false;
        let t = self
            .views
            .lower_type(&t, &scope.assumptions, &self.registry, &mut specializes)?;
        if executable
            && specializes
            && !self
                .specializations
                .current
                .as_deref()
                .is_some_and(layouts::is_layout)
        {
            self.specializations.require_current();
        }
        Ok(t)
    }
    fn expand_at(
        &mut self,
        t: &mut Type,
        assumptions: &[GenericParam],
        depth: usize,
        specialize: bool,
    ) -> Outcome<()> {
        if depth >= 128 {
            return Err(error(
                t.span,
                "recursive or excessively nested type in an interface bound",
            ));
        }
        match &mut t.kind {
            TypeKind::Path(p) => {
                for s in &mut p.segments {
                    if specialize && self.specialize_layout(s, assumptions)? {
                        continue;
                    }
                    let params = self
                        .records
                        .get(&s.name)
                        .map(|r| &r.generics)
                        .or_else(|| self.enums.get(&s.name).map(|e| &e.generics));
                    if let Some(params) =
                        params.filter(|ps| ps.iter().any(|p| !p.bounds.is_empty()))
                    {
                        if s.args.len() != params.len() {
                            return Err(error(
                                s.name_span,
                                format!(
                                    "`{}` expects {} explicit type arguments",
                                    s.name,
                                    params.len()
                                ),
                            ));
                        }
                        // Match source-level types before adding any hidden layout arguments.
                        let mut env = params
                            .iter()
                            .zip(&s.args)
                            .map(|(p, t)| (p.name.clone(), t.clone()))
                            .collect();
                        self.registry.check_bounds_in(
                            params,
                            &mut env,
                            assumptions,
                            s.name_span,
                        )?;
                        s.args = generics_with_hidden(params)
                            .iter()
                            .map(|p| {
                                env.get(&p.name)
                                    .cloned()
                                    .ok_or_else(|| error(p.span, "cannot infer hidden type"))
                            })
                            .collect::<Outcome<_>>()?;
                    }
                    for arg in &mut s.args {
                        self.expand_at(arg, assumptions, depth + 1, specialize)?;
                    }
                }
            }
            TypeKind::Reference { target, .. }
            | TypeKind::InlineArray {
                element: target, ..
            }
            | TypeKind::Slice(target) => {
                self.expand_at(target, assumptions, depth + 1, specialize)?
            }
            TypeKind::Tuple(ts) => {
                for t in ts {
                    self.expand_at(t, assumptions, depth + 1, specialize)?;
                }
            }
            TypeKind::Function { params, result } => {
                for t in params {
                    self.expand_at(t, assumptions, depth + 1, specialize)?;
                }
                self.expand_at(result, assumptions, depth + 1, specialize)?;
            }
            TypeKind::GeneratorFrame {
                arguments, yielded, ..
            } => {
                for arg in arguments {
                    self.expand_at(arg, assumptions, depth + 1, specialize)?;
                }
                self.expand_at(yielded, assumptions, depth + 1, specialize)?;
            }
            _ => {}
        }
        Ok(())
    }
    fn function(&mut self, f: &mut FnDef, bindings: Bindings, generator: bool) -> Outcome<()> {
        let generic = bindings.is_empty();
        let output = substitute(&f.result, &bindings);
        let mut scope = Scope {
            result: (!generator).then(|| output.clone()),
            yielded: generator.then_some(output),
            assumptions: if generic {
                f.generics.clone()
            } else {
                self.proof_parameters.clone()
            },
            substitutions: bindings,
            ..Default::default()
        };
        for p in &mut f.params {
            scope.locals.insert(
                p.name.clone(),
                Local::parameter(Some(substitute(&p.ty, &scope.substitutions))),
            );
            p.ty = self.lower_ty(&p.ty, &scope)?;
        }
        f.result = self.lower_ty(&f.result, &scope)?;
        let expected = scope.result.clone();
        self.block(&mut f.body, &mut scope, expected.as_ref())?;
        f.generics = self.registry.lowered_parameters(&scope.assumptions)?;
        f.selector = None;
        Ok(())
    }
    fn instance(&mut self, f: &FnDef, env: Bindings, span: Span) -> Outcome<String> {
        let types = f
            .generics
            .iter()
            .map(|p| {
                env.get(&p.name)
                    .map(type_key)
                    .ok_or_else(|| error(span, format!("cannot infer type argument `{}`", p.name)))
            })
            .collect::<Outcome<Vec<_>>>()?;
        let key = if self.proof_parameters.is_empty() {
            (f.name.clone(), types)
        } else {
            (format!("<proof:{}>", f.name), types)
        };
        if let Some(s) = self.instances.get(&key) {
            return Ok(s.clone());
        }
        if self.instances.len() >= INSTANCE_LIMIT || key.1.iter().any(|s| s.len() > 4096) {
            return Err(error(span, "interface specialization limit exceeded"));
        }
        let name = format!("<instance:{}:{}>", f.name, self.instances.len());
        self.instances.insert(key, name.clone());
        self.pending.push_back((name.clone(), f.clone(), env));
        Ok(name)
    }
}
