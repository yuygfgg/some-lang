//! Whole-program interface selection over module-resolved source types.
mod bounds;
mod coherence;
mod markers;
#[cfg(test)]
mod tests;
mod types;
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::*;
use crate::ids::Span;
use std::collections::{BTreeMap, BTreeSet};
pub(super) use types::{bare_name, names_in};
pub(crate) use types::{match_type, same_type, substitute, type_key, Bindings};
use types::{named, Pattern};

const MAX_PROOF_DEPTH: usize = 64;
const MAX_PROOF_STEPS: usize = 16_384;
const MAX_TYPE_DEPTH: usize = 128;

pub(crate) struct Selection {
    pub function: String,
    pub generics: Vec<Type>,
    pub arguments: Vec<Type>,
}

/// A generic call can use an explicit bound or a complete set of
/// marker-dependent implementations. Proofs must distinguish these cases.
pub(super) enum Dispatch {
    Concrete(Selection),
    Assumed,
    ByMarker((String, String)),
}

/// A structural marker on an erased value can lack evidence for both
/// polarities. Other markers always have one of the two polarities.
pub(crate) fn marker_cases(marker: &str) -> impl DoubleEndedIterator<Item = Option<bool>> {
    let structural = crate::types::markers::Marker::from_name(marker).is_some();
    [Some(true), Some(false), None]
        .into_iter()
        .filter(move |case| case.is_some() || structural)
}

pub(super) type AliasMembers = BTreeMap<String, BTreeSet<String>>;

struct Implementation {
    head: Vec<Type>,
    function: FnDef,
    vars: BTreeSet<String>,
    signature_bindings: Bindings,
    requirements: Vec<Requirement>,
}

/// An alias-expanded obligation, including its receiver at index zero.
#[derive(Clone)]
pub(super) struct Requirement {
    pub(super) op: String,
    pub(super) args: Vec<Type>,
    pub(super) excluded: bool,
}

struct FrameStep {
    op: String,
    span: Span,
    head: Vec<Type>,
    vars: BTreeSet<String>,
}

pub(crate) struct Registry {
    frame_step: Option<FrameStep>,
    operations: BTreeMap<String, InterfaceDef>,
    aliases: BTreeMap<String, InterfaceAlias>,
    impls: BTreeMap<String, Vec<Implementation>>,
    markers: markers::Markers,
    /// During proof specialization an erased receiver may provide
    /// neither positive nor negative evidence for a structural marker.
    pub(super) erased_markers: BTreeSet<(String, String)>,
}

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
}

fn path_name(path: &PathExpr) -> String {
    path.segments
        .iter()
        .map(|s| s.name.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

fn implementation_target(path: &PathExpr) -> Result<String, Diagnostic> {
    let name = path_name(path);
    if super::dynamic::projection_mode(&name).is_some() {
        return Err(error(
            path.span,
            format!("the compiler supplies `{name}` and does not accept user implementations"),
        ));
    }
    Ok(name)
}

fn all_params(params: &[GenericParam]) -> Vec<&GenericParam> {
    GenericParam::with_hidden(params).collect()
}

pub(crate) fn overlapping(
    left: &Type,
    left_params: &[GenericParam],
    right: &Type,
    right_params: &[GenericParam],
) -> bool {
    let vars = |p: &[GenericParam]| all_params(p).into_iter().map(|p| p.name.clone()).collect();
    Pattern::new(left, &vars(left_params), 0).unify(
        Pattern::new(right, &vars(right_params), 1),
        &mut BTreeMap::new(),
    )
}

impl Registry {
    /// Check which result variables require an expected type. Skip the
    /// receiver only when it forwards a constructor that still needs one.
    pub(super) fn needs_result_context(&self, f: &FnDef, open_input: Option<usize>) -> bool {
        let needs_hint = |function: &FnDef| {
            if function.generics.is_empty() {
                return false;
            }
            let mut inputs = BTreeSet::new();
            for (i, param) in function.params.iter().enumerate() {
                if Some(i) != open_input {
                    names_in(&param.ty, &mut inputs);
                }
            }
            if function.generics.iter().any(|p| !p.bounds.is_empty())
                && self
                    .extend_determined(&function.generics, &mut inputs)
                    .is_err()
            {
                return false;
            }
            let mut result = BTreeSet::new();
            names_in(&function.result, &mut result);
            function
                .generics
                .iter()
                .any(|p| result.contains(&p.name) && !inputs.contains(&p.name))
        };
        // An implementation can fix a result that the operation leaves open.
        // Keep the receiver first if any implementation can supply a type.
        if self.operations.contains_key(&f.name) {
            return self.impls.get(&f.name).is_some_and(|impls| {
                !impls.is_empty() && impls.iter().all(|imp| needs_hint(&imp.function))
            });
        }
        needs_hint(f)
    }

    /// An open constructor still constrains the receiver's nominal type.
    /// Only supply a hint when all matching heads agree on a complete type.
    pub(super) fn receiver_hint(
        &self,
        op: &FnDef,
        known: &Bindings,
        producer: &FnDef,
    ) -> Option<Type> {
        let mut hint = None;
        for imp in self.impls.get(&op.name)? {
            let receiver = &imp.head[0];
            if !overlapping(
                receiver,
                &imp.function.generics,
                &producer.result,
                &producer.generics,
            ) {
                continue;
            }
            let mut env = Bindings::new();
            if !imp.head.iter().zip(&op.generics).all(|(pattern, param)| {
                known
                    .get(&param.name)
                    .is_none_or(|ty| match_type(pattern, ty, &imp.vars, &mut env))
            }) {
                continue;
            }
            if super::expressions::unbound(receiver, &imp.vars, &env) {
                return None;
            }
            let ty = substitute(receiver, &env);
            if hint.as_ref().is_some_and(|prior| !same_type(prior, &ty)) {
                return None;
            }
            hint = Some(ty);
        }
        hint
    }

    fn register_frame_step(&mut self, decl: &ImplDef) -> Result<(), Diagnostic> {
        let op = path_name(&decl.interface);
        let TypeKind::Reference { target: frame, .. } = &decl.function.params[0].ty.kind else {
            unreachable!("the embedded frame step takes a reference")
        };
        for imp in self.impls.get(&op).into_iter().flatten() {
            if overlapping(
                &imp.head[0],
                &imp.function.generics,
                frame,
                &decl.function.generics,
            ) {
                return Err(error(
                    imp.function.span,
                    format!("the prelude already implements `{op}` for this frame"),
                ));
            }
        }
        self.frame_step = Some(FrameStep {
            op,
            span: decl.interface.span,
            head: std::iter::once((**frame).clone())
                .chain(decl.arguments.iter().cloned())
                .collect(),
            vars: decl
                .function
                .generics
                .iter()
                .map(|p| p.name.clone())
                .collect(),
        });
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn collect(file: &File) -> Result<Self, Vec<Diagnostic>> {
        Self::collect_in(file, Default::default(), None)
    }

    pub(super) fn collect_in(
        file: &File,
        owners: crate::package::ModuleOwners,
        mut members: Option<&mut AliasMembers>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut r = Self {
            frame_step: None,
            operations: BTreeMap::new(),
            aliases: BTreeMap::new(),
            impls: BTreeMap::new(),
            markers: markers::Markers::collect(file, owners)?,
            erased_markers: Default::default(),
        };
        let mut diagnostics = Vec::new();
        let mut names = BTreeMap::new();
        let reserved: BTreeSet<_> = crate::types::prelude::source_declarations()
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Fn(f) => Some(f.name.as_str()),
                ItemKind::Struct(s) => Some(s.name.as_str()),
                ItemKind::Enum(e) => Some(e.name.as_str()),
                _ => None,
            })
            .collect();
        for item in &file.items {
            let (name, span, interface) = match &item.kind {
                ItemKind::Interface(op) => {
                    let f = &op.function;
                    r.operations.insert(f.name.clone(), op.clone());
                    if f.generics.is_empty() {
                        diagnostics.push(error(
                            f.span,
                            "an interface needs a receiver type parameter",
                        ));
                    }
                    (&f.name, f.name_span, true)
                }
                ItemKind::InterfaceAlias(alias) => {
                    r.aliases.insert(alias.name.clone(), alias.clone());
                    (&alias.name, alias.name_span, true)
                }
                ItemKind::Marker(marker) => (&marker.name, marker.name_span, true),
                ItemKind::Struct(v) => (&v.name, v.name_span, false),
                ItemKind::Enum(v) => (&v.name, v.name_span, false),
                ItemKind::Fn(v) => (&v.name, v.name_span, false),
                ItemKind::Gen(v) => (&v.name, v.name_span, false),
                _ => continue,
            };
            if interface && reserved.contains(name.rsplit("::").next().unwrap_or(name)) {
                diagnostics.push(error(
                    span,
                    format!("interface name `{name}` is reserved by the prelude"),
                ));
            }
            if let Some((old, was_interface)) = names.insert(name, (span, interface)) {
                if was_interface || interface {
                    diagnostics.push(
                        error(span, format!("duplicate interface or declaration `{name}`"))
                            .with_related(old, "previous declaration"),
                    );
                }
            }
        }
        for alias in r.aliases.values() {
            if let Some(param) = alias.generics.iter().find(|p| !p.bounds.is_empty()) {
                diagnostics.push(error(
                    param.span,
                    "interface alias parameters cannot have bounds",
                ));
            }
            let args = alias
                .generics
                .iter()
                .map(|p| named(&p.name, p.span))
                .collect::<Vec<_>>();
            match r.required_members(&alias.name, &args, alias.span) {
                Ok(terms) => {
                    if let Some(members) = &mut members {
                        members.insert(
                            alias.name.clone(),
                            terms.into_iter().map(|(name, _)| name).collect(),
                        );
                    }
                }
                Err(e) => diagnostics.push(e),
            }
        }
        for item in &file.items {
            let generics = match &item.kind {
                ItemKind::Fn(f) | ItemKind::Destructor(f) => &f.generics,
                ItemKind::Struct(f) => &f.generics,
                ItemKind::Enum(f) => &f.generics,
                ItemKind::Interface(f) => &f.function.generics,
                ItemKind::InterfaceAlias(f) => &f.generics,
                ItemKind::Impl(f) => &f.function.generics,
                ItemKind::MarkerImpl(i) => &i.generics,
                ItemKind::Marker(_) => continue,
                ItemKind::Gen(f) => &f.generics,
                ItemKind::Invalid => continue,
            };
            if let Err(e) = r.validate_bounds(generics) {
                diagnostics.push(e);
            }
            if let ItemKind::Impl(i) = &item.kind {
                if item.exported {
                    diagnostics.push(error(item.span, "impl declarations cannot be exported"));
                }
                if let Err(e) = r.add_impl(i) {
                    diagnostics.push(e);
                }
            }
        }
        if diagnostics.is_empty() {
            for item in &crate::types::prelude::source_declarations().items {
                if let ItemKind::Impl(decl) = &item.kind {
                    if matches!(&decl.interface.segments[..], [op] if op.name == "next")
                        && r.operations.contains_key("next")
                    {
                        if let Err(e) = r.register_frame_step(decl) {
                            diagnostics.push(e);
                        }
                    }
                }
            }
            if let Err(e) = r.collect_shapes(file) {
                diagnostics.push(e);
            }
        }
        // A later declaration can satisfy a bound on either implementation.
        if diagnostics.is_empty() {
            r.check_coherence(&mut diagnostics);
        }
        // Bounds on an operation's own parameters are part of its signature.
        // Check these after registration so a later impl can satisfy them.
        if diagnostics.is_empty() {
            let mut resolved_results = Vec::new();
            for (name, implementations) in &r.impls {
                let params = &r.operations[name].function.generics;
                if params.iter().all(|p| p.bounds.is_empty()) {
                    continue;
                }
                for (index, implementation) in implementations.iter().enumerate() {
                    let mut env = implementation.signature_bindings.clone();
                    if let Err(e) = r.check_bounds_in(
                        params,
                        &mut env,
                        &implementation.function.generics,
                        implementation.function.span,
                    ) {
                        diagnostics.push(e.with_related(
                            r.operations[name].function.name_span,
                            "interface declares this bound",
                        ));
                    } else {
                        resolved_results.push((
                            name.clone(),
                            index,
                            substitute(&r.operations[name].function.result, &env),
                        ));
                    }
                }
            }
            for (name, index, result) in resolved_results {
                r.impls.get_mut(&name).unwrap()[index].function.result = result;
            }
        }
        if diagnostics.is_empty() {
            Ok(r)
        } else {
            Err(diagnostics)
        }
    }

    pub(crate) fn operation(&self, name: &str) -> Option<&FnDef> {
        self.operations.get(name).map(|o| &o.function)
    }

    pub(crate) fn functions(&self) -> impl Iterator<Item = &FnDef> {
        self.impls.values().flatten().map(|i| &i.function)
    }

    fn add_impl(&mut self, declaration: &ImplDef) -> Result<(), Diagnostic> {
        let name = implementation_target(&declaration.interface)?;
        let imp = &declaration.function;
        let op = self.operations.get(&name).ok_or_else(|| {
            error(
                declaration.interface.span,
                format!("impl target `{name}` must name an interface operation"),
            )
        })?;
        let sig = &op.function;
        if op.unsafe_ != declaration.unsafe_ {
            return Err(error(
                imp.span,
                if op.unsafe_ {
                    "an unsafe interface requires an unsafe impl"
                } else {
                    "unsafe impl requires an unsafe interface"
                },
            ));
        }
        if sig.params.len() != imp.params.len() {
            return Err(error(
                imp.span,
                format!("impl parameter count differs from interface `{name}`"),
            ));
        }
        let variables = all_params(&sig.generics)
            .into_iter()
            .map(|p| p.name.clone())
            .collect::<BTreeSet<_>>();
        if declaration.arguments.len() > sig.generics.len().saturating_sub(1) {
            return Err(error(
                imp.span,
                "too many non-receiver interface arguments in impl",
            ));
        }
        let mut env: Bindings = sig
            .generics
            .iter()
            .skip(1)
            .zip(&declaration.arguments)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect();
        for (parameter, actual) in sig.params.iter().zip(&imp.params) {
            if parameter.vacant != actual.vacant
                || !match_type(&parameter.ty, &actual.ty, &variables, &mut env)
            {
                return Err(error(
                    actual.span,
                    format!("impl parameter type differs from interface `{name}`"),
                )
                .with_related(parameter.span, "interface parameter"));
            }
        }
        if !matches!(imp.result.kind, TypeKind::Invalid)
            && !match_type(&sig.result, &imp.result, &variables, &mut env)
        {
            return Err(error(
                imp.result.span,
                format!("impl result type differs from interface `{name}`"),
            )
            .with_related(sig.result.span, "interface result"));
        }
        let head = sig
            .generics
            .iter()
            .map(|p| {
                env.get(&p.name).cloned().ok_or_else(|| {
                    error(
                        imp.span,
                        format!("cannot infer interface parameter `{}` in impl", p.name),
                    )
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(symbol) = sig.selector.as_ref().and_then(|s| s.operator) {
            if !super::operators::builtin(&imp.name)
                && super::operators::primitive_signature(symbol, &head[..sig.params.len()])
            {
                return Err(error(
                    imp.span,
                    format!(
                        "duplicate impl for built-in operator `{}`",
                        symbol.spelling()
                    ),
                )
                .with_related(sig.name_span, "operator declared here"));
            }
        }
        let vars: BTreeSet<_> = all_params(&imp.generics)
            .into_iter()
            .map(|p| p.name.clone())
            .collect();
        if op.owned {
            let receiver = head.first().ok_or_else(|| {
                error(
                    sig.span,
                    "an owned interface needs a receiver type parameter",
                )
            })?;
            if !self.markers.owns_operation_or_receiver(
                imp.span.file,
                sig.span.file,
                receiver,
                &vars,
            ) {
                return Err(error(imp.span, "an owned interface implementation must belong to the operation's or receiver's package"));
            }
        }
        let mut known = BTreeSet::new();
        for t in head.iter().take(op.determined_from.unwrap_or(head.len())) {
            names_in(t, &mut known);
        }
        self.extend_determined(&imp.generics, &mut known)?;
        if let Some(missing) = vars.difference(&known).next() {
            return Err(error(
                imp.span,
                format!(
                    "impl type parameter `{missing}` is not fixed by its determinant parameters"
                ),
            ));
        }
        let mut fun = imp.clone();
        if matches!(fun.result.kind, TypeKind::Invalid) {
            fun.result = substitute(&sig.result, &env);
        }
        // The module and source span distinguish private impls reached through different imports.
        if !super::operators::builtin(&fun.name) {
            fun.name = format!("<impl:{name}@{}:{}>", imp.span.file.index(), imp.span.start);
        }
        let implementation = Implementation {
            head,
            function: fun,
            vars,
            signature_bindings: env,
            requirements: self.requirements(&imp.generics)?,
        };
        self.impls.entry(name).or_default().push(implementation);
        Ok(())
    }
}
