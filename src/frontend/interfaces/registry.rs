//! Whole-program interface selection over module-resolved source types.
mod bounds;
mod markers;
#[cfg(test)]
mod tests;
mod types;
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::ast::*;
use crate::ids::Span;
use std::collections::{BTreeMap, BTreeSet};
pub(super) use types::names_in;
pub(crate) use types::{match_type, same_type, substitute, type_key, Bindings};
use types::{named, Pattern};

pub(crate) struct Selection {
    pub function: String,
    pub generics: Vec<Type>,
    pub arguments: Vec<Type>,
}

pub(super) type AliasMembers = BTreeMap<String, BTreeSet<String>>;

struct Implementation {
    head: Vec<Type>,
    function: FnDef,
    vars: BTreeSet<String>,
    signature_bindings: Bindings,
}

pub(crate) struct Registry {
    frame_step: Option<(String, Span)>,
    operations: BTreeMap<String, InterfaceDef>,
    aliases: BTreeMap<String, InterfaceAlias>,
    impls: BTreeMap<String, Vec<Implementation>>,
    markers: markers::Markers,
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

fn all_params(params: &[GenericParam]) -> Vec<&GenericParam> {
    let mut out: Vec<_> = params.iter().collect();
    let mut cursor = 0;
    while cursor < out.len() {
        let param = out[cursor];
        cursor += 1;
        for term in &param.bounds {
            for arg in &term.args {
                if let ConstraintArg::Hidden(p) = arg {
                    out.push(p);
                }
            }
        }
    }
    out
}

pub(crate) fn overlapping(
    left: &Type,
    left_params: &[GenericParam],
    right: &Type,
    right_params: &[GenericParam],
) -> bool {
    let vars = |p: &[GenericParam]| all_params(p).into_iter().map(|p| p.name.clone()).collect();
    Pattern::new(left, &vars(left_params), false).unify(
        &Pattern::new(right, &vars(right_params), true),
        &mut BTreeMap::new(),
    )
}

impl Registry {
    pub(super) fn register_frame_step(&mut self, decl: &ImplDef) -> Result<(), Diagnostic> {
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
        self.frame_step = Some((op, decl.interface.span));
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
            .chain(crate::types::prelude::definitions::OUTPUT_NAMES)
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
            if let Err(e) = r.collect_shapes(file) {
                diagnostics.push(e);
            }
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
        let name = path_name(&declaration.interface);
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
        fun.name = format!("<impl:{name}@{}:{}>", imp.span.file.index(), imp.span.start);
        let implementation = Implementation {
            head,
            function: fun,
            vars,
            signature_bindings: env,
        };
        let entries = self.impls.entry(name.clone()).or_default();
        for other in entries.iter() {
            Self::compare_impls(&name, op, other, &implementation)?;
        }
        entries.push(implementation);
        Ok(())
    }

    fn compare_impls(
        name: &str,
        op: &InterfaceDef,
        left: &Implementation,
        right: &Implementation,
    ) -> Result<(), Diagnostic> {
        let a: Vec<_> = left
            .head
            .iter()
            .map(|t| Pattern::new(t, &left.vars, false))
            .collect();
        let b: Vec<_> = right
            .head
            .iter()
            .map(|t| Pattern::new(t, &right.vars, true))
            .collect();
        let mut solution = BTreeMap::new();
        let n = op.determined_from.unwrap_or(a.len());
        if !(0..n).all(|i| a[i].unify(&b[i], &mut solution)) {
            return Ok(());
        }
        let conflict = |reason: &str| {
            error(
                right.function.span,
                format!("{reason} for interface `{name}`"),
            )
            .with_related(left.function.span, "other impl")
        };
        if (n..a.len()).any(|i| a[i].resolve(&solution) != b[i].resolve(&solution)) {
            return Err(conflict(
                "overlapping impls with conflicting determined parameters",
            ));
        }
        // Concrete duplicates and alpha-equivalent unconstrained templates can never be distinguished.
        let canonical = |i: &Implementation| {
            let rename = i
                .function
                .generics
                .iter()
                .enumerate()
                .map(|(n, p)| (p.name.clone(), named(&format!("<{n}>"), p.span)))
                .collect();
            i.head
                .iter()
                .map(|t| type_key(&substitute(t, &rename)))
                .collect::<Vec<_>>()
        };
        if (left.vars.is_empty() && right.vars.is_empty())
            || (left
                .function
                .generics
                .iter()
                .chain(&right.function.generics)
                .all(|p| p.bounds.is_empty())
                && canonical(left) == canonical(right))
        {
            return Err(conflict("duplicate impl"));
        }
        Ok(())
    }
}
