//! Nominal ownership and method-free interface declarations.
use super::*;
use crate::ids::FileId;
use crate::package::ModuleOwners;
use crate::types::markers::{Marker, SourceMarkers};

struct Declaration {
    span: Span,
    positive: bool,
    receiver: Type,
    vars: BTreeSet<String>,
}

pub(super) struct Markers {
    names: BTreeMap<String, bool>,
    nominal: BTreeMap<String, (FileId, usize)>,
    pub(super) projections: BTreeMap<String, Vec<GenericParam>>,
    // Index declarations by marker, then by receiver.
    implementations: BTreeMap<String, BTreeMap<String, Declaration>>,
    owners: ModuleOwners,
    structural: Option<SourceMarkers>,
}

impl Markers {
    pub(super) fn collect(file: &File, owners: ModuleOwners) -> Result<Self, Vec<Diagnostic>> {
        let mut names = BTreeMap::new();
        let mut nominal = BTreeMap::new();
        let mut projections = BTreeMap::new();
        for item in &file.items {
            let (name, site, params) = match &item.kind {
                ItemKind::Marker(m) => {
                    names.insert(m.name.clone(), m.unsafe_);
                    continue;
                }
                ItemKind::Struct(s) => (&s.name, s.name_span, &s.generics),
                ItemKind::Enum(e) => (&e.name, e.name_span, &e.generics),
                _ => continue,
            };
            nominal.insert(name.clone(), (site.file, params.len()));
            if all_params(params).len() > params.len() {
                projections.insert(name.clone(), params.clone());
            }
        }
        let mut result = Self {
            names,
            nominal,
            projections,
            implementations: BTreeMap::new(),
            owners,
            structural: Default::default(),
        };
        let mut errors = Vec::new();
        for item in &file.items {
            if let ItemKind::MarkerImpl(i) = &item.kind {
                if let Err(e) = result.add(i) {
                    errors.push(e);
                }
            }
        }
        if errors.is_empty() {
            Ok(result)
        } else {
            Err(errors)
        }
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    pub(super) fn owns_operation_or_receiver(
        &self,
        implementation: FileId,
        operation: FileId,
        receiver: &Type,
        parameters: &BTreeSet<String>,
    ) -> bool {
        self.owners.same_package(implementation, operation)
            || nominal_head(receiver)
                .filter(|head| !parameters.contains(&head.name))
                .and_then(|s| self.nominal.get(&s.name))
                .is_some_and(|(owner, _)| self.owners.same_package(implementation, *owner))
    }

    fn add(&mut self, i: &MarkerImpl) -> Result<(), Diagnostic> {
        let marker = implementation_target(&i.interface)?;
        let span = i.interface.span;
        let Some(&unsafe_marker) = self.names.get(&marker) else {
            return Err(error(
                span,
                format!("expected a marker interface, found `{marker}`"),
            ));
        };
        if i.unsafe_ != (unsafe_marker && !i.negative) {
            let message = if i.unsafe_ {
                "only a positive implementation of an unsafe marker can be unsafe"
            } else {
                "an unsafe marker requires an unsafe impl"
            };
            return Err(error(span, message));
        }
        let head = nominal_head(&i.receiver).ok_or_else(|| {
            error(
                i.receiver.span,
                "a marker implementation needs a nominal receiver",
            )
        })?;
        let Some(&(owner, arity)) = self.nominal.get(&head.name) else {
            return Err(error(
                i.receiver.span,
                "a marker implementation needs a type defined in its package",
            ));
        };
        if !self.owners.same_package(span.file, owner) {
            return Err(error(
                span,
                "a marker implementation must belong to its receiver's package",
            ));
        }
        let params: BTreeSet<_> = i.generics.iter().map(|p| p.name.as_str()).collect();
        if params.contains(head.name.as_str()) {
            return Err(error(
                i.receiver.span,
                "a marker implementation needs a nominal receiver, found a type parameter",
            ));
        }
        let args: BTreeSet<_> = head.args.iter().filter_map(types::bare_name).collect();
        if arity != head.args.len()
            || arity != i.generics.len()
            || args.len() != arity
            || args != params
            || i.generics.iter().any(|p| !p.bounds.is_empty())
        {
            return Err(error(
                i.receiver.span,
                "a marker implementation must cover every instantiation of its nominal type",
            ));
        }
        let decl = Declaration {
            span,
            positive: !i.negative,
            receiver: i.receiver.clone(),
            vars: params.into_iter().map(str::to_owned).collect(),
        };
        if let Some(previous) = self
            .implementations
            .entry(marker)
            .or_default()
            .insert(head.name.clone(), decl)
        {
            let issue = if previous.positive != i.negative {
                "duplicate"
            } else {
                "conflicting"
            };
            return Err(error(span, format!("{issue} marker implementation"))
                .with_related(previous.span, "previous marker implementation"));
        }
        Ok(())
    }

    pub(super) fn query(
        &self,
        name: &str,
        receiver: &Type,
        rigid: &BTreeSet<String>,
        mut assumption: impl FnMut(&str, &str) -> Option<bool>,
    ) -> Result<Option<bool>, Vec<Diagnostic>> {
        if let Some(param) = types::bare_name(receiver).filter(|p| rigid.contains(*p)) {
            return Ok(assumption(param, name));
        }
        if let Some(marker) = Marker::from_name(name) {
            return self
                .structural
                .as_ref()
                .expect("collected declaration shapes")
                .query(receiver, marker, rigid, |p, m| assumption(p, m.name()));
        }
        let implemented = self
            .implementations
            .get(name)
            .and_then(|decls| decls.get(&nominal_head(receiver)?.name));
        Ok(Some(implemented.is_some_and(|d| d.positive)))
    }

    /// A positive user marker restricts a type variable to the nominal types
    /// that implement it. Each declaration covers every type argument list.
    /// Structural markers still need the ordinary layout rules.
    pub(super) fn grants(&self, name: &str) -> impl Iterator<Item = (&Type, &BTreeSet<String>)> {
        self.implementations
            .get(name)
            .into_iter()
            .flat_map(|decls| decls.values())
            .filter(|d| d.positive)
            .map(|d| (&d.receiver, &d.vars))
    }
}

pub(super) fn nominal_head(ty: &Type) -> Option<&TypePathSegment> {
    match &ty.kind {
        TypeKind::Path(p) if p.segments.len() == 1 => p.segments.first(),
        _ => None,
    }
}

impl Registry {
    /// Express frames and erased receivers in the type vocabulary of the source headers.
    pub(super) fn marker_source_type(
        &self,
        ty: &mut Type,
        record: &mut impl FnMut(String, Span, BTreeMap<String, bool>),
    ) -> Result<(), Diagnostic> {
        if let TypeKind::GeneratorFrame {
            identity,
            generator,
            arguments,
            ..
        } = &mut ty.kind
        {
            // Specialization creates body names after the registry collects declarations.
            if let Some(source) = nominal_head(identity) {
                generator.clone_from(&source.name);
                arguments.clone_from(&source.args);
            }
        }
        if let TypeKind::Dyn(path) = &ty.kind {
            let name = format!("<marker-view:{}>", type_key(ty));
            let guarantees = self.view_marker_facts(path, ty.span)?;
            record(name.clone(), ty.span, guarantees);
            *ty = named(&name, ty.span);
            return Ok(());
        }
        let mut result = Ok(());
        types::for_each_child(ty, &mut |child| {
            if result.is_ok() {
                result = self.marker_source_type(child, record);
            }
        });
        result
    }

    fn structural_shapes(&self, mut headers: File) -> Result<SourceMarkers, Diagnostic> {
        let mut erased = BTreeMap::new();
        let mut receivers = Vec::new();
        for item in &mut headers.items {
            let Some((_, _, fields)) = super::super::layouts::aggregate_parts(&mut item.kind)
            else {
                continue;
            };
            for field in fields {
                self.marker_source_type(field, &mut |name, span, facts| {
                    let evidence = [Marker::Copy, Marker::Send, Marker::Sync]
                        .map(|m| facts.get(m.name()).copied());
                    if erased.insert(name.clone(), evidence).is_none() {
                        receivers.push(Item {
                            exported: false,
                            span,
                            kind: ItemKind::Struct(StructDef {
                                name,
                                name_span: span,
                                opaque: false,
                                c_name: None,
                                generics: vec![],
                                fields: vec![],
                                span,
                            }),
                        });
                    }
                })?;
            }
        }
        headers.items.extend(receivers);
        Ok(SourceMarkers::with_views(&headers, &erased))
    }

    pub(super) fn collect_shapes(&mut self, file: &File) -> Result<(), Diagnostic> {
        let mut headers = File {
            items: vec![],
            imports: vec![],
            proofs: Default::default(),
            span: file.span,
        };
        let mut scopes = BTreeMap::new();
        for item in &file.items {
            if !matches!(
                item.kind,
                ItemKind::Struct(_)
                    | ItemKind::Enum(_)
                    | ItemKind::Gen(_)
                    | ItemKind::Destructor(_)
                    | ItemKind::MarkerImpl(_)
            ) {
                continue;
            }
            let mut header = item.clone();
            if let Some((name, params, _)) =
                super::super::layouts::aggregate_parts(&mut header.kind)
            {
                if !self.markers.projections.is_empty() {
                    scopes.insert(name.clone(), params.clone());
                }
                *params = self.lowered_parameters(params)?;
            }
            headers.items.push(header);
        }
        if self.markers.projections.is_empty() {
            self.markers.structural = Some(self.structural_shapes(headers)?);
            return Ok(());
        }
        // A projection in a field can depend on marker evidence from another
        // field. Each pass fills unresolved arguments. No resolved argument changes.
        for _ in 0..128 {
            self.markers.structural = Some(self.structural_shapes(headers.clone())?);
            let mut changed = false;
            for item in &mut headers.items {
                if let Some((name, _, fields)) =
                    super::super::layouts::aggregate_parts(&mut item.kind)
                {
                    if let Some(params) = scopes.get(name) {
                        let mut context = self.context(params)?;
                        for field in fields {
                            changed |= self.expand_marker_arguments(field, &mut context, 0);
                            if context.exhausted() {
                                return Err(error(
                                    field.span,
                                    "excessively complex associated type in a marker layout",
                                ));
                            }
                        }
                    }
                }
            }
            if !changed {
                return Ok(());
            }
        }
        Err(error(
            file.span,
            "excessively nested associated types in marker layouts",
        ))
    }

    /// A specialized layout remains an instance of its source nominal type.
    pub(in crate::frontend::interfaces) fn specialized_markers(
        &self,
        original: &str,
        receiver: &Type,
    ) -> Vec<Item> {
        self.markers
            .implementations
            .iter()
            .filter_map(|(marker, decls)| {
                let decl = decls.get(original)?;
                Some(super::super::build::marker_impl(
                    marker,
                    receiver.clone(),
                    vec![],
                    decl.positive && self.markers.names[marker],
                    !decl.positive,
                ))
            })
            .collect()
    }
}
