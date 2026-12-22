//! Select the actual program for each proof. A local site always starts
//! at its own function, including when the executable also calls it.

use super::{abi, capture, failure, list, modules, nat, prepare_entry, source_of, string, Owned};
use crate::diagnostic::{Diagnostic, ProofCode};
use crate::driver::{build_runtime_program, CompiledProgram};
use crate::ids::{BodyId, FileId, Span};
use crate::mir::{OperationKind, ProofKind, TypedBody};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Marker {
    pub span: Span,
    kind: ProofKind,
}

impl Marker {
    fn local(self) -> bool {
        matches!(self.kind, ProofKind::LocalAssert | ProofKind::LocalReach)
    }

    fn bind(self, target: usize, site: usize) -> Owned<abi::Marker> {
        let constructor = match self.kind {
            ProofKind::Requires => abi::require_site,
            ProofKind::Reach | ProofKind::LocalReach => abi::reach_site,
            ProofKind::Assert | ProofKind::LocalAssert => abi::assertion_site,
        };
        constructor(nat(target), nat(site))
    }
}

type Markers = BTreeMap<usize, Marker>;
pub(super) type Sites = BTreeMap<BodyId, Markers>;

fn markers(body: &TypedBody) -> impl Iterator<Item = (usize, Marker)> + '_ {
    body.iter_blocks().flat_map(|(_, block)| {
        block.operations.iter().filter_map(|op| match op.kind {
            OperationKind::ProofStart { site, kind } => Some((
                site.index(),
                Marker {
                    span: op.source.primary,
                    kind,
                },
            )),
            _ => None,
        })
    })
}

pub(super) fn assertion_files(
    program: &CompiledProgram,
    entry: Option<BodyId>,
    include: impl Fn(FileId) -> bool,
) -> Result<BTreeMap<PathBuf, Sites>, Vec<Diagnostic>> {
    let mut files = BTreeMap::<PathBuf, Sites>::new();
    for body in &program.bodies {
        for (site, marker) in markers(body) {
            let span = marker.span;
            if !include(span.file) {
                continue;
            }
            if entry.is_none() && matches!(marker.kind, ProofKind::Assert | ProofKind::Reach) {
                return Err(failure(
                    ProofCode::Invalid,
                    "proof assertion needs a calling program. Select an executable entry that imports this module",
                    span,
                ));
            }
            files
                .entry(source_of(program, span).with_extension("lean"))
                .or_default()
                .entry(body.id)
                .or_default()
                .insert(site, marker);
        }
    }
    Ok(files)
}

#[derive(Default)]
pub(super) struct Bindings {
    pub values: Vec<Owned<abi::Binding>>,
    // In the same order as the goals emitted by the Lean frontend.
    pub locations: Vec<Span>,
    bodies: BTreeSet<BodyId>,
}

impl Bindings {
    pub fn imports<'a>(
        &self,
        program: &'a CompiledProgram,
        source: &str,
    ) -> Result<modules::Imports<'a>, String> {
        if self.values.is_empty() {
            modules::require_imports(program, source)
        } else {
            modules::assertion_imports(program, &self.bodies, source)
        }
    }

    fn bind(
        &mut self,
        name: &str,
        image: &capture::Captured,
        target: usize,
        independent: bool,
        sites: impl IntoIterator<Item = (usize, usize, Marker)>,
    ) {
        let sites: Vec<_> = sites
            .into_iter()
            .map(|(body, site, marker)| {
                self.locations.push(marker.span);
                marker.bind(body, site)
            })
            .collect();
        self.values.push(abi::runtime_binding(
            string(name),
            image.value.share(),
            list(sites.into_iter()),
            nat(target),
            independent.into(),
        ));
    }
}

pub(super) struct AssertionGraph<'a> {
    pub program: &'a CompiledProgram,
    entry: Option<BodyId>,
    image: Option<capture::Captured>,
    // A local proof covers calls in its own graph, including calls to
    // helpers whose source and companion belong to a different module.
    requires: Sites,
}

impl<'a> AssertionGraph<'a> {
    pub fn new(program: &'a CompiledProgram, entry: Option<BodyId>) -> Self {
        let mut requires = Sites::new();
        for body in &program.bodies {
            for (id, marker) in markers(body) {
                if marker.kind == ProofKind::Requires
                    && (program.entry_modules.contains(&marker.span.file)
                        || program.package_inputs.proofs.checks(marker.span.file))
                {
                    requires.entry(body.id).or_default().insert(id, marker);
                }
            }
        }
        Self {
            program,
            entry,
            image: None,
            requires,
        }
    }

    pub fn bindings(&mut self, sites: &Sites) -> Result<Bindings, String> {
        let mut out = Bindings::default();
        if let Some(entry) = self
            .entry
            .filter(|_| sites.values().flatten().any(|(_, m)| !m.local()))
        {
            let image = match &self.image {
                Some(image) => image,
                None => {
                    let mut runtime = build_runtime_program(self.program);
                    self.image.insert(capture::compile_for_proof(
                        self.program,
                        &mut runtime,
                        entry,
                    )?)
                }
            };
            bind_executable(self.program, image, sites, &mut out)?;
        }
        let mut roots = BTreeMap::<_, Vec<_>>::new();
        for (&body, markers) in sites {
            if markers.values().any(|m| m.local()) {
                let (_, name) = self.program.function_name(body)
                    .ok_or("a local proof needs a named function. Construct the closure in a wrapper function")?;
                roots.entry(name).or_default().push((body, markers));
            }
        }
        for (name, group) in roots {
            let multiple = group.len() > 1;
            for (i, (body, markers)) in group.into_iter().enumerate() {
                let symbol = symbol_name(name, i, multiple);
                self.bind_independent(body, &symbol, markers, &mut out)?;
            }
        }
        Ok(out)
    }

    fn bind_independent(
        &self,
        root: BodyId,
        name: &str,
        sites: &Markers,
        out: &mut Bindings,
    ) -> Result<(), String> {
        let program = self.program;
        let Some((&def, _)) = program.body_of.iter().find(|(_, body)| **body == root) else {
            return Err("a local proof needs an ordinary function. Use a wrapper function".into());
        };
        let (mut runtime, _) = prepare_entry(program, def)
            .map_err(|e| format!("cannot check independent entry '{name}': {e}"))?;
        let image = capture::compile_for_proof(program, &mut runtime, root)?;
        // prepare_entry accepts only a concrete, non-generic root.
        let entry = image.indices[&root][&Default::default()];
        let mut goals: Vec<_> = sites
            .iter()
            .filter(|(_, m)| m.local() || m.kind == ProofKind::Requires)
            .map(|(&site, &marker)| (entry, site, marker))
            .collect();
        for (body, instances) in &image.indices {
            let Some(required) = self.requires.get(body) else {
                continue;
            };
            for &target in instances.values() {
                // The root's requirement also checks recursive calls to it.
                if target != entry {
                    goals.extend(required.iter().map(|(&site, &m)| (target, site, m)));
                }
            }
        }
        out.bodies.extend(image.indices.keys().copied());
        out.bind(&format!("{name}.independent"), &image, entry, true, goals);
        Ok(())
    }
}

fn symbol_name(name: &str, index: usize, multiple: bool) -> String {
    if multiple {
        format!("{name}.instance{index}")
    } else {
        name.to_owned()
    }
}

fn bind_executable(
    program: &CompiledProgram,
    image: &capture::Captured,
    sites: &Sites,
    out: &mut Bindings,
) -> Result<(), String> {
    // Interface elaboration can emit several bodies with one source origin.
    let mut origins = BTreeMap::<(Markers, Option<&str>), Vec<BodyId>>::new();
    let mut reserved = BTreeSet::new();
    for (&id, markers) in sites {
        let global: Markers = markers
            .iter()
            .filter(|(_, m)| !m.local())
            .map(|(&id, &m)| (id, m))
            .collect();
        if global.is_empty() {
            continue;
        }
        let name = program.function_name(id).map(|(_, n)| n);
        reserved.extend(name);
        origins.entry((global, name)).or_default().push(id);
    }
    let mut anonymous = (0..)
        .map(|i| format!("closure{i}"))
        .filter(|name| !reserved.contains(name.as_str()));
    let mut groups = BTreeMap::<String, Vec<(&Markers, usize)>>::new();
    for ((markers, source), bodies) in &origins {
        let name = source
            .map(str::to_owned)
            .unwrap_or_else(|| anonymous.next().unwrap());
        let mut instances = bodies
            .iter()
            .filter_map(|id| image.indices.get(id))
            .flat_map(|targets| targets.values())
            .peekable();
        if instances.peek().is_none() {
            // A precondition is an obligation for callers. A function
            // used only as an independent root need not have any callers.
            if markers.values().all(|m| m.kind == ProofKind::Requires) {
                continue;
            }
            return Err(format!(
                "proof assertion in `{name}` needs a concrete call from the program entry"
            ));
        }
        groups
            .entry(name)
            .or_default()
            .extend(instances.map(|&target| (markers, target)));
    }
    if !groups.is_empty() {
        out.bodies.extend(image.indices.keys().copied());
    }
    for (name, group) in groups {
        let multiple = group.len() > 1;
        for (i, (markers, target)) in group.into_iter().enumerate() {
            let symbol = symbol_name(&name, i, multiple);
            out.bind(
                &symbol,
                image,
                target,
                false,
                markers.iter().map(|(&id, &m)| (target, id, m)),
            );
        }
    }
    Ok(())
}
