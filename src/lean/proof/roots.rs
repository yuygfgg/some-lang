//! Select the runtime entry for each proof. The same site can have goals
//! from the executable and from an independent invocation.

mod declarations;

use super::{abi, capture, list, modules, nat, prepare_entry, string, Owned};
use crate::driver::{build_runtime_program, AssertionSites, CompiledProgram};
use crate::ids::{BodyId, FileId, ProofSiteId, Span};
use crate::mir::{OperationKind, ProofKind, TypedBody};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Marker {
    pub span: Span,
    kind: ProofKind,
}

/// Header checks belong to every concrete call. Named sites become obligations
/// only when a proof declaration selects them.
pub(super) type Requirements = BTreeMap<BodyId, BTreeMap<ProofSiteId, Span>>;

fn markers(body: &TypedBody) -> impl Iterator<Item = (ProofSiteId, Marker)> + '_ {
    body.iter_blocks().flat_map(|(_, block)| {
        block.operations.iter().filter_map(|op| match op.kind {
            OperationKind::ProofStart { site, kind } => Some((
                site,
                Marker {
                    span: op.source.primary,
                    kind,
                },
            )),
            _ => None,
        })
    })
}

pub(super) fn first_span(program: &CompiledProgram, file: FileId) -> Span {
    let Some(m) = program.proof_modules.get(&file) else {
        return Span::empty(file, 0);
    };
    m.proofs
        .first()
        .map(|d| d.span)
        .or_else(|| m.laws.first().map(|l| l.span))
        .or_else(|| m.law_imports.first().map(|i| i.span))
        .unwrap_or_else(|| Span::empty(file, 0))
}

fn named(program: &CompiledProgram, span: Span) -> Option<&crate::frontend::ast::ProofMarker> {
    program
        .proof_modules
        .get(&span.file)?
        .markers
        .iter()
        .find(|m| m.span == span)
}

pub(super) fn assertion_files(
    program: &CompiledProgram,
    include: impl Fn(FileId) -> bool,
) -> BTreeMap<FileId, Requirements> {
    let mut files = BTreeMap::<FileId, Requirements>::new();
    for body in &program.bodies {
        for (site, marker) in markers(body) {
            if marker.kind != ProofKind::Requires {
                continue;
            }
            // Module ownership and proof selection use the expanded file.
            // Map the span back to the source only when displaying it.
            let owner = marker.span.file;
            if include(owner) {
                files
                    .entry(owner)
                    .or_default()
                    .entry(body.id)
                    .or_default()
                    .insert(site, marker.span);
            }
        }
    }
    for (&id, module) in &program.proof_modules {
        if include(id) && module.has_declarations() {
            files.entry(id).or_default();
        }
    }
    files
}

#[derive(Default)]
pub(super) struct Bindings {
    pub values: Vec<Owned<abi::Binding>>,
    // Only executable goals cover all concrete instances of a site.
    // These become facts only after Lean has checked the entire companion.
    pub program_assertions: AssertionSites,
    // In the same order as the goals emitted by the Lean frontend.
    pub locations: Vec<Span>,
    pub(super) laws: super::laws::Laws,
    names: BTreeSet<String>,
    bodies: BTreeSet<BodyId>,
}

impl Bindings {
    fn unique(&mut self, prefix: String) -> String {
        if self.names.insert(prefix.clone()) {
            return prefix;
        }
        let mut count = 2;
        loop {
            let name = format!("{prefix}{count}");
            if self.names.insert(name.clone()) {
                return name;
            }
            count += 1;
        }
    }
    pub fn imports<'a>(
        &self,
        program: &'a CompiledProgram,
        source: &str,
    ) -> Result<modules::Imports<'a>, String> {
        self.laws.imports(program, &self.bodies, source)
    }
}

pub(super) struct AssertionGraph<'a> {
    pub program: &'a CompiledProgram,
    entry: Option<BodyId>,
    image: Option<capture::Captured>,
}

impl<'a> AssertionGraph<'a> {
    pub fn new(program: &'a CompiledProgram, entry: Option<BodyId>) -> Self {
        Self {
            program,
            entry,
            image: None,
        }
    }

    fn executable(&mut self) -> Result<&capture::Captured, String> {
        let entry = self
            .entry
            .ok_or("a whole-program proof needs an executable entry")?;
        if self.image.is_none() {
            let mut runtime = build_runtime_program(self.program);
            self.image = Some(capture::compile_for_proof(
                self.program,
                &mut runtime,
                entry,
            )?);
        }
        Ok(self.image.as_ref().unwrap())
    }

    pub fn bindings(&mut self, file: FileId, sites: &Requirements) -> Result<Bindings, String> {
        let program = self.program;
        let mut out = Bindings {
            laws: super::laws::Laws::load(program, file)?,
            ..Bindings::default()
        };
        if self.entry.is_some() && !sites.is_empty() {
            out.bind_requirements(program, self.executable()?, sites);
        }
        self.declarations(file, &mut out)?;
        Ok(out)
    }
}

fn instance_name(name: &str, index: usize, count: usize) -> String {
    if count > 1 {
        format!("{name}.instance{index}")
    } else {
        name.to_owned()
    }
}

impl Bindings {
    fn bind_requirements(
        &mut self,
        program: &CompiledProgram,
        image: &capture::Captured,
        sites: &Requirements,
    ) {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (body, checks) in sites {
            let Some(instances) = image.indices.get(body) else {
                continue;
            };
            self.program_assertions
                .extend(checks.keys().map(|&site| (*body, site)));
            let name = program.function_name(*body).map_or("callee", |(_, n)| n);
            for &target in instances.values() {
                groups.entry(name).or_default().push((target, checks));
            }
        }
        if !groups.is_empty() {
            self.bodies.extend(image.indices.keys().copied());
        }
        for (name, instances) in groups {
            let count = instances.len();
            for (index, (target, checks)) in instances.into_iter().enumerate() {
                let goals = checks
                    .iter()
                    .map(|(&site, &span)| (span, abi::require_site(nat(target), nat(site.index()))))
                    .collect();
                self.push(
                    instance_name(name, index, count),
                    image,
                    target,
                    goals,
                    None,
                    None,
                );
            }
        }
    }
}
