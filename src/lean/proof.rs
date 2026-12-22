//! Compile proof files on the same checked MIR that the execution backends use.
//! Each Lean frontend retains its parser and elaborator state. The host
//! resolves MIR requests from that frontend in memory.

pub(crate) mod templates;

use super::abi::{self, list, nat, string, Owned};
use super::capture;
use super::modules;
use crate::analysis::AnalysisLimits;
use crate::diagnostic::{Diagnostic, DiagnosticCode, ProofCode};
use crate::driver::{
    analyze_function, analyze_main, build_runtime_program, compile_project, compile_proof_file,
    normalize_calls, AnalysisReport, CompiledProgram,
};
use crate::ids::{BodyId, FileId, Span};
use crate::mir::OperationKind;
use crate::package::sdk::Sdk;
use crate::source::SourceMap;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

type Markers = BTreeMap<usize, Span>;
type Sites = BTreeMap<BodyId, Markers>;

fn failure(code: ProofCode, message: impl Into<String>, span: Span) -> Vec<Diagnostic> {
    vec![Diagnostic::new(DiagnosticCode::Proof(code), message, span)]
}

fn source_of(program: &CompiledProgram, span: Span) -> PathBuf {
    let file = program.sources.original_span(span).file;
    PathBuf::from(program.sources.file_name(file).unwrap_or("main.lang"))
}

pub(crate) fn verify(
    program: &mut CompiledProgram,
    report: &AnalysisReport,
) -> Result<(), Vec<Diagnostic>> {
    if !program.package_inputs.proofs.enabled {
        return Ok(());
    }
    let entry = proof_entry(program, report)?;
    verify_files(program, entry)
}

pub(crate) fn proof_entry(
    program: &CompiledProgram,
    report: &AnalysisReport,
) -> Result<BodyId, Vec<Diagnostic>> {
    Ok(report
        .analysis
        .contexts
        .get(report.root)
        .ok_or_else(|| {
            failure(
                ProofCode::Invalid,
                "missing analysis root for proof",
                Span::empty(program.file, 0),
            )
        })?
        .key()
        .body)
}

/// An explicit .lean request checks that file and its imports. It does not
/// impose obligations on other source modules in the concrete program.
pub(super) fn verify_companion(
    program: &mut CompiledProgram,
    path: &Path,
) -> Result<String, Vec<Diagnostic>> {
    let entry = if program.entry_main().is_some() {
        let report = analyze_main(program, &AnalysisLimits::default())?;
        Some(proof_entry(program, &report)?)
    } else {
        None
    };
    let files = assertion_files(program, entry, |id| id == program.file)?;
    let sites = files.into_values().flatten().collect();
    with_assertions(program, entry, |graph| {
        Ok(graph.verify(path, &sites)?.messages)
    })
}

fn assertion_files(
    program: &CompiledProgram,
    entry: Option<BodyId>,
    include: impl Fn(FileId) -> bool,
) -> Result<BTreeMap<PathBuf, Sites>, Vec<Diagnostic>> {
    let mut files = BTreeMap::<PathBuf, Sites>::new();
    for body in &program.bodies {
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                let OperationKind::ProofStart { site } = op.kind else {
                    continue;
                };
                let span = op.source.primary;
                if !include(span.file) {
                    continue;
                }
                if entry.is_none() {
                    return Err(failure(
                        ProofCode::Invalid,
                        "proof assertion needs a calling program. \
                         Select an executable entry that imports this module",
                        span,
                    ));
                }
                files
                    .entry(source_of(program, span).with_extension("lean"))
                    .or_default()
                    .entry(body.id)
                    .or_default()
                    .insert(site.index(), span);
            }
        }
    }
    Ok(files)
}

fn verify_files(program: &mut CompiledProgram, entry: BodyId) -> Result<(), Vec<Diagnostic>> {
    let plan = &program.package_inputs.proofs;
    let mut files = assertion_files(program, Some(entry), |id| plan.checks(id))?;
    let sdk = &program.sdk;
    let mut packages = BTreeSet::new();
    for (id, source) in program.source_modules() {
        if !plan.checks(id) {
            continue;
        }
        if let Some(module) = modules::standard_module(sdk, source)
            .map_err(|e| failure(ProofCode::Input, e, Span::empty(id, 0)))?
        {
            packages.insert(module);
        }
        let file = source.with_extension("lean");
        let present = sdk.has_file(&file).map_err(|error| {
            failure(
                ProofCode::Input,
                format!("{}: {error}", file.display()),
                Span::empty(id, 0),
            )
        })?;
        if present {
            files.entry(file).or_default();
        }
    }
    if files.is_empty() && packages.is_empty() {
        return Ok(());
    }
    with_assertions(program, Some(entry), |graph| {
        let program = graph.program;
        modules::require(&program.sdk, &packages)
            .map_err(|e| failure(ProofCode::Invalid, e, Span::empty(program.file, 0)))?;
        for (path, sites) in files {
            graph.verify(&path, &sites)?;
        }
        Ok(())
    })
}

/// Keep one image of the executable on its Lean thread for all companion
/// files. A program with only explicit contracts needs no executable image.
fn with_assertions<T: Send>(
    program: &mut CompiledProgram,
    entry: Option<BodyId>,
    check: impl FnOnce(&mut AssertionGraph<'_>) -> Result<T, Vec<Diagnostic>> + Send,
) -> Result<T, Vec<Diagnostic>> {
    let span = Span::empty(program.file, 0);
    frontend(move || {
        let mut graph = AssertionGraph {
            program,
            entry,
            image: None,
        };
        Ok(check(&mut graph))
    })
    .map_err(|e| failure(ProofCode::Invalid, e, span))?
}

struct AssertionGraph<'a> {
    program: &'a CompiledProgram,
    entry: Option<BodyId>,
    image: Option<capture::Captured>,
}

#[derive(Default)]
struct Bindings {
    values: Vec<Owned<abi::Binding>>,
    // The frontend binds the sites in this same order, including each
    // concrete instance of a generic source assertion.
    locations: Vec<Span>,
}

impl<'a> AssertionGraph<'a> {
    fn imports(&self, source: &str, sites: &Sites) -> Result<modules::Imports<'a>, String> {
        if sites.is_empty() {
            return modules::require_imports(self.program, source);
        }
        let image = self.image.as_ref().ok_or("missing assertion image")?;
        modules::assertion_imports(self.program, &image.indices, source)
    }

    fn verify(&mut self, path: &Path, sites: &Sites) -> Result<Elaboration, Vec<Diagnostic>> {
        let program = self.program;
        let first = sites.first_key_value().and_then(|(&body, markers)| {
            markers
                .first_key_value()
                .map(|(&site, &span)| (body, site, span))
        });
        let span = first.map_or_else(|| Span::empty(program.file, 0), |(_, _, span)| span);
        let text = program.sdk.text(path).map_err(|err| {
            let obligation = first
                .map(|(body, site, _)| {
                    let name = program.function_name(body).map_or("closure0", |(_, n)| n);
                    format!("expected theorem `{name}.assertion{site}_proof` in ")
                })
                .unwrap_or_default();
            failure(
                ProofCode::Missing,
                format!(
                    "{obligation}'{}': {err}\n\
                     Run `some-lang proof init` on the executable entry.",
                    path.display()
                ),
                span,
            )
        })?;
        let invalid = |e: String| failure(ProofCode::Invalid, e, span);
        let bindings = self.bindings(sites).map_err(invalid)?;
        let imports = self.imports(&text, sites).map_err(invalid)?;
        elaborate(
            path,
            &text,
            "SomeLangProof",
            Some(program),
            bindings.values,
            None,
            imports,
        )
        .map_err(invalid)
    }

    fn bindings(&mut self, sites: &Sites) -> Result<Bindings, String> {
        if sites.is_empty() {
            return Ok(Bindings::default());
        }
        let program = self.program;
        let image = match &self.image {
            Some(image) => image,
            None => {
                let entry = self
                    .entry
                    .ok_or("missing program entry for proof assertion")?;
                let mut runtime = build_runtime_program(program);
                self.image
                    .insert(capture::compile_for_proof(program, &mut runtime, entry)?)
            }
        };

        // Interface elaboration can emit a generic template and several
        // specialized bodies for the same declaration. They retain the exact
        // site numbers and source spans. Unrelated impls only share a name.
        let mut origins = BTreeMap::<(&Markers, Option<&str>), Vec<BodyId>>::new();
        let mut reserved = BTreeSet::new();
        for (&id, markers) in sites {
            let name = program.function_name(id).map(|(_, n)| n);
            reserved.extend(name);
            origins.entry((markers, name)).or_default().push(id);
        }
        let mut anonymous = (0..)
            .map(|i| format!("closure{i}"))
            .filter(|name| !reserved.contains(name.as_str()));

        let mut groups = BTreeMap::<String, Vec<(&Markers, usize)>>::new();
        for ((markers, source), bodies) in origins {
            let name = source
                .map(str::to_owned)
                .unwrap_or_else(|| anonymous.next().expect("unbounded closure names"));
            let group = groups.entry(name.clone()).or_default();
            // Only concrete graph bodies identify assertion sites. A branch
            // can still be unreachable on every execution of the entry.
            let mut instances = bodies
                .iter()
                .filter_map(|id| image.indices.get(id))
                .flat_map(|targets| targets.values())
                .peekable();
            if instances.peek().is_none() {
                return Err(format!(
                    "proof assertion in `{name}` needs a concrete call from the program entry"
                ));
            }
            group.extend(instances.map(|&target| (markers, target)));
        }

        // Resolve collisions across the entire file, including different
        // interface implementations and multiple instances of one body.
        let mut bindings = Bindings::default();
        for (name, group) in groups {
            let multiple = group.len() > 1;
            for (i, (markers, target)) in group.into_iter().enumerate() {
                let symbol = if multiple {
                    format!("{name}.instance{i}")
                } else {
                    name.clone()
                };
                bindings.locations.extend(markers.values().copied());
                bindings.values.push(abi::runtime_binding(
                    string(&symbol),
                    image.value.share(),
                    list(markers.keys().copied().map(nat)),
                    nat(target),
                ));
            }
        }
        Ok(bindings)
    }
}

// The Lean frontend runs module initializers. Lean permits only one importer
// at a time, and recursive proofs can exceed the default Rust thread stack.
pub(super) fn frontend<T: Send>(
    action: impl FnOnce() -> Result<T, String> + Send,
) -> Result<T, String> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    thread_local! { static ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
    // A source selector can trigger compile-time expansion. The suspended
    // frontend already owns the lock and a sufficiently large stack.
    if ACTIVE.get() {
        return action();
    }
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new()
            .name("some-lang-proof".into())
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(scope, || {
                let _lock = LOCK.lock().map_err(|e| e.to_string())?;
                abi::initialize()?;
                ACTIVE.set(true);
                action()
            })
            .map_err(|e| e.to_string())?;
        thread
            .join()
            .map_err(|_| "Lean frontend thread failed".to_owned())?
    })
}

fn render(errors: Vec<Diagnostic>, sources: &SourceMap) -> String {
    errors.iter().map(|e| e.render_plain(sources)).collect()
}

#[cfg(test)]
pub(super) fn load(path: &Path, entry: &str) -> Result<CompiledProgram, String> {
    load_with_sdk(path, entry, &Sdk::compiler(None))
}

pub(super) fn load_with_sdk(
    path: &Path,
    entry: &str,
    sdk: &Sdk,
) -> Result<CompiledProgram, String> {
    let mut sources = SourceMap::default();
    let program = if path.ends_with("some.toml") {
        compile_project(
            &mut sources,
            path,
            (!entry.is_empty()).then_some(entry),
            sdk.explicit_root(),
        )
    } else {
        if !entry.is_empty() {
            return Err("only a project accepts an entry name".into());
        }
        compile_proof_file(&mut sources, path, sdk)
    };
    let mut program = program.map_err(|errors| render(errors, &sources))?;
    normalize_calls(&mut program).map_err(|errors| render(errors, &program.sources))?;
    Ok(program)
}

pub(super) fn prepare_entry(
    program: &CompiledProgram,
    def: crate::ids::DefId,
) -> Result<(crate::runtime::RuntimeProgram, BodyId), String> {
    analyze_function(program, def, &AnalysisLimits::default())
        .map_err(|errors| render(errors, &program.sources))?;
    Ok((build_runtime_program(program), program.body_of[&def]))
}

pub(super) struct Elaboration {
    pub messages: String,
    pub requested_mir: bool,
    pub inputs: modules::Inputs,
}

pub(super) fn elaborate(
    path: &Path,
    source: &str,
    module: &str,
    current: Option<&CompiledProgram>,
    bindings: Vec<Owned<abi::Binding>>,
    output: Option<&Path>,
    mut imports: modules::Imports<'_>,
) -> Result<Elaboration, String> {
    let mut inputs = modules::Inputs::default();
    let assertions = !bindings.is_empty();
    let bindings = list(bindings.into_iter());
    let certificate = if assertions && output.is_none() {
        imports.certificate(source, &bindings)
    } else {
        Default::default()
    };
    let state = abi::start_file(
        string(&path.to_string_lossy()),
        string(source),
        string(module),
        bindings,
        list(imports.paths.into_iter()),
        string(&certificate.name),
    )
    .result()?;
    let requested_mir = !abi::request_selector(state.share()).text().is_empty();
    let state = resolve_requests(
        state,
        path,
        current,
        imports.sdk,
        output.is_some().then_some(&mut inputs),
    )?;
    let dest = output.map_or_else(String::new, |p| p.to_string_lossy().into_owned());
    let messages = abi::finish_file(state, string(&dest), string(&certificate.output()))
        .result()?
        .text();
    // An unwritable cache must not change a completed verification.
    let _ = certificate.publish();
    Ok(Elaboration {
        messages,
        requested_mir,
        inputs,
    })
}

fn resolve_requests(
    mut state: Owned<abi::Session>,
    path: &Path,
    current: Option<&CompiledProgram>,
    sdk: &Sdk,
    mut inputs: Option<&mut modules::Inputs>,
) -> Result<Owned<abi::Session>, String> {
    let mut loaded = BTreeMap::new();
    loop {
        let selector = abi::request_selector(state.share()).text();
        if selector.is_empty() {
            break;
        }
        let file = abi::request_file(state.share()).text();
        let program = if file.is_empty() {
            current.ok_or("no some-lang module is associated with this proof")?
        } else {
            let file = path.parent().unwrap_or(Path::new(".")).join(&file);
            let entry = abi::request_entry(state.share()).text();
            let key = (file, entry);
            match loaded.entry(key) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let (file, entry) = e.key();
                    let program = load_with_sdk(file, entry, sdk)?;
                    e.insert(program)
                }
            }
        };
        if let Some(inputs) = inputs.as_deref_mut() {
            inputs.record(program)?;
        }
        // A local selector belongs to the source next to this proof. An
        // unrelated entry module may declare the same spelling.
        let local = if file.is_empty() && !selector.contains("::") {
            program
                .source_modules()
                .find(|(_, source)| source.with_extension("lean") == path)
                .and_then(|(id, _)| program.file_value(id, &selector))
        } else {
            None
        };
        let def = match local {
            Some(value) => value.def_id,
            None => capture::select(program, &selector)?,
        };
        let (mut runtime, root) = prepare_entry(program, def)?;
        // A proof can quantify over external replies. Execution and runtime
        // comparison still reject bodies that require a C implementation.
        let image = capture::compile_for_proof(program, &mut runtime, root)?;
        state = abi::bind_file(state, image.value).result()?;
    }
    Ok(state)
}
