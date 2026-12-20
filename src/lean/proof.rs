//! Compile proof files on the same checked MIR that the execution backends use.
//! Lean retains the parser and elaborator state. Rust resolves each request
//! without a source export, a second compiler process or a callback.

pub(crate) mod templates;

use super::abi::{self, list, nat, string, Owned};
use super::capture;
use super::modules;
use crate::analysis::{AnalysisLimits, SpecializationLimits};
use crate::diagnostic::{Diagnostic, DiagnosticCode, ProofCode};
use crate::driver::{
    analyze_function, build_runtime_program, check_specializations, compile_project,
    compile_proof_file, normalize_calls, AnalysisReport, CompiledProgram,
};
use crate::ids::{BodyId, Span};
use crate::mir::{BodyKind, OperationKind};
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
    let entry = proof_entry(program, report)?;
    verify_files(program, Some(entry)).map(|_| ())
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

/// A library has no executable calling context. Require independent proofs
/// in every source module and report any obligation that needs a caller.
pub(super) fn verify_library(program: &mut CompiledProgram) -> Result<String, Vec<Diagnostic>> {
    verify_files(program, None)
}

fn assertion_files(program: &CompiledProgram) -> BTreeMap<PathBuf, Sites> {
    let mut files = BTreeMap::<PathBuf, Sites>::new();
    for body in &program.bodies {
        for (_, block) in body.iter_blocks() {
            for op in &block.operations {
                if let OperationKind::ProofStart { site } = op.kind {
                    let span = op.source.primary;
                    files
                        .entry(source_of(program, span).with_extension("lean"))
                        .or_default()
                        .entry(body.id)
                        .or_default()
                        .insert(site.index(), span);
                }
            }
        }
    }
    files
}

fn verify_files(
    program: &mut CompiledProgram,
    entry: Option<BodyId>,
) -> Result<String, Vec<Diagnostic>> {
    let mut files = assertion_files(program);
    let sdk = program.sdk.clone();
    let mut packages = BTreeSet::new();
    for (id, source) in program.source_modules() {
        if let Some(module) = modules::standard_module(&sdk, source)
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
    if !packages.is_empty() {
        frontend(|| modules::require(&sdk, &packages))
            .map_err(|e| failure(ProofCode::Invalid, e, Span::empty(program.file, 0)))?;
    }
    let mut messages = String::new();
    for (path, sites) in files {
        let first = sites.iter().find_map(|(&body, markers)| {
            markers
                .first_key_value()
                .map(|(&site, &span)| (body, site, span))
        });
        let span = first.map_or_else(|| Span::empty(program.file, 0), |(_, _, span)| span);
        let text = sdk.text(&path).map_err(|err| {
            let obligation = first
                .map(|(body, site, _)| {
                    let name = program.function_name(body).map_or("closure0", |(_, n)| n);
                    format!("expected theorem `{name}.assertion{site}_proof` in ")
                })
                .unwrap_or_default();
            failure(
                ProofCode::Missing,
                format!(
                    "{obligation}'{}': {err}\nGenerate a template with `some-lang proof init {}`.",
                    path.display(),
                    path.with_extension("lang").display()
                ),
                span,
            )
        })?;
        let root = &mut *program;
        let result = frontend(move || {
            let program = &*root;
            let imports = modules::require_imports(&program.sdk, &text)?;
            let bindings = assertion_bindings(program, entry, &sites)?;
            elaborate(
                &path,
                &text,
                "SomeLangProof",
                Some(program),
                bindings.values,
                None,
                imports,
            )
        });
        let proof = result.map_err(|e| failure(ProofCode::Invalid, e, span))?;
        messages.push_str(&proof.messages);
    }
    Ok(messages)
}

struct Instance<'a> {
    markers: &'a Markers,
    image: Owned<abi::Image>,
    target: Option<usize>,
}

impl Instance<'_> {
    fn bind(self, name: &str) -> Owned<abi::Binding> {
        let sites = list(self.markers.keys().copied().map(nat));
        match self.target {
            Some(body) => abi::runtime_binding(string(name), self.image, sites, nat(body)),
            None => abi::proof_binding(string(name), self.image, sites),
        }
    }
}

/// Only a single, non-generic function can supply its own entry. Check
/// the graph size before instantiating callees outside the main analysis.
fn function_image(
    program: &CompiledProgram,
    runtime: &mut crate::runtime::RuntimeProgram,
    entry: Option<BodyId>,
    bodies: &[BodyId],
) -> Result<Option<capture::Captured>, String> {
    let &[id] = bodies else {
        return Ok(None);
    };
    let body = runtime.body(id).ok_or("missing assertion body")?;
    let signature = runtime
        .signatures
        .get(body.signature)
        .ok_or("missing assertion signature")?;
    if body.kind != BodyKind::Function || !signature.generic_params.is_empty() {
        return Ok(None);
    }
    if entry.is_none() {
        let def = program
            .body_of
            .iter()
            .find_map(|(&def, &body)| (body == id).then_some(def))
            .ok_or("missing assertion declaration")?;
        analyze_function(program, def, &AnalysisLimits::default())
            .map_err(|errors| render(errors, &program.sources))?;
    } else if Some(id) != entry {
        check_specializations(program, id, SpecializationLimits::default())
            .map_err(|errors| render(errors, &program.sources))?;
    }
    capture::compile(program, runtime, id).map(Some)
}

/// Use universal input quantification for self-contained functions. An
/// assertion that can inspect a caller, task or resource uses the actual
/// executable graph and the target body index of each concrete instance.
#[derive(Default)]
struct Bindings {
    values: Vec<Owned<abi::Binding>>,
    // The frontend binds the sites in this same order, including each
    // concrete instance of a generic source assertion.
    locations: Vec<Span>,
}

fn assertion_bindings(
    program: &CompiledProgram,
    entry: Option<BodyId>,
    sites: &Sites,
) -> Result<Bindings, String> {
    if sites.is_empty() {
        return Ok(Bindings::default());
    }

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

    let mut runtime = build_runtime_program(program);
    let mut graph = None;
    let mut groups = BTreeMap::<String, Vec<Instance>>::new();
    for ((markers, source), bodies) in origins {
        let name = source
            .map(str::to_owned)
            .unwrap_or_else(|| anonymous.next().expect("unbounded closure names"));
        let group = groups.entry(name.clone()).or_default();
        if let Some(image) = function_image(program, &mut runtime, entry, &bodies)? {
            if image.value.independent() {
                group.push(Instance {
                    markers,
                    image: image.value,
                    target: None,
                });
                continue;
            }
            if Some(image.entry) == entry {
                graph = Some(image);
            }
        }

        let root = entry.ok_or_else(|| format!(
            "proof assertion in `{name}` needs a calling program. Check the executable entry that imports this module"
        ))?;
        let image = match &graph {
            Some(graph) => graph,
            None => graph.insert(capture::compile(program, &mut runtime, root)?),
        };
        // An unused template has no executable instance. Require at least
        // one actual target for this source, and bind every such target.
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
        for &target in instances {
            group.push(Instance {
                markers,
                image: image.value.share(),
                target: Some(target),
            });
        }
    }

    // Resolve collisions across the entire file, including different
    // interface implementations and multiple instances of one body.
    let mut bindings = Bindings::default();
    for (name, group) in groups {
        let multiple = group.len() > 1;
        for (i, instance) in group.into_iter().enumerate() {
            let symbol = if multiple {
                format!("{name}.instance{i}")
            } else {
                name.clone()
            };
            bindings
                .locations
                .extend(instance.markers.values().copied());
            bindings.values.push(instance.bind(&symbol));
        }
    }
    Ok(bindings)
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

pub(super) fn compile_entry(
    program: &CompiledProgram,
    selector: &str,
) -> Result<(crate::runtime::RuntimeProgram, capture::Captured), String> {
    compile_definition(program, capture::select(program, selector)?)
}

fn compile_definition(
    program: &CompiledProgram,
    def: crate::ids::DefId,
) -> Result<(crate::runtime::RuntimeProgram, capture::Captured), String> {
    analyze_function(program, def, &AnalysisLimits::default())
        .map_err(|errors| render(errors, &program.sources))?;
    let mut runtime = build_runtime_program(program);
    let image = capture::compile(program, &mut runtime, program.body_of[&def])?;
    Ok((runtime, image))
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
    imports: modules::Imports<'_>,
) -> Result<Elaboration, String> {
    let mut inputs = modules::Inputs::default();
    let state = abi::start_file(
        string(&path.to_string_lossy()),
        string(source),
        string(module),
        list(bindings.into_iter()),
        imports.paths,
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
    let messages = abi::finish_file(state, string(&dest)).result()?.text();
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
        let (_, image) = match local {
            Some(value) => compile_definition(program, value.def_id)?,
            None => compile_entry(program, &selector)?,
        };
        state = abi::bind_file(state, image.value).result()?;
    }
    Ok(state)
}
