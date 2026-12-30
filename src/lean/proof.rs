//! Compile proof files on the same checked MIR that the execution backends use.
//! Each Lean frontend retains its parser and elaborator state. The host
//! resolves MIR requests from that frontend in memory.

mod instance;
mod laws;
mod roots;
pub(crate) mod templates;

use roots::{assertion_files, AssertionGraph, Requirements};

use super::abi::{self, list, nat, string, Owned};
use super::capture;
use super::modules;
use crate::analysis::AnalysisLimits;
use crate::diagnostic::{Diagnostic, DiagnosticCode, ProofCode};
use crate::driver::{
    analyze_function, analyze_main, build_runtime_program, compile_project, compile_proof_file,
    normalize_calls, AnalysisReport, AssertionSites, CompiledProgram,
};
use crate::ids::{BodyId, FileId, Span};
use crate::package::sdk::Sdk;
use crate::source::SourceMap;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn failure(code: ProofCode, message: impl Into<String>, span: Span) -> Vec<Diagnostic> {
    vec![Diagnostic::new(DiagnosticCode::Proof(code), message, span)]
}

pub(crate) fn verify(
    program: &mut CompiledProgram,
    report: &AnalysisReport,
) -> Result<AssertionSites, Vec<Diagnostic>> {
    if !program.package_inputs.proofs.enabled {
        return Ok(AssertionSites::new());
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
    let file = program.file;
    let sites = assertion_files(program, |id| id == file)
        .remove(&file)
        .unwrap_or_default();
    with_assertions(program, entry, |graph| {
        let (output, _) = graph.verify(file, path, &sites)?;
        Ok(output.messages)
    })
}

fn verify_files(
    program: &mut CompiledProgram,
    entry: BodyId,
) -> Result<AssertionSites, Vec<Diagnostic>> {
    let plan = &program.package_inputs.proofs;
    let mut sites = assertion_files(program, |id| plan.checks(id));
    let mut files = BTreeMap::new();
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
        let markers = sites.remove(&id);
        if !present && markers.is_none() {
            continue;
        }
        if files
            .insert(file.clone(), (id, markers.unwrap_or_default()))
            .is_some()
        {
            return Err(failure(
                ProofCode::Input,
                format!(
                    "multiple sources need the same proof file '{}'",
                    file.display()
                ),
                Span::empty(id, 0),
            ));
        }
    }
    if let Some((&id, _)) = sites.first_key_value() {
        return Err(failure(
            ProofCode::Input,
            "cannot locate the source module for a proof declaration",
            roots::first_span(program, id),
        ));
    }
    if files.is_empty() && packages.is_empty() {
        return Ok(AssertionSites::new());
    }
    with_assertions(program, Some(entry), |graph| {
        let program = graph.program;
        modules::require(&program.sdk, &packages)
            .map_err(|e| failure(ProofCode::Invalid, e, Span::empty(program.file, 0)))?;
        let mut proved = AssertionSites::new();
        for (path, (id, sites)) in files {
            let (_, verified) = graph.verify(id, &path, &sites)?;
            proved.extend(verified);
        }
        Ok(proved)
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
        let mut graph = AssertionGraph::new(program, entry);
        Ok(check(&mut graph))
    })
    .map_err(|e| failure(ProofCode::Invalid, e, span))?
}

impl AssertionGraph<'_> {
    fn verify(
        &mut self,
        file: FileId,
        path: &Path,
        sites: &Requirements,
    ) -> Result<(Elaboration, AssertionSites), Vec<Diagnostic>> {
        let program = self.program;
        let first = sites.values().flat_map(|markers| markers.values()).next();
        let span = first
            .copied()
            .unwrap_or_else(|| roots::first_span(program, file));
        let bindings = self
            .bindings(file, sites)
            .map_err(|e| failure(ProofCode::Invalid, e, span))?;
        let span = bindings.locations.first().copied().unwrap_or(span);
        let invalid = |e: String| failure(ProofCode::Invalid, e, span);
        // A requires clause with no caller in this graph creates no
        // whole-program goal. Still check a companion if one exists.
        if bindings.values.is_empty()
            && !program
                .sdk
                .has_file(path)
                .map_err(|e| invalid(e.to_string()))?
        {
            return Ok(Default::default());
        }
        let text = program.sdk.text(path).map_err(|err| {
            let obligation = bindings
                .values
                .first()
                .map(|binding| {
                    let name = abi::first_goal(binding.share()).text();
                    format!("expected theorem `{name}` in ")
                })
                .unwrap_or_default();
            failure(
                ProofCode::Missing,
                format!(
                    "{obligation}'{}': {err}\n\
                     Run `some-lang proof init` on the source or project entry.",
                    path.display()
                ),
                span,
            )
        })?;
        let imports = bindings.imports(program, &text).map_err(invalid)?;
        let output = elaborate(
            path,
            &text,
            "SomeLangProof",
            Some(program),
            bindings.values,
            None,
            imports,
        )
        .map_err(|err| {
            let source = err.goal.and_then(|i| bindings.locations.get(i));
            failure(
                ProofCode::Invalid,
                err.message,
                source.copied().unwrap_or(span),
            )
        })?;
        Ok((output, bindings.program_assertions))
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

#[derive(Default)]
pub(super) struct Elaboration {
    pub messages: String,
    pub requested_mir: bool,
    pub inputs: modules::Inputs,
}

/// The optional goal index refers to the source spans in `Bindings`.
pub(super) struct ElaborationError {
    pub message: String,
    goal: Option<usize>,
}

pub(super) fn elaborate(
    path: &Path,
    source: &str,
    module: &str,
    current: Option<&CompiledProgram>,
    bindings: Vec<Owned<abi::Binding>>,
    output: Option<&Path>,
    mut imports: modules::Imports<'_>,
) -> Result<Elaboration, ElaborationError> {
    let mut inputs = modules::Inputs::default();
    let assertions = !bindings.is_empty();
    let bindings = list(bindings.into_iter());
    let certificate = if assertions && output.is_none() {
        imports.certificate(source, &bindings, modules::CertificateMode::ReadWrite)
    } else {
        Default::default()
    };
    let site = abi::failure_site()
        .result()
        .map_err(|message| ElaborationError {
            message,
            goal: None,
        })?;
    let failed = |message| ElaborationError {
        message,
        goal: site.index(),
    };
    let state = abi::start_file(
        string(&path.to_string_lossy()),
        string(source),
        string(module),
        bindings,
        list(imports.paths.into_iter()),
        string(&certificate.name),
        site.share(),
    )
    .result()
    .map_err(failed)?;
    let requested_mir = !abi::request_selector(state.share()).text().is_empty();
    let state = resolve_requests(
        state,
        path,
        current,
        imports.sdk,
        output.is_some().then_some(&mut inputs),
    )
    .map_err(failed)?;
    let dest = output.map_or_else(String::new, |p| p.to_string_lossy().into_owned());
    let messages = abi::finish_file(state, string(&dest), string(&certificate.output()))
        .result()
        .map_err(failed)?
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
