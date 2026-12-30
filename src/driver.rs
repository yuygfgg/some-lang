//! Library pipeline entry points and command-line handling.
//!
//! The driver never exits the process. It returns a `CliOutcome` whose code is
//! one of the frozen exit constants and whose diagnostics are structured
//! values. `main` renders them and calls `std::process::exit`.
//!
//! The library entry points are intentionally narrow:
//! [`compile_source`] runs the syntax, collection, lowering, and finalization
//! phases; [`analyze_main`] prepares a shape for `main` and tabulates it;
//! [`check_main`] freezes a successful result into a [`CheckedProgram`]; and
//! [`execute_checked`] runs that result with the concrete interpreter.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt;
use std::path::Path;

use crate::analysis::limits::{AnalysisLimits, LimitKind};
use crate::analysis::prepare::{
    prepare_body_layout, reachable_closures, PrepareError, PreparedBodyShapeTable, RoleAllocator,
};
use crate::analysis::solver::{analyze_program_with_constants, AnalysisFailure, ProgramAnalysis};
use crate::analysis::specialization::{
    prepare_with_destructors, PreparationError, SpecializationError, SpecializationLimits,
    SpecializationTable,
};
use crate::diagnostic::{
    CapabilityCode, Diagnostic, DiagnosticCode, InternalCode, ResourceLimitCode, TypeCode,
};
use crate::dump::DumpMode;
pub use crate::dump::{dump_analysis, dump_analysis_named, dump_program, dump_schema, DumpError};
use crate::ids::{
    BodyId, CallSiteId, ContextId, DefId, FileId, IntrinsicId, ProgramPoint, ProofSiteId, Span,
    TypeId,
};
use crate::mir::finalize::{DiagnosticOrigin, FinalizeOutput, RecoveryReport, VerificationStatus};
use crate::mir::{
    build_cleanup_sets, finalize_program, lower_program, BodyKind, CallTarget, CleanupSetTable,
    ConstantPool, FrameLayouts, SignatureTable, TypedBody,
};
use crate::runtime::{
    ExecutionLimits, ExecutionOutcome, FieldLayout, Machine, OptionLayout, ParseI64Layout,
    RecordLayout, ResultLayout, RowLayoutLayout, RuntimeError, RuntimeErrorKind, RuntimeLayouts,
    RuntimePrelude, RuntimeProgram, TraceId, VariantLayout,
};
use crate::source::SourceMap;
use crate::types::definitions::Definitions;
use crate::types::interner::TypeInterner;
use crate::types::prelude::IntrinsicKind;
use crate::types::{IntType, TypeKind};

mod cli;
pub mod editor;
mod expansion;
mod modules;
mod services;
use crate::frontend::interfaces::{self, proofs::ProofPlan};
use crate::package::{sdk::Sdk, PackageInputs, Packages, Selection};
use expansion::Session;
pub(crate) use modules::ProofSymbol;

pub const EXIT_SUCCESS: i32 = 0;
pub const EXIT_SOURCE_REJECTED: i32 = 1;
pub const EXIT_USAGE_IO_RESOURCE_LIMIT: i32 = 2;
pub const EXIT_SOURCE_ABORT: i32 = 3;
pub const EXIT_INTERNAL_DEFECT: i32 = 4;

/// The finite budget for `run` when the caller omits `--instruction-limit`.
/// Library callers can also use [`ExecutionLimits::unlimited`].
pub const DEFAULT_CLI_INSTRUCTION_LIMIT: u64 = 500_000;

pub const USAGE: &str = concat!(
    "usage: some-lang check [file] [--c-shim file.c] [-I dir] [-L dir] [-l lib]\n",
    "       some-lang check [file.lean | --std | --proofs] [--std-root DIR]\n",
    "       some-lang proof init|add|list|show [file.lang] [project options]\n",
    "       some-lang run [file] [--interpreter rust|lean] [--instruction-limit N] [--no-run-checks] [--c-shim file.c] [-I dir] [-L dir] [-l lib] [-- args...]\n",
    "       some-lang build [file] [--target triple] [-o output] [--emit-llvm] [-g] [-O0|-O2] [--c-shim file.c] [-I dir] [-L dir] [-l lib]\n",
    "       some-lang dump expanded|mir|schema|analysis [file] [--c-shim file.c] [-I dir] [-L dir] [-l lib]\n",
    "       some-lang --help\n",
    "       omit the source file to select a project entry from some.toml\n",
    "       project options: [--manifest-path FILE] [--entry NAME] [--package-root DIR]\n",
    "       use --std-root DIR to select a standard library root\n",
    "       use --meta-checks to validate ownership at runtime during source expansion\n",
    "       use --instruction-limit N to set a positive instruction budget for run (default 500000)\n",
    "       use --no-run-checks to skip runtime ownership validation in the target program\n",
);

/// A fully compiled source program with no unresolved requests.
#[derive(Debug)]
pub struct CompiledProgram {
    pub(crate) package_inputs: PackageInputs,
    pub(crate) sdk: Sdk,
    pub sources: SourceMap,
    pub definitions: Definitions,
    pub types: TypeInterner,
    pub constants: ConstantPool,
    pub signatures: SignatureTable,
    pub bodies: Vec<TypedBody>,
    pub frame_layouts: FrameLayouts,
    pub cleanup_sets: CleanupSetTable,
    pub body_of: BTreeMap<DefId, BodyId>,
    pub def_name: BTreeMap<DefId, String>,
    module_prefixes: BTreeMap<FileId, String>,
    pub(crate) entry_modules: BTreeSet<FileId>,
    proof_names: modules::ProofNames,
    pub(crate) proof_modules: BTreeMap<FileId, crate::frontend::ast::ProofModule>,
    /// Keep the bound definitions before interface specialization only for
    /// programs that declare proof targets.
    pub(crate) proof_source:
        Option<Box<(crate::frontend::ast::File, crate::package::ModuleOwners)>>,
    function_names: BTreeMap<BodyId, Span>,
    pub file: FileId,
}

impl CompiledProgram {
    pub(crate) fn source_modules(&self) -> impl Iterator<Item = (FileId, &Path)> {
        self.module_prefixes
            .keys()
            .filter_map(|&id| self.sources.file_name(id).map(|name| (id, Path::new(name))))
    }

    pub(crate) fn function_identifier(&self, body: BodyId) -> Option<(FileId, &str)> {
        let span = *self.function_names.get(&body)?;
        Some((span.file, self.sources.span_text(span)?))
    }

    /// Return the defining module and written identifier of a source function.
    /// An interface instance keeps its implementation's name. Compiler-only
    /// declarations have no source name. The module is empty for a single file.
    pub fn function_name(&self, body: BodyId) -> Option<(&str, &str)> {
        let (file, name) = self.function_identifier(body)?;
        Some((self.module_prefixes.get(&file)?, name))
    }

    /// Find the value declared under this identifier in the defining module.
    /// The module prefix comes from [`CompiledProgram::function_name`].
    pub fn module_value(&self, prefix: &str, name: &str) -> Option<&crate::types::ValueDef> {
        self.definitions.value(&modules::qualified(prefix, name))
    }

    /// Pair each foreign model body with its binding and source declaration.
    pub(crate) fn foreign_functions(
        &self,
    ) -> impl Iterator<
        Item = (
            BodyId,
            &crate::frontend::ast::ForeignBinding,
            &crate::types::ValueDef,
        ),
    > {
        self.definitions.values().filter_map(|value| {
            let binding = value.foreign.as_ref()?;
            Some((self.body_of[&value.def_id], binding, value))
        })
    }
    /// Resolve a local declaration in its source module. Proof files and
    /// the executable entry use the same module qualification rules.
    pub(crate) fn file_value(&self, file: FileId, name: &str) -> Option<&crate::types::ValueDef> {
        let prefix = self.module_prefixes.get(&file)?;
        self.module_value(prefix, name)
            .filter(|value| value.span.file == file)
    }

    /// The `main` declaration in the entry module, if present.
    pub fn entry_main(&self) -> Option<&crate::types::definitions::ValueDef> {
        self.entry_value("main")
    }

    /// Look up an unqualified value name in the entry module, including
    /// programs whose imports cause the compiler to qualify declarations.
    pub fn entry_value(&self, entry: &str) -> Option<&crate::types::definitions::ValueDef> {
        self.file_value(self.file, entry)
    }
}

/// The pipeline stage that produced a compile failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CompileStage {
    Source,
    Parse,
    Expand,
    Collect,
    Check,
    Lower,
    Finalize,
}

/// A failed compilation with the structured status of the stage that stopped it.
///
/// The public [`compile_source`] entry point exposes only the diagnostics. The
/// driver and dump writer keep this record so rejection/incompleteness labels
/// come from the pipeline status rather than from message text.
#[derive(Debug)]
pub(crate) struct CompileFailure {
    pub(crate) stage: CompileStage,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) verification: Option<VerificationStatus>,
    pub(crate) recovery: RecoveryReport,
}

impl CompileFailure {
    fn into_diagnostics(self) -> Vec<Diagnostic> {
        let mut diagnostics = self.diagnostics;
        normalize_inference_resource_limits(&mut diagnostics);
        diagnostics
    }

    fn new(stage: CompileStage, diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            stage,
            diagnostics,
            verification: None,
            recovery: RecoveryReport::default(),
        }
    }

    fn finalization(
        diagnostics: Vec<Diagnostic>,
        verification: VerificationStatus,
        recovery: RecoveryReport,
    ) -> Self {
        Self {
            stage: CompileStage::Finalize,
            diagnostics,
            verification: Some(verification),
            recovery,
        }
    }

    /// True when the failure is a bounded or explicitly skipped result rather
    /// than a source rejection.
    pub(crate) fn is_incomplete(&self) -> bool {
        let has_real_finding = self
            .diagnostics
            .iter()
            .any(|diagnostic| has_source_code(diagnostic) || has_internal_defect(diagnostic));
        let skipped_finalization = self.stage == CompileStage::Finalize
            && matches!(
                self.verification,
                Some(VerificationStatus::SkippedRecoveryOnly)
            );
        let recovered_without_a_real_finding = !self.recovery.is_empty() && !has_real_finding;
        if skipped_finalization || recovered_without_a_real_finding {
            return true;
        }
        // A real source finding or internal defect dominates a co-occurring
        // unsupported/resource result: the program was rejected, not merely
        // left incomplete.
        if has_real_finding {
            return false;
        }
        self.diagnostics.iter().any(|diagnostic| {
            matches!(
                diagnostic.code,
                DiagnosticCode::ResourceLimit(_)
                    | DiagnosticCode::Internal(InternalCode::NotImplemented | InternalCode::Io)
            )
        })
    }
}

/// Recoverable errors belong to one compilation root. Retain the first
/// failing stage even if a later phase cannot continue.
#[derive(Default)]
struct FrontendDiagnostics {
    first: Option<CompileStage>,
    errors: Vec<Diagnostic>,
}

impl FrontendDiagnostics {
    fn record(&mut self, stage: CompileStage, errors: Vec<Diagnostic>) {
        if !errors.is_empty() {
            self.first.get_or_insert(stage);
            self.errors.extend(errors);
        }
    }

    fn stop(&mut self, mut failure: CompileFailure) -> CompileFailure {
        if let Some(first) = self.first {
            failure.stage = first;
            self.errors.append(&mut failure.diagnostics);
            failure.diagnostics = std::mem::take(&mut self.errors);
        }
        failure
    }
}

/// One completed interprocedural capability analysis.
#[derive(Debug)]
pub struct AnalysisReport {
    /// The requested root context.
    pub root: ContextId,
    /// All reached contexts, waiters, and status.
    pub analysis: ProgramAnalysis,
    /// The prepared body-shape table the report was computed against.
    pub bodies_prepared: PreparedBodyShapeTable,
}

/// A program that passed all checks for its execution root.
///
/// Only the driver can create this value. Its program and analysis remain
/// paired until [`CheckedProgram::into_program`] discards the report.
///
/// ```compile_fail
/// use some_lang::driver::{CheckedData, CheckedProgram};
/// fn fabricate(data: CheckedData) -> CheckedProgram {
///     CheckedProgram(data)
/// }
/// ```
///
/// ```compile_fail
/// use some_lang::driver::{CheckedProgram, CompiledProgram};
/// fn replace(checked: &mut CheckedProgram, other: CompiledProgram) {
///     checked.program = other;
/// }
/// ```
///
/// ```compile_fail
/// use some_lang::{driver::CheckedProgram, ids::BodyId};
/// fn replace_captures(checked: &CheckedProgram, body: BodyId, sig: some_lang::ids::SignatureId) {
///     checked.program.definitions.set_closure_shape(body, sig, Vec::new());
/// }
/// ```
#[derive(Debug)]
pub struct CheckedProgram(CheckedData);

/// A proof site number is local to its MIR body.
pub type AssertionSites = BTreeSet<(BodyId, ProofSiteId)>;

/// Read-only access to the exact inputs and results of a completed check.
#[derive(Debug)]
pub struct CheckedData {
    pub program: CompiledProgram,
    pub report: AnalysisReport,
    /// Conditions proved true at every visit from this executable's entry.
    pub proved_assertions: AssertionSites,
}

impl std::ops::Deref for CheckedProgram {
    type Target = CheckedData;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// The interpreter and native emitter use the same suspension boundaries.
/// At a spawn site the stack proof describes the child. Spawning itself
/// never suspends the caller.
pub(crate) struct TaskCalls {
    synchronous: BTreeMap<BodyId, BTreeSet<CallSiteId>>,
    group_wait: Option<IntrinsicId>,
}

impl TaskCalls {
    pub(crate) fn synchronous(&self, body: BodyId, site: CallSiteId) -> bool {
        self.synchronous
            .get(&body)
            .is_some_and(|sites| sites.contains(&site))
    }

    pub(crate) fn may_park(&self, body: BodyId, site: CallSiteId, target: &CallTarget) -> bool {
        match target {
            CallTarget::Direct(_) | CallTarget::Callable(_) => !self.synchronous(body, site),
            CallTarget::Join | CallTarget::GeneratorResume { .. } => true,
            CallTarget::Intrinsic(id) => self.group_wait == Some(*id),
            CallTarget::Spawn | CallTarget::SpawnIn | CallTarget::GeneratorConstructor(_) => false,
        }
    }
}

impl CheckedProgram {
    /// Discard the analysis and recover the editable program. Call
    /// [`check_main`] again before passing it to a checked execution API.
    pub fn into_program(self) -> CompiledProgram {
        self.0.program
    }

    pub(crate) fn task_calls(&self) -> TaskCalls {
        TaskCalls {
            synchronous: self.report.analysis.no_park_calls(),
            group_wait: self
                .program
                .definitions
                .intrinsics()
                .iter()
                .find(|def| def.intrinsic_kind == IntrinsicKind::TaskGroupWait)
                .map(|def| def.id),
        }
    }

    /// A synchronous C callback must return into the live C frame in every
    /// reachable calling context, including calls made by implicit cleanup.
    pub(crate) fn check_callback(
        &self,
        body: BodyId,
        symbol: &str,
        contexts: &[&crate::analysis::ContextData],
    ) -> Result<(), String> {
        if self
            .report
            .bodies_prepared
            .foreign_callbacks
            .contains(&body)
            && (contexts.is_empty() || contexts.iter().any(|c| c.body_may_park))
        {
            return Err(format!(
                "synchronous C callback in '{symbol}' can park on the worker stack"
            ));
        }
        Ok(())
    }
}

/// Run the complete source-to-finalized-MIR pipeline for one source string.
pub fn compile_source(name: &str, text: &str) -> Result<CompiledProgram, Vec<Diagnostic>> {
    compile_source_detailed(name, text).map_err(CompileFailure::into_diagnostics)
}

/// Compile an entry and its transitive imports. The caller retains the source
/// map for rendering diagnostics on failure. Standard imports use the SDK at
/// `std_root` or the bundled SDK when the caller omits the root.
pub fn compile_file(
    sources: &mut SourceMap,
    entry: &Path,
    std_root: Option<&Path>,
) -> Result<CompiledProgram, Vec<Diagnostic>> {
    let selection = Selection {
        std_root: std_root.map(Path::to_owned),
        ..Default::default()
    };
    compile_selection(sources, selection, Some(entry.to_owned()))
}

/// Compile a project entry with the same dependency resolution as the CLI.
pub fn compile_project(
    sources: &mut SourceMap,
    manifest: &Path,
    entry: Option<&str>,
    std_root: Option<&Path>,
) -> Result<CompiledProgram, Vec<Diagnostic>> {
    let selection = Selection {
        manifest: Some(manifest.to_owned()),
        entry: entry.map(str::to_owned),
        std_root: std_root.map(Path::to_owned),
        ..Default::default()
    };
    compile_selection(sources, selection, None)
}

fn compile_selection(
    sources: &mut SourceMap,
    selection: Selection,
    file: Option<std::path::PathBuf>,
) -> Result<CompiledProgram, Vec<Diagnostic>> {
    let input = selection.resolve(file).map_err(selection_error)?;
    compile_path(
        sources,
        &input.source,
        &mut Session::new(input.packages, &Default::default()),
    )
    .map_err(CompileFailure::into_diagnostics)
}

/// A proof's explicit source selection can refer to an embedded SDK
/// fixture. Load that root from the same bundle as its imports.
pub(crate) fn compile_proof_file(
    sources: &mut SourceMap,
    path: &Path,
    sdk: &Sdk,
) -> Result<CompiledProgram, Vec<Diagnostic>> {
    if sdk.bundled(path).is_none() {
        let packages = Packages::for_module(path, sdk.clone()).map_err(selection_error)?;
        return compile_path(
            sources,
            path,
            &mut Session::new(packages, &Default::default()),
        )
        .map_err(CompileFailure::into_diagnostics);
    }
    let path = sdk
        .module_path(path)
        .map_err(|e| selection_error(format!("{}: {e}", path.display())))?;
    let input = Selection {
        std_root: sdk.explicit_root().map(Path::to_owned),
        ..Default::default()
    }
    .resolve(Some(path.clone()))
    .map_err(selection_error)?;
    let text = sdk
        .text(&path)
        .map_err(|e| selection_error(format!("{}: {e}", path.display())))?;
    let file = modules::load_module(sources, &path, Some(&text)).map_err(|error| vec![error])?;
    compile_loaded(
        sources,
        file,
        &path,
        &mut Session::new(input.packages, &Default::default()),
    )
    .map_err(CompileFailure::into_diagnostics)
}

fn selection_error(message: String) -> Vec<Diagnostic> {
    vec![Diagnostic::new(
        DiagnosticCode::Internal(InternalCode::Io),
        message,
        Span::synthetic(),
    )]
}

/// Run the pipeline while retaining the structured stage and finalization
/// status used for driver and dump classification.
pub(crate) fn compile_source_detailed(
    name: &str,
    text: &str,
) -> Result<CompiledProgram, CompileFailure> {
    let mut sources = SourceMap::new();
    let file = match sources.add_file(name, text) {
        Ok(file) => file,
        Err(error) => {
            return Err(CompileFailure::new(
                CompileStage::Source,
                vec![Diagnostic::new(
                    source_error_code(&error),
                    error.to_string(),
                    Span::synthetic(),
                )],
            ))
        }
    };

    let path = Path::new(name);
    let packages = Selection::default()
        .resolve(Some(path.to_owned()))
        .map_err(|message| CompileFailure::new(CompileStage::Source, selection_error(message)))?
        .packages;
    compile_loaded(
        &mut sources,
        file,
        path,
        &mut Session::new(packages, &Default::default()),
    )
    .map_err(|mut failure| {
        // The string entry point drops its source map on failure. Resolve
        // generated positions while their snapshots are still available.
        for diagnostic in &mut failure.diagnostics {
            if let std::borrow::Cow::Owned(resolved) = diagnostic.resolve_origins(&sources) {
                *diagnostic = resolved;
            }
        }
        failure
    })
}

fn compile_loaded(
    sources: &mut SourceMap,
    file: FileId,
    path: &std::path::Path,
    session: &mut Session<'_>,
) -> Result<CompiledProgram, CompileFailure> {
    // Package activation is local to each compilation root.
    let mut packages = session.root_packages(file);
    let mut frontend = Frontend::new(sources);
    let input = modules::load(
        frontend.sources,
        file,
        path,
        session,
        &frontend.prelude,
        &mut packages,
        &mut frontend.diagnostics,
    )
    .map_err(|failure| frontend.diagnostics.stop(failure))?;
    let sdk = packages.sdk.clone();
    let package_inputs = packages.into_build_inputs(&input.owners);
    let navigation = session.target_report().map(|report| &mut report.interfaces);
    compile_unit(frontend, input, sdk, package_inputs, navigation, None)
}

/// Run a second, isolated instantiation of the same source for a proof.
/// Proof-only instantiations must not add any executable call targets.
pub(crate) fn proof_instance(
    program: &CompiledProgram,
    plan: &mut ProofPlan,
) -> Result<CompiledProgram, Vec<Diagnostic>> {
    let (file, owners) = program
        .proof_source
        .as_deref()
        .expect("proofs retain their source");
    let input = modules::Loaded {
        file: file.clone(),
        uses_interfaces: true,
        owners: owners.clone(),
        prefixes: program.module_prefixes.clone(),
        proof_names: Default::default(),
        proof_defaults: vec![],
        proof_modules: Default::default(),
    };
    let mut sources = program.sources.clone();
    let mut proof = compile_unit(
        Frontend::new(&mut sources),
        input,
        program.sdk.clone(),
        program.package_inputs.clone(),
        None,
        Some(plan),
    )
    .map_err(CompileFailure::into_diagnostics)?;
    normalize_calls(&mut proof)?;
    Ok(proof)
}

struct Frontend<'a> {
    sources: &'a mut SourceMap,
    types: TypeInterner,
    prelude: crate::types::prelude::Prelude,
    diagnostics: FrontendDiagnostics,
}

impl<'a> Frontend<'a> {
    fn new(sources: &'a mut SourceMap) -> Self {
        let mut types = TypeInterner::new();
        let prelude = crate::types::prelude::Prelude::new(&mut types);
        Self {
            sources,
            types,
            prelude,
            diagnostics: FrontendDiagnostics::default(),
        }
    }
}

fn compile_unit(
    frontend: Frontend<'_>,
    input: modules::Loaded,
    sdk: Sdk,
    package_inputs: PackageInputs,
    navigation: Option<&mut interfaces::Navigation>,
    proof: Option<&mut ProofPlan>,
) -> Result<CompiledProgram, CompileFailure> {
    let Frontend {
        sources,
        mut types,
        prelude,
        mut diagnostics,
    } = frontend;
    let modules::Loaded {
        file: parsed,
        proof_modules,
        proof_names,
        proof_defaults,
        uses_interfaces,
        owners,
        prefixes,
    } = input;
    let file = parsed.span.file;
    let entry_modules = prefixes
        .keys()
        .copied()
        .filter(|id| owners.same_package(file, *id))
        .collect();
    // Interface elaboration can clone a body under several internal symbols.
    // All clones retain the declaration span. Record the written identifier
    // before elaboration also adds witnesses and dispatch helpers.
    let declarations: BTreeMap<_, _> = parsed
        .items
        .iter()
        .filter_map(|item| {
            use crate::frontend::ast::ItemKind;
            match &item.kind {
                ItemKind::Fn(f) => Some((f.span, f.name_span)),
                ItemKind::Gen(g) => Some((g.span, g.name_span)),
                ItemKind::Impl(i) => {
                    Some((i.function.span, i.interface.segments.last()?.name_span))
                }
                _ => None,
            }
        })
        .collect();
    let proof_source = proof_modules
        .values()
        .any(|module| !module.proofs.is_empty())
        .then(|| {
            let mut source = parsed.clone();
            source.items.extend(proof_defaults);
            Box::new((source, owners.clone()))
        });
    let (parsed, interface_arguments) = if uses_interfaces {
        interfaces::elaborate(parsed, owners, navigation, proof)
            .map_err(|errors| diagnostics.stop(CompileFailure::new(CompileStage::Check, errors)))?
    } else {
        (parsed, Default::default())
    };
    let collected = Definitions::collect_with_prelude(&parsed, Some(sources), &mut types, &prelude);
    let mut definitions = collected.definitions;
    let mut declaration_diagnostics = collected.diagnostics;
    declaration_diagnostics.extend(interface_arguments.check(&definitions, &mut types));
    let valid_declarations = declaration_diagnostics.is_empty();
    diagnostics.record(CompileStage::Collect, declaration_diagnostics);

    let checks = crate::frontend::check::check_bodies(&parsed, &definitions);
    diagnostics.record(CompileStage::Check, checks.diagnostics);
    if let Some(stage) = diagnostics.first {
        // Inference needs complete signatures. Never finalize a partial draft.
        if valid_declarations && diagnostics.errors.iter().all(has_source_code) {
            diagnostics
                .errors
                .extend(crate::mir::lower::diagnose_bodies(
                    &parsed,
                    &definitions,
                    &mut types,
                    &checks.failed,
                ));
        }
        return Err(CompileFailure::new(stage, diagnostics.errors));
    }

    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let lowered = lower_program(
        &parsed,
        &mut definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );

    // Lowering diagnostics mean the draft MIR is knowingly incomplete or
    // invalid. Stop before finalization, verification, or analysis so source
    // rejection is never reported as an internal MIR defect.
    if !lowered.diagnostics.is_empty() {
        return Err(CompileFailure::new(
            CompileStage::Lower,
            lowered.diagnostics,
        ));
    }

    let body_of = lowered.program.body_of.clone();
    let finalized = finalize_program(lowered.program, &mut types, &definitions);
    let FinalizeOutput {
        bodies,
        signatures: finalized_signatures,
        constants: finalized_constants,
        frame_layouts,
        cleanup_sets,
        diagnostics: finalize_diagnostics,
        diagnostic_origins,
        recovery,
        verification,
    } = finalized;

    // Recovery records are structural, not prose- or span-based. A recovery
    // placeholder is redundant only when finalization also produced a real
    // source or internal finding; otherwise it is the failure itself.
    let has_nonrecovery = diagnostic_origins
        .iter()
        .any(|origin| *origin != DiagnosticOrigin::Recovery);
    let final_diagnostics: Vec<Diagnostic> = finalize_diagnostics
        .into_iter()
        .zip(diagnostic_origins)
        .filter_map(|(diagnostic, origin)| {
            if origin == DiagnosticOrigin::Recovery && has_nonrecovery {
                None
            } else {
                Some(diagnostic)
            }
        })
        .collect();

    if !final_diagnostics.is_empty() {
        return Err(CompileFailure::finalization(
            final_diagnostics,
            verification,
            recovery,
        ));
    }

    crate::analysis::prepare::intern_field_types(&mut types, &definitions);
    let mut def_name = BTreeMap::new();
    let mut function_names = BTreeMap::new();
    for value in definitions.values() {
        if let Some(name) = definitions.symbol_name(value.name) {
            def_name.insert(value.def_id, name.to_owned());
        }
        if let (Some(&body), Some(&span)) =
            (body_of.get(&value.def_id), declarations.get(&value.span))
        {
            function_names.insert(body, span);
        }
    }

    Ok(CompiledProgram {
        package_inputs,
        sdk,
        sources: sources.clone(),
        definitions,
        types,
        constants: finalized_constants,
        signatures: finalized_signatures,
        bodies,
        frame_layouts,
        cleanup_sets,
        body_of,
        def_name,
        module_prefixes: prefixes,
        entry_modules,
        proof_modules,
        proof_names,
        proof_source,
        function_names,
        file,
    })
}

/// Find and analyze `main`, which must have signature `fn main() -> void`.
pub fn analyze_main(
    program: &CompiledProgram,
    limits: &AnalysisLimits,
) -> Result<AnalysisReport, Vec<Diagnostic>> {
    analyze_root(program, limits, Root::Target)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Root {
    Target,
    Expansion,
}

fn analyze_root(
    program: &CompiledProgram,
    limits: &AnalysisLimits,
    execution: Root,
) -> Result<AnalysisReport, Vec<Diagnostic>> {
    let entry = match execution {
        Root::Target => "main",
        Root::Expansion => "<__invoke>",
    };
    let Some(value) = program.entry_value(entry) else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::MissingMain),
            "no `main` value is declared",
            Span::empty(program.file, 0),
        )]);
    };
    if !value.generics.is_empty() {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "`main` must not be generic",
            value.span,
        )
        .with_note(
            "the executable workflow requires `fn main() -> void` with no type parameters",
        )]);
    }
    let Some(body_id) = program.body_of.get(&value.def_id).copied() else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            "`main` has no executable body",
            value.span,
        )]);
    };
    let Some(body) = program.bodies.iter().find(|body| body.id == body_id) else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            "`main` body is missing from the finalized program",
            value.span,
        )]);
    };
    let Some(signature) = program.signatures.get(body.signature) else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            "`main` has no declared signature",
            value.span,
        )]);
    };
    let valid = body.kind == BodyKind::Function
        && signature.parameters.is_empty()
        && signature.yielded.is_none()
        && matches!(program.types.get(signature.result), Some(TypeKind::Void));
    if !valid {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "`main` must have signature `fn main() -> void`",
            value.span,
        )
        .with_note(
            "the executable workflow only accepts a parameterless void main",
        )]);
    }

    analyze_entry(program, limits, execution, body_id, value.span)
}

/// Analyze a function with initialized arguments and separate referents for
/// reference parameters. The caller must supply disjoint exclusive inputs.
/// The selected definition is the root, so callers cannot specialize a branch.
/// This does not grant permission to run or link an unchecked `main`.
pub fn analyze_function(
    program: &CompiledProgram,
    function: DefId,
    limits: &AnalysisLimits,
) -> Result<AnalysisReport, Vec<Diagnostic>> {
    let Some(value) = program.definitions.values().find(|v| v.def_id == function) else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::UnknownName),
            "unknown function",
            Span::empty(program.file, 0),
        )]);
    };
    let reject = |message| {
        vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            message,
            value.span,
        )]
    };
    let id = *program
        .body_of
        .get(&function)
        .ok_or_else(|| reject("expected a function body"))?;
    if value.foreign.is_some() {
        return Err(reject(
            "a foreign model cannot serve as a function implementation",
        ));
    }
    if !value.generics.is_empty() || value.yielded.is_some() {
        return Err(reject("expected a non-generic function"));
    }
    if !value.params.iter().all(|param| {
        matches!(
            program.types.get(param.ty),
            Some(
                TypeKind::Bool
                    | TypeKind::Integer(_)
                    | TypeKind::Float(_)
                    | TypeKind::Void
                    | TypeKind::Tuple(_)
                    | TypeKind::InlineArray { .. }
                    | TypeKind::Nominal { .. }
                    | TypeKind::Reference { .. }
            )
        )
    }) {
        return Err(reject(
            "an independent analysis root requires values or references",
        ));
    }
    analyze_entry(program, limits, Root::Target, id, value.span)
}

fn analyze_entry(
    program: &CompiledProgram,
    limits: &AnalysisLimits,
    execution: Root,
    body_id: BodyId,
    entry_span: Span,
) -> Result<AnalysisReport, Vec<Diagnostic>> {
    let specializations = check_specializations(
        program,
        body_id,
        SpecializationLimits::from_analysis(limits),
    )?;
    let mut prepared = prepare_program(program, &specializations)?;
    let bodies: BTreeMap<BodyId, TypedBody> = program
        .bodies
        .iter()
        .map(|body| (body.id, body.clone()))
        .collect();
    let mut types = program.types.clone();
    let solve = |prepared: &mut PreparedBodyShapeTable, types: &mut TypeInterner| {
        analyze_program_with_constants(
            body_id,
            &bodies,
            prepared,
            types,
            &program.definitions,
            &program.constants,
            limits,
        )
    };
    let mut result = solve(&mut prepared, &mut types);
    if matches!(
        result,
        Err(AnalysisFailure::Preparation {
            error: PrepareError::UnresolvedCapture,
            ..
        })
    ) {
        // A layout hint could not be proved for this instantiation. Discard
        // the entire tentative analysis and retry with open type parameters.
        prepared = prepare_layouts(program, &specializations, false)?;
        types = program.types.clone();
        result = solve(&mut prepared, &mut types);
    }
    let analysis = match result {
        Ok(analysis) => analysis,
        Err(AnalysisFailure::Unsupported(unsupported)) => {
            let span = bodies
                .get(&unsupported.body)
                .and_then(|owner| owner.source_span(unsupported.point))
                .unwrap_or(entry_span);
            use crate::analysis::UnsupportedFeature;
            let message = match unsupported.feature {
                UnsupportedFeature::UnknownCallable => {
                    "the checker cannot determine which function this value calls".to_owned()
                }
                UnsupportedFeature::Callable => {
                    "the checker cannot analyze this callable value".to_owned()
                }
                UnsupportedFeature::Call => "the checker cannot analyze this call".to_owned(),
                feature => format!("the checker cannot analyze this operation ({feature})"),
            };
            return Err(vec![Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::NotImplemented),
                message,
                span,
            )]);
        }
        Err(AnalysisFailure::Preparation { body, error }) => {
            let span = bodies
                .get(&body)
                .and_then(|owner| owner.source_span(ProgramPoint::new(owner.entry, 0)))
                .unwrap_or(entry_span);
            return Err(vec![Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                error.to_string(),
                span,
            )]);
        }
        Err(AnalysisFailure::Incomplete(incomplete)) => {
            return Err(vec![Diagnostic::new(
                DiagnosticCode::ResourceLimit(resource_limit_code(incomplete.kind)),
                format!(
                    "analysis incomplete: {} limit {}",
                    incomplete.kind, incomplete.counts
                ),
                incomplete
                    .body
                    .and_then(|id| bodies.get(&id))
                    .and_then(|body| body.source_span(incomplete.point?))
                    .unwrap_or(entry_span),
            )])
        }
        Err(AnalysisFailure::Internal(error)) => {
            return Err(vec![Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                error.to_string(),
                entry_span,
            )])
        }
    };

    let Some(root) = analysis.roots.first().copied() else {
        return Err(vec![Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::InvariantViolation),
            "program analysis produced no root context",
            entry_span,
        )]);
    };
    if analysis.bad {
        let mut failures = BTreeMap::new();
        let mut witnesses = BTreeMap::new();
        for (_, data) in analysis.contexts.iter() {
            let owner = bodies.get(&data.key().body);
            for (point, reason) in &data.bad_reasons {
                let span = owner
                    .and_then(|body| body.source_span(*point))
                    .unwrap_or(entry_span);
                let capture = owner.and_then(|body| {
                    let source = match body.operation_at(*point)?.kind {
                        crate::mir::OperationKind::Copy { source, .. }
                        | crate::mir::OperationKind::Move { source, .. }
                        | crate::mir::OperationKind::Borrow { source, .. } => source,
                        _ => return None,
                    };
                    prepared.get(body.id)?.shape.capture_field_slot(source)
                });
                if capture.is_some_and(|slot| {
                    data.key().entry.iter().any(|(_, base)| {
                        base.must().is_some_and(|must| {
                            must.contains(&crate::analysis::MustFact::vacant(slot))
                                || must.contains(&crate::analysis::MustFact::field_vacant(slot))
                        })
                    })
                }) {
                    let mut reported_call = false;
                    for id in &data.waiters {
                        let Some(waiter) = analysis.waiters.get(*id) else {
                            continue;
                        };
                        let caller = analysis
                            .contexts
                            .get(waiter.caller)
                            .and_then(|caller| bodies.get(&caller.key().body));
                        if let Some(call) =
                            caller.and_then(|body| body.source_span(waiter.call_point))
                        {
                            reported_call = true;
                            failures
                                .entry((
                                    call,
                                    CapabilityCode::ConsumedCapture,
                                    "this call requires a capture that has already been consumed",
                                    Some("a closure that moves out a capture must restore it before another call"),
                                ))
                                .or_insert_with(BTreeSet::new)
                                .insert((span, "the closure uses the capture here"));
                        }
                    }
                    if reported_call {
                        continue;
                    }
                }
                if let Some(body) = owner {
                    witnesses.entry((span, reason.code)).or_insert((
                        body,
                        *point,
                        reason.origin.map(|(site, _)| site),
                    ));
                }
                failures
                    .entry((span, reason.code, reason.message.as_str(), reason.note))
                    .or_insert_with(BTreeSet::new)
                    .extend(reason.origin);
            }
        }
        if failures.is_empty() {
            // Propagated failures normally have a local cause in another
            // context. Keep the call site if only propagation evidence exists.
            let site = analysis.contexts.iter().find_map(|(_, data)| {
                let body = bodies.get(&data.key().body)?;
                data.bad_points
                    .iter()
                    .find_map(|&point| body.source_span(point))
            });
            let diagnostic = Diagnostic::new(
                DiagnosticCode::Capability(CapabilityCode::InvalidTransfer),
                "cannot verify that the called function preserves ownership and outstanding borrows",
                site.unwrap_or(entry_span),
            )
            .with_note(
                "check that borrowed values remain initialized on return and that references do not outlive their owners",
            );
            return Err(vec![diagnostic]);
        }
        return Err(failures
            .into_iter()
            .map(|((span, code, message, note), origins)| {
                let mut diagnostic =
                    Diagnostic::new(DiagnosticCode::Capability(code), message, span);
                for (origin, label) in origins {
                    if origin != span && !origin.is_synthetic() {
                        diagnostic = diagnostic.with_related(origin, label);
                    }
                }
                if let Some(note) = note {
                    diagnostic = diagnostic.with_note(note);
                }
                if let Some((body, point, origin)) = witnesses.remove(&(span, code)) {
                    if let Some(note) = crate::mir::symbolic::counterexample(
                        body,
                        &types,
                        &program.constants,
                        &program.cleanup_sets,
                        &program.sources,
                        point,
                        (code, origin),
                    ) {
                        diagnostic = diagnostic.with_note(note);
                    }
                }
                diagnostic
            })
            .collect());
    }

    if execution == Root::Target {
        if let Some((body, point)) = analysis.host_call(&prepared) {
            let span = bodies
                .get(&body)
                .and_then(|b| b.source_span(point))
                .unwrap_or(entry_span);
            return Err(vec![Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                "compiler host services are only available during source expansion",
                span,
            )]);
        }
    }
    Ok(AnalysisReport {
        root,
        analysis,
        bodies_prepared: prepared,
    })
}

/// Run finite specialization and inline-layout regularity preparation.
///
/// This is the driver mapping point for [`PreparationError`]. An expanding
/// specialization cycle or an inline recursive layout is a source rejection
/// (`Type` diagnostic, exit 1). A preparation budget failure is a resource
/// limit (`R001`, exit 2). Neither is ever an internal defect.
pub fn check_specializations(
    program: &CompiledProgram,
    root: BodyId,
    limits: SpecializationLimits,
) -> Result<SpecializationTable, Vec<Diagnostic>> {
    check_specializations_for_roots(program, &[root], limits)
}

pub(crate) fn check_specializations_for_roots(
    program: &CompiledProgram,
    roots: &[BodyId],
    limits: SpecializationLimits,
) -> Result<SpecializationTable, Vec<Diagnostic>> {
    let destructors = program
        .definitions
        .destructors()
        .map(|(ty, def)| (ty, program.body_of[&def]))
        .collect();
    prepare_with_destructors(
        &program.bodies,
        &program.signatures,
        &program.types,
        &program.definitions,
        roots,
        limits,
        &destructors,
    )
    .map_err(|error| preparation_diagnostics(program, error))
}

fn body_label(program: &CompiledProgram, body: BodyId) -> String {
    program
        .body_of
        .iter()
        .find(|(_, candidate)| **candidate == body)
        .and_then(|(definition, _)| program.def_name.get(definition))
        .map(|name| format!("function `{name}`"))
        .unwrap_or_else(|| "an unnamed function".to_owned())
}

fn normalize_inference_resource_limits(diagnostics: &mut [Diagnostic]) {
    for diagnostic in diagnostics {
        let inference_limit = matches!(diagnostic.code, DiagnosticCode::Type(TypeCode::Mismatch))
            && diagnostic
                .message
                .starts_with("type inference exceeded the ")
            && diagnostic
                .notes
                .iter()
                .any(|note| note.starts_with("reason: "))
            && diagnostic
                .notes
                .iter()
                .any(|note| note.starts_with("constraints: "))
            && diagnostic
                .notes
                .iter()
                .any(|note| note.starts_with("iterations: "));
        if inference_limit {
            diagnostic.code = DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation);
        }
    }
}

fn preparation_diagnostics(program: &CompiledProgram, error: PreparationError) -> Vec<Diagnostic> {
    match error {
        PreparationError::InlineLayoutRecursion {
            definition: _,
            name,
            span,
            path,
            expanding,
        } => {
            let message = if expanding {
                format!(
                    "inline layout expansion is not finite: type `{name}` recursively changes its \
                     inline constructor arguments without indirection"
                )
            } else {
                format!(
                    "inline layout recursion: type `{name}` contains itself without an indirection"
                )
            };
            vec![
                Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
                    .with_note(
                        "a recursive nominal type must store the recursive occurrence behind Box, \
                     Array, a reference, or another indirection",
                    )
                    .with_note(format!(
                        "the recursive type is on an inline expansion path of {} definition(s)",
                        path.len()
                    )),
            ]
        }
        PreparationError::Specialization(SpecializationError::ExpandingCycle {
            body,
            callee,
            call_site: _,
            span,
        }) => vec![Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "specialization is not finite: a recursive call grows a type constructor around an \
             argument",
            span,
        )
        .with_note(format!(
            "the expanding call is in {}; it reaches {} at the reported source location",
            body_label(program, body),
            body_label(program, callee)
        ))
        .with_note(
            "unchanged arguments, finite permutations, and finite closed substitutions are \
             admitted; use an opaque indirection such as Box where appropriate",
        )],
        PreparationError::Specialization(SpecializationError::ResourceLimit {
            observed,
            limit,
            body,
            call_site,
            span,
        }) => {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                format!("specialization preparation exceeded its work budget ({observed}/{limit})"),
                span,
            )
            .with_note("this is an incomplete preparation result, not a proof of nonregularity");
            if let Some(body) = body {
                diagnostic =
                    diagnostic.with_note(format!("active function: {}", body_label(program, body)));
            }
            if call_site.is_some() {
                diagnostic =
                    diagnostic.with_note("the active call is at the reported source location");
            }
            vec![diagnostic]
        }
    }
}

pub(crate) fn prepare_program(
    program: &CompiledProgram,
    specializations: &SpecializationTable,
) -> Result<PreparedBodyShapeTable, Vec<Diagnostic>> {
    prepare_layouts(program, specializations, true)
}

fn prepare_layouts(
    program: &CompiledProgram,
    specializations: &SpecializationTable,
    narrow: bool,
) -> Result<PreparedBodyShapeTable, Vec<Diagnostic>> {
    let mut allocator = RoleAllocator::new();
    let mut prepared = PreparedBodyShapeTable::new();
    for (id, binding, declaration) in program.foreign_functions() {
        if declaration
            .params
            .iter()
            .any(|param| crate::types::as_callable(&program.types, param.ty).is_some())
        {
            prepared.foreign_callbacks.insert(id);
        }
        if !binding.no_park {
            prepared.opaque_may_park.insert(id);
        }
    }
    let bodies: BTreeMap<BodyId, &TypedBody> =
        program.bodies.iter().map(|body| (body.id, body)).collect();
    let proofs = crate::mir::symbolic::ProofSession::default();
    let cleanup = program
        .definitions
        .destructors()
        .map(|(_, def)| program.body_of[&def]);
    let closures = reachable_closures(
        &bodies,
        &program.types,
        &program.definitions,
        narrow,
        specializations.iter().map(|(id, _)| id).chain(cleanup),
    );
    // Keep a layout for every imported body. Only run optional index
    // queries for reachable specializations. A foreign callback can enter
    // a body outside the ordinary call graph, so include all bodies then.
    let has_callbacks = prepared
        .foreign_callbacks
        .iter()
        .any(|&id| specializations.states(id).is_some());
    for body in bodies.into_values() {
        let refine = has_callbacks || specializations.states(body.id).is_some();
        match prepare_body_layout(
            body,
            &program.types,
            &program.definitions,
            Some(&program.constants),
            &mut allocator,
            refine.then_some(&proofs),
            closures.clone(),
        ) {
            Ok(shape) => {
                prepared.insert(shape);
            }
            Err(error) => {
                let (code, message) = match error {
                    PrepareError::IdOverflow { .. }
                    | PrepareError::InlineArrayTooLarge { .. }
                    | PrepareError::UnresolvedCapture
                    | PrepareError::EnvironmentTooLarge => (
                        DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                        error.to_string(),
                    ),
                    PrepareError::MissingReturnLocal { .. }
                    | PrepareError::UnknownPlace { .. }
                    | PrepareError::UnknownLocal { .. }
                    | PrepareError::GenericArityMismatch { .. }
                    | PrepareError::MissingBody { .. } => (
                        DiagnosticCode::Internal(InternalCode::InvariantViolation),
                        "cannot prepare malformed finalized MIR".to_owned(),
                    ),
                };
                return Err(vec![Diagnostic::new(
                    code,
                    message,
                    body.source_span(ProgramPoint::new(body.entry, 0))
                        .unwrap_or(Span::synthetic()),
                )]);
            }
        }
    }
    prepared.set_cleanup_sets(build_cleanup_sets(
        program.bodies.iter(),
        &program.frame_layouts,
    ));
    let mut hook_roles = allocator.begin_body();
    for (ty, definition) in program.definitions.destructors() {
        let loan = hook_roles.alloc_loan_role().map_err(|error| {
            vec![Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                error.to_string(),
                Span::synthetic(),
            )]
        })?;
        prepared
            .destructors
            .insert(ty, (program.body_of[&definition], loan));
    }
    // Reserve new activation layouts after the destructor grants. Keep
    // the literal pool shared across every layout of the same body.
    hook_roles.finish();
    prepared.field_allocator = allocator;
    Ok(prepared)
}

fn resource_limit_code(kind: LimitKind) -> ResourceLimitCode {
    match kind {
        LimitKind::PartitionEntries => ResourceLimitCode::Partition,
        LimitKind::Facts
        | LimitKind::FactVisits
        | LimitKind::WorkItems
        | LimitKind::Contexts
        | LimitKind::Waiters => ResourceLimitCode::Context,
    }
}

/// Freeze a successful `main` analysis into a checked result.
pub fn check_main(
    program: CompiledProgram,
    limits: &AnalysisLimits,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    check_root(program, limits, Root::Target)
}

fn check_root(
    mut program: CompiledProgram,
    limits: &AnalysisLimits,
    execution: Root,
) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let report = check_in_place(&mut program, limits, execution)?;
    let proved_assertions = crate::lean::verify(&mut program, &report)?;
    Ok(CheckedProgram(CheckedData {
        program,
        report,
        proved_assertions,
    }))
}

/// Keep the typed program available even when ownership checking fails.
fn check_in_place(
    program: &mut CompiledProgram,
    limits: &AnalysisLimits,
    execution: Root,
) -> Result<AnalysisReport, Vec<Diagnostic>> {
    normalize_calls(program)?;
    analyze_root(program, limits, execution)
}

pub(crate) fn normalize_calls(program: &mut CompiledProgram) -> Result<(), Vec<Diagnostic>> {
    if crate::mir::call_results::has_projected_calls(&program.bodies) {
        let issues = crate::mir::VerifyContext::new(&program.signatures)
            .with_types(&program.types)
            .with_definitions(&program.definitions)
            .with_constants(&program.constants)
            .with_frames(&program.frame_layouts)
            .with_cleanup_sets(&program.cleanup_sets)
            .verify_bodies(&program.bodies);
        if !issues.is_empty() {
            return Err(issues);
        }
        crate::mir::call_results::expand_projected_calls(
            &mut program.bodies,
            &program.definitions,
            &mut program.types,
            &program.signatures,
            &mut program.frame_layouts,
            &mut program.cleanup_sets,
            &program.constants,
        )?;
    }
    Ok(())
}

/// Build the concrete runtime program for a compiled source program.
///
/// This is the same assembly used by [`execute_checked`]; direct interpreter
/// tests use it to execute a `main` body without running the abstract
/// capability analysis.
pub fn build_runtime_program(program: &CompiledProgram) -> RuntimeProgram {
    let layouts = build_layouts(&program.definitions, &program.types);
    let types = program.types.clone();
    let intrinsics = intrinsic_registry(&program.definitions);
    let prelude = runtime_prelude_with_types(&program.definitions, Some(&types));
    let mut runtime = RuntimeProgram::new(
        program.signatures.clone(),
        program.constants.clone(),
        types,
        layouts,
        program.bodies.iter().cloned(),
    )
    .with_intrinsics(intrinsics)
    .with_foreign_bodies(program.foreign_functions().map(|(id, _, _)| id))
    .with_prelude(prelude)
    .with_frame_layouts(program.frame_layouts.clone())
    .with_cleanup_sets(program.cleanup_sets.clone());
    for (definition, function) in program.definitions.destructors() {
        let variants = program
            .definitions
            .type_def(definition)
            .and_then(|ty| ty.variants())
            .into_iter()
            .flatten()
            .map(|v| v.id);
        runtime.register_destructor(definition, program.body_of[&function], variants);
    }
    runtime
}

/// Execute the checked `main` with the concrete interpreter.
pub fn execute_checked(checked: &CheckedProgram, limits: ExecutionLimits) -> ExecutionOutcome {
    execute_checked_with_inputs(checked, limits, &Default::default())
}

/// Execute checked MIR using the supplied C shims and package link inputs.
pub fn execute_checked_with_inputs(
    checked: &CheckedProgram,
    limits: ExecutionLimits,
    inputs: &crate::native::LinkInputs,
) -> ExecutionOutcome {
    execute_checked_with_location(
        checked,
        limits,
        inputs,
        Execution::Run {
            args: &[],
            capture_output: true,
            checks: true,
        },
    )
    .0
}

/// Observe checked execution before each instruction and once with the final outcome.
/// The observer has read-only access to the machine, including its execution trace.
pub fn execute_checked_with_observer(
    checked: &CheckedProgram,
    limits: ExecutionLimits,
    mut observer: impl FnMut(&Machine<'_>, Option<&ExecutionOutcome>),
) -> ExecutionOutcome {
    execute_checked_with_location(
        checked,
        limits,
        &Default::default(),
        Execution::Observe(&mut observer),
    )
    .0
}

type ExecutionObserver<'a> = dyn FnMut(&Machine<'_>, Option<&ExecutionOutcome>) + 'a;

enum Execution<'a> {
    Run {
        args: &'a [OsString],
        capture_output: bool,
        checks: bool,
    },
    Expand {
        services: &'a mut dyn crate::runtime::HostServices,
        deadline: std::time::Instant,
        checks: bool,
        #[cfg(unix)]
        host: crate::runtime::host::Access<'a>,
    },
    Observe(&'a mut ExecutionObserver<'a>),
}

fn execute_checked_with_location(
    checked: &CheckedProgram,
    limits: ExecutionLimits,
    inputs: &crate::native::LinkInputs,
    execution: Execution<'_>,
) -> (ExecutionOutcome, Span) {
    let Some(root_body) = checked
        .report
        .analysis
        .contexts
        .get(checked.report.root)
        .map(|context| context.key().body)
    else {
        return (
            ExecutionOutcome::RuntimeError {
                error: RuntimeError::new(
                    RuntimeErrorKind::InvalidIdentity,
                    "internal invariant: checked analysis has no root context body",
                ),
                trace: TraceId::from_u64(0),
                output: Vec::new(),
            },
            Span::synthetic(),
        );
    };
    let runtime = build_runtime_program(&checked.program);
    let mut observer = None;
    let mut deadline = None;
    let mut capture_output = true;
    #[cfg(unix)]
    let host_access = match &execution {
        Execution::Expand { host, .. } => *host,
        Execution::Run { args, .. } => crate::runtime::host::Access::Inherit(args),
        Execution::Observe(_) => crate::runtime::host::Access::Inherit(&[]),
    };
    let mut machine = match execution {
        Execution::Run {
            capture_output: capture,
            checks,
            ..
        } => {
            capture_output = capture;
            Machine::for_checked_program(&runtime, limits, checks)
        }
        Execution::Expand {
            services,
            deadline: end,
            checks,
            ..
        } => {
            deadline = Some(end);
            let mut machine = Machine::for_checked_program(&runtime, limits, checks);
            machine.storage.max_retained_cells = expansion::MAX_RETAINED_CELLS;
            machine.attach_services(services);
            machine.set_deadline(end);
            machine
        }
        Execution::Observe(observe) => {
            observer = Some(observe);
            Machine::new(&runtime, limits)
        }
    };
    let host_error = |message: String| ExecutionOutcome::RuntimeError {
        error: RuntimeError::new(RuntimeErrorKind::ForeignHost, message),
        trace: TraceId::from_u64(0),
        output: Vec::new(),
    };
    #[cfg(unix)]
    match crate::runtime::host::Host::open_until(
        checked,
        inputs,
        capture_output,
        deadline,
        host_access,
    ) {
        Ok(Some(host)) => machine.attach_host(host),
        Ok(None) => {}
        Err(message) => return (host_error(message), Span::synthetic()),
    }
    let mut outcome = match observer.as_mut() {
        Some(observe) => machine.execute_with_boundary(root_body, |machine| observe(machine, None)),
        None => machine.execute(root_body),
    };
    #[cfg(unix)]
    match machine.finish_host(matches!(outcome, ExecutionOutcome::Returned { .. })) {
        Ok(Some(bytes)) => match &mut outcome {
            ExecutionOutcome::Returned { output, .. }
            | ExecutionOutcome::Aborted { output, .. }
            | ExecutionOutcome::Unsupported { output, .. }
            | ExecutionOutcome::Incomplete { output, .. }
            | ExecutionOutcome::Stalled { output, .. }
            | ExecutionOutcome::RuntimeError { output, .. }
            | ExecutionOutcome::ResourceViolation { output, .. } => *output = bytes,
        },
        Ok(None) => {}
        Err(e) => outcome = host_error(e.to_string()),
    }
    if let Some(observe) = observer {
        observe(&machine, Some(&outcome));
    }
    let span = machine
        .activations()
        .last()
        .and_then(|activation| runtime.body(activation.body)?.source_span(activation.point))
        .unwrap_or(Span::synthetic());
    (outcome, span)
}

/// Build the deterministic runtime intrinsic registry from collected
/// definitions.
///
/// Every registered prelude intrinsic contributes exactly one
/// [`IntrinsicId`] to [`IntrinsicKind`] entry. Runtime dispatch therefore uses
/// the same registry that analysis consults instead of inspecting call-site
/// types or destination shapes.
pub fn intrinsic_registry(definitions: &Definitions) -> BTreeMap<IntrinsicId, IntrinsicKind> {
    definitions
        .intrinsics()
        .iter()
        .map(|intrinsic| (intrinsic.id, intrinsic.intrinsic_kind))
        .collect()
}

/// Build the deterministic runtime prelude metadata from collected
/// definitions.
///
/// The concrete runtime needs the exact prelude variant identities to form
/// fallible intrinsic values. They are resolved from the installed prelude
/// definitions rather than hard-coded, and remain absent when a type or
/// variant is not declared.
pub fn runtime_prelude(definitions: &Definitions) -> RuntimePrelude {
    runtime_prelude_with_types(definitions, None)
}

fn runtime_prelude_with_types(
    definitions: &Definitions,
    types: Option<&TypeInterner>,
) -> RuntimePrelude {
    let mut prelude = RuntimePrelude {
        parse_i64: parse_i64_layout(definitions),
        option: option_layout(definitions),
        result: result_layout(definitions),
        ..RuntimePrelude::default()
    };
    if let Some(ids) = definitions.prelude_type_ids() {
        if definitions.type_def(ids.option).is_some() {
            prelude.option_definition = Some(ids.option);
        }
        if definitions.type_def(ids.result).is_some() {
            prelude.result_definition = Some(ids.result);
        }
    }
    prelude.row_layout = row_layout_layout(definitions);
    prelude.u8_type = types.and_then(find_u8_type);
    prelude
}

fn row_layout_layout(definitions: &Definitions) -> Option<RowLayoutLayout> {
    let ids = definitions.prelude_type_ids()?;
    let definition = definitions.type_def(ids.row_layout)?;
    if !matches!(definition.kind, crate::types::TypeDefKind::Struct { .. }) {
        return None;
    }
    let first = definitions.field_by_name(ids.row_layout, "first")?;
    let count = definitions.field_by_name(ids.row_layout, "count")?;
    let step = definitions.field_by_name(ids.row_layout, "step")?;
    Some(RowLayoutLayout {
        definition: ids.row_layout,
        first: first.id,
        count: count.id,
        step: step.id,
    })
}

fn find_u8_type(types: &TypeInterner) -> Option<TypeId> {
    for index in 0..types.len() {
        let raw = u32::try_from(index).ok()?;
        let id = TypeId::from_u32(raw);
        if matches!(types.get(id), Some(TypeKind::Integer(IntType::U8))) {
            return Some(id);
        }
    }
    None
}

fn option_layout(definitions: &Definitions) -> Option<OptionLayout> {
    let ids = definitions.prelude_type_ids()?;
    let option = definitions.type_def(ids.option)?;
    let some = option.variant_by_symbol(definitions.symbol_id("Some")?)?;
    let none = option.variant_by_symbol(definitions.symbol_id("None")?)?;
    Some(OptionLayout {
        some_variant: some.id,
        none_variant: none.id,
    })
}

fn result_layout(definitions: &Definitions) -> Option<ResultLayout> {
    let ids = definitions.prelude_type_ids()?;
    let result = definitions.type_def(ids.result)?;
    let layout_error = definitions.type_def(ids.layout_error)?;
    let ok = result.variant_by_symbol(definitions.symbol_id("Ok")?)?;
    let err = result.variant_by_symbol(definitions.symbol_id("Err")?)?;
    let source = layout_error.variant_by_symbol(definitions.symbol_id("SourceMismatch")?)?;
    let mismatch = layout_error.variant_by_symbol(definitions.symbol_id("LayoutMismatch")?)?;
    let incomplete =
        layout_error.variant_by_symbol(definitions.symbol_id("IncompleteCoverage")?)?;
    Some(ResultLayout {
        ok_variant: ok.id,
        err_variant: err.id,
        layout_source_mismatch: source.id,
        layout_mismatch: mismatch.id,
        layout_incomplete_coverage: incomplete.id,
    })
}

fn parse_i64_layout(definitions: &Definitions) -> Option<ParseI64Layout> {
    let ids = definitions.prelude_type_ids()?;
    let result = definitions.type_def(ids.result)?;
    let parse_error = definitions.type_def(ids.parse_error)?;
    let ok = result.variant_by_symbol(definitions.symbol_id("Ok")?)?;
    let err = result.variant_by_symbol(definitions.symbol_id("Err")?)?;
    let invalid = parse_error.variant_by_symbol(definitions.symbol_id("Invalid")?)?;
    Some(ParseI64Layout {
        ok_variant: ok.id,
        err_variant: err.id,
        invalid_variant: invalid.id,
    })
}

/// Build runtime aggregate templates and their declared type parameters.
pub fn build_layouts(definitions: &Definitions, types: &TypeInterner) -> RuntimeLayouts {
    let mut layouts = RuntimeLayouts::new();
    for (_, definition_id) in definitions.type_names() {
        let Some(definition) = definitions.type_def(definition_id) else {
            continue;
        };
        if !definition.generics.is_empty() {
            layouts.set_parameters(
                definition.id,
                definition.generics.iter().map(|p| p.id).collect(),
            );
        }
        match &definition.kind {
            crate::types::TypeDefKind::Struct { fields } => {
                layouts.add_record(RecordLayout::new(
                    definition.id,
                    fields
                        .iter()
                        .map(|field| FieldLayout::new(field.id, field.ty))
                        .collect(),
                ));
            }
            crate::types::TypeDefKind::Enum { variants } => {
                for variant in variants {
                    layouts.add_variant(
                        VariantLayout::new(variant.id, variant.payload.clone())
                            .in_enum(definition.id),
                    );
                }
            }
            crate::types::TypeDefKind::Builtin(_) | crate::types::TypeDefKind::ForeignHandle => {}
        }
    }

    if let Some(ids) = definitions.prelude_type_ids() {
        for index in 0..types.len() {
            let Ok(raw) = u32::try_from(index) else {
                break;
            };
            let id = TypeId::from_u32(raw);
            if let Some(TypeKind::Nominal {
                definition,
                arguments,
            }) = types.get(id)
            {
                if let &[item] = arguments.as_slice() {
                    if *definition == ids.boxed {
                        layouts = layouts.with_box_payload(id, item);
                    } else if *definition == ids.array {
                        layouts.add_array(id, item);
                    }
                }
            }
        }
    }

    layouts
}

/// A non-error message, such as a deliberate source abort. Unlike a
/// [`Diagnostic`], a notice renders without an error code or severity prefix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Notice {
    pub message: String,
    pub span: Span,
    pub callers: Vec<Span>,
}

impl Notice {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            callers: Vec::new(),
        }
    }
}

/// Structured result of one CLI invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliOutcome {
    pub code: i32,
    pub diagnostics: Vec<Diagnostic>,
    pub usage: Option<String>,
    /// A non-error message to render on stderr (for example, a source abort).
    pub notice: Option<Notice>,
    /// Bytes to write to stdout on success (program output or a dump).
    pub output: Vec<u8>,
}

impl CliOutcome {
    /// Plain deterministic text for stderr. Diagnostics render first, then the
    /// usage block when one applies.
    pub fn render(&self, sources: &SourceMap) -> String {
        let mut out = String::new();
        const MAX_RENDERED: usize = 64;
        for diagnostic in self.diagnostics.iter().take(MAX_RENDERED) {
            out.push_str(&diagnostic.render_plain(sources));
        }
        if self.diagnostics.len() > MAX_RENDERED {
            out.push_str(&format!(
                "{} additional diagnostics omitted\n",
                self.diagnostics.len() - MAX_RENDERED
            ));
        }
        if let Some(notice) = &self.notice {
            out.push_str(&notice.message);
            out.push('\n');
            for (label, span) in std::iter::once(("-->", &notice.span))
                .chain(notice.callers.iter().map(|span| ("called at", span)))
            {
                if let Some(location) = sources.display_location(*span) {
                    out.push_str(&format!("  {label} {location}\n"));
                }
            }
        }
        if let Some(usage) = &self.usage {
            out.push_str(usage);
        }
        out
    }

    fn success(output: Vec<u8>) -> Self {
        Self {
            code: EXIT_SUCCESS,
            diagnostics: Vec::new(),
            usage: None,
            notice: None,
            output,
        }
    }

    fn help() -> Self {
        Self {
            code: EXIT_SUCCESS,
            diagnostics: Vec::new(),
            usage: Some(USAGE.to_owned()),
            notice: None,
            output: Vec::new(),
        }
    }

    fn usage_error(message: impl Into<String>) -> Self {
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::Usage),
            message,
            Span::synthetic(),
        );
        Self {
            code: EXIT_USAGE_IO_RESOURCE_LIMIT,
            diagnostics: vec![diagnostic],
            usage: Some(USAGE.to_owned()),
            notice: None,
            output: Vec::new(),
        }
    }

    fn command_error(diagnostic: Diagnostic) -> Self {
        Self {
            code: EXIT_USAGE_IO_RESOURCE_LIMIT,
            diagnostics: vec![diagnostic],
            usage: None,
            notice: None,
            output: Vec::new(),
        }
    }
}

/// The CLI state machine for one invocation.
#[derive(Debug)]
pub struct SomeLangDriver<'a> {
    sources: &'a mut SourceMap,
    args: Vec<OsString>,
}

impl<'a> SomeLangDriver<'a> {
    pub fn new(sources: &'a mut SourceMap, args: impl IntoIterator<Item = String>) -> Self {
        Self {
            sources,
            args: args.into_iter().map(OsString::from).collect(),
        }
    }

    pub fn run(self) -> CliOutcome {
        self.run_with_output(true, None)
    }

    fn run_with_output(self, capture_output: bool, compiler: Option<&Path>) -> CliOutcome {
        let SomeLangDriver { sources, args } = self;
        // Compiler options use UTF-8. Pass the program arguments through unchanged.
        let mut parts = args.splitn(2, |arg| arg == "--");
        let mut options = Vec::new();
        for arg in parts.next().unwrap_or_default() {
            let Some(text) = arg.to_str() else {
                return CliOutcome::command_error(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::Io),
                    format!("argument is not valid UTF-8: {arg:?}"),
                    Span::synthetic(),
                ));
            };
            options.push(text);
        }
        let program_args = parts.next();
        if let Some((check, std_root)) = cli::proof_check(&options) {
            if program_args.is_some() {
                return CliOutcome::usage_error("unexpected '--' after a proof check");
            }
            return match crate::lean::check_proofs(check, std_root, compiler) {
                Ok(text) => CliOutcome::success(text.into_bytes()),
                Err(error) => rejected(vec![Diagnostic::new(
                    DiagnosticCode::Proof(crate::diagnostic::ProofCode::Invalid),
                    error,
                    Span::synthetic(),
                )]),
            };
        }
        let mut invocation = match cli::Invocation::parse(&options) {
            Ok(Some(invocation))
                if program_args.is_some() && !matches!(invocation.command, cli::Command::Run) =>
            {
                return CliOutcome::usage_error("only run accepts program arguments after '--'");
            }
            Ok(None) if program_args.is_some() => {
                return CliOutcome::usage_error("unexpected '--'")
            }
            Ok(Some(invocation)) => invocation,
            Ok(None) => return CliOutcome::help(),
            Err(message) => return CliOutcome::usage_error(message),
        };
        let input = match invocation.selection.resolve(invocation.file) {
            Ok(input) => input,
            Err(message) => return CliOutcome::usage_error(message),
        };
        use cli::Command;
        if matches!(invocation.command, Command::Build) && invocation.build.target.is_none() {
            invocation.build.target = match crate::native::NativeTarget::from_env() {
                Ok(target) => Some(target),
                Err(message) => return CliOutcome::usage_error(message),
            };
        }
        let mut session = Session::new(input.packages, &invocation.link);
        session.meta_checks = invocation.meta_checks;
        if matches!(invocation.command, Command::Dump(DumpMode::Expanded)) {
            // The dump is useful even when the generated code fails name or type checking.
            return match session.dump(sources, &input.source) {
                Ok(text) => CliOutcome::success(text),
                Err(failure) => rejected(failure.into_diagnostics()),
            };
        }
        let compiled = compile_path(sources, &input.source, &mut session);
        if let Command::Dump(mode) = invocation.command {
            return run_dump_command(mode, &input.source, compiled);
        }
        if let Command::Proof(action) = invocation.command {
            let result =
                compiled
                    .map_err(CompileFailure::into_diagnostics)
                    .and_then(|mut program| {
                        // Templates need the analyzed MIR even before a proof file exists.
                        // Only check_root can grant permission to execute this program.
                        let entry =
                            if program.entry_main().is_some() || input.project_output.is_some() {
                                let report = check_in_place(
                                    &mut program,
                                    &AnalysisLimits::default(),
                                    Root::Target,
                                )?;
                                Some(crate::lean::proof_entry(&program, &report)?)
                            } else {
                                normalize_calls(&mut program)?;
                                None
                            };
                        crate::lean::templates(&mut program, entry, action)
                    });
            return match result {
                Ok(text) => CliOutcome::success(text.into_bytes()),
                Err(errors) => rejected(errors),
            };
        }
        let checked = match compiled
            .map_err(CompileFailure::into_diagnostics)
            .and_then(|program| check_main(program, &AnalysisLimits::default()))
        {
            Ok(checked) => checked,
            Err(errors) => return rejected(errors),
        };
        match invocation.command {
            Command::Check => CliOutcome::success(Vec::new()),
            Command::Run if matches!(invocation.interpreter, cli::Interpreter::Lean) => {
                use crate::lean::RunError;
                match crate::lean::execute(&checked, invocation.instruction_limit) {
                    Ok(()) => CliOutcome::success(Vec::new()),
                    Err(RunError::Stalled(span)) => execution_stalled(span, Vec::new()),
                    Err(RunError::Aborted(span, reason)) => CliOutcome {
                        code: EXIT_SOURCE_ABORT,
                        notice: Some(Notice::new(format!("program aborted: {reason}"), span)),
                        ..CliOutcome::success(Vec::new())
                    },
                    Err(RunError::Unsupported(message)) => {
                        CliOutcome::command_error(Diagnostic::new(
                            DiagnosticCode::Internal(InternalCode::NotImplemented),
                            message,
                            Span::empty(checked.program.file, 0),
                        ))
                    }
                    Err(RunError::Limit(span, message)) => {
                        CliOutcome::command_error(Diagnostic::new(
                            DiagnosticCode::ResourceLimit(ResourceLimitCode::Execution),
                            message,
                            span,
                        ))
                    }
                    Err(RunError::Fault(span, message)) => CliOutcome {
                        code: EXIT_INTERNAL_DEFECT,
                        ..CliOutcome::command_error(Diagnostic::new(
                            DiagnosticCode::Internal(InternalCode::InvariantViolation),
                            format!("Lean execution fault: {message}"),
                            span,
                        ))
                    },
                }
            }
            Command::Run => execution_outcome(execute_checked_with_location(
                &checked,
                ExecutionLimits::with_instruction_limit(invocation.instruction_limit),
                &invocation.link,
                Execution::Run {
                    args: program_args.unwrap_or_default(),
                    capture_output,
                    checks: invocation.run_checks,
                },
            )),
            Command::Build => {
                let ext = if invocation.build.emit_llvm {
                    "ll"
                } else {
                    std::env::consts::EXE_EXTENSION
                };
                let output = match (invocation.output, input.project_output) {
                    (Some(output), _) => output,
                    (None, Some(output)) => {
                        if let Err(e) = std::fs::create_dir_all(output.parent().unwrap()) {
                            return build_error(e.to_string());
                        }
                        output.with_extension(ext)
                    }
                    (None, None) => input.source.with_extension(ext),
                };
                match crate::native::build_with_inputs(
                    &checked,
                    &output,
                    invocation.build,
                    &invocation.link,
                ) {
                    Ok(()) => CliOutcome::success(Vec::new()),
                    Err(message) => build_error(message),
                }
            }
            Command::Dump(_) | Command::Proof(_) => unreachable!(),
        }
    }
}

fn build_error(message: String) -> CliOutcome {
    CliOutcome::command_error(Diagnostic::new(
        DiagnosticCode::Internal(InternalCode::Io),
        message,
        Span::synthetic(),
    ))
}

fn execution_stalled(location: Span, output: Vec<u8>) -> CliOutcome {
    CliOutcome {
        code: EXIT_USAGE_IO_RESOURCE_LIMIT,
        diagnostics: Vec::new(),
        usage: None,
        notice: Some(Notice::new(
            "execution stalled: every unfinished task is waiting for a join",
            location,
        )),
        output,
    }
}

fn execution_outcome((outcome, location): (ExecutionOutcome, Span)) -> CliOutcome {
    match outcome {
        ExecutionOutcome::Stalled { output, .. } => execution_stalled(location, output),
        ExecutionOutcome::Returned { output, .. } => CliOutcome::success(output),
        ExecutionOutcome::Aborted {
            reason,
            span,
            callers,
            output,
        } => {
            let span = if span.is_synthetic() { location } else { span };
            CliOutcome {
                code: EXIT_SOURCE_ABORT,
                diagnostics: Vec::new(),
                usage: None,
                notice: Some(Notice {
                    message: format!("program aborted: {reason}"),
                    span,
                    callers,
                }),
                output,
            }
        }
        ExecutionOutcome::ResourceViolation {
            violation, output, ..
        } => CliOutcome {
            code: EXIT_INTERNAL_DEFECT,
            diagnostics: vec![Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                format!("accepted program violated a concrete resource rule: {violation}"),
                location,
            )],
            usage: None,
            notice: None,
            output,
        },
        ExecutionOutcome::Incomplete { limit, output, .. } => CliOutcome {
            code: EXIT_USAGE_IO_RESOURCE_LIMIT,
            diagnostics: vec![Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Execution),
                limit.message(),
                location,
            )],
            usage: None,
            notice: None,
            output,
        },
        ExecutionOutcome::Unsupported {
            feature, output, ..
        } => CliOutcome {
            code: EXIT_USAGE_IO_RESOURCE_LIMIT,
            diagnostics: vec![Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::NotImplemented),
                feature.message(),
                location,
            )],
            usage: None,
            notice: None,
            output,
        },
        ExecutionOutcome::RuntimeError { error, output, .. }
            if error.kind == RuntimeErrorKind::ForeignHost =>
        {
            CliOutcome {
                code: EXIT_USAGE_IO_RESOURCE_LIMIT,
                diagnostics: vec![Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::Io),
                    error.message,
                    location,
                )],
                usage: None,
                notice: None,
                output,
            }
        }
        ExecutionOutcome::RuntimeError { error, output, .. } => CliOutcome {
            code: EXIT_INTERNAL_DEFECT,
            diagnostics: vec![Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                format!("malformed MIR reached the interpreter: {error}"),
                location,
            )],
            usage: None,
            notice: None,
            output,
        },
    }
}

fn run_dump_command(
    mode: DumpMode,
    path: &Path,
    compiled: Result<CompiledProgram, CompileFailure>,
) -> CliOutcome {
    let compiled = match compiled {
        Ok(compiled) => compiled,
        Err(failure) => {
            let notice = match mode {
                DumpMode::Analysis => Some(crate::dump::analysis_failure_notice_for(&failure)),
                DumpMode::Schema => Some("schema dump incomplete\n"),
                DumpMode::Mir | DumpMode::Expanded => None,
            };
            let mut outcome = rejected(failure.diagnostics);
            if let Some(notice) = notice {
                outcome.output = notice.as_bytes().to_vec();
            }
            return outcome;
        }
    };

    let file = compiled.file;
    let mut rendered = String::new();
    match mode {
        DumpMode::Mir | DumpMode::Expanded => {
            if dump_program(&compiled, mode, &mut rendered).is_err() {
                return CliOutcome::command_error(Diagnostic::new(
                    DiagnosticCode::Internal(InternalCode::InvariantViolation),
                    "dump writer failed",
                    Span::empty(file, 0),
                ));
            }
            CliOutcome::success(rendered.into_bytes())
        }
        DumpMode::Schema => match dump_schema(&compiled, &mut rendered) {
            Ok(()) => CliOutcome::success(rendered.into_bytes()),
            Err(DumpError::Writer(_)) => CliOutcome::command_error(Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                "dump writer failed",
                Span::empty(file, 0),
            )),
            Err(DumpError::Schema(diagnostics)) => {
                let mut outcome = rejected(diagnostics);
                outcome.output = b"schema dump incomplete\n".to_vec();
                outcome
            }
            Err(DumpError::AnalysisRequiresReport) => CliOutcome::command_error(Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::InvariantViolation),
                "schema dump unexpectedly requires an analysis report",
                Span::empty(file, 0),
            )),
        },
        DumpMode::Analysis => match analyze_main(&compiled, &AnalysisLimits::default()) {
            Ok(report) => {
                let source_name = compiled
                    .sources
                    .file_name(compiled.file)
                    .unwrap_or_else(|| path.to_str().unwrap_or("<source>"));
                if crate::dump::dump_analysis_named(&report, source_name, &mut rendered).is_err() {
                    return CliOutcome::command_error(Diagnostic::new(
                        DiagnosticCode::Internal(InternalCode::InvariantViolation),
                        "analysis dump writer failed",
                        Span::empty(file, 0),
                    ));
                }
                CliOutcome::success(rendered.into_bytes())
            }
            Err(diagnostics) => {
                let notice = crate::dump::analysis_failure_notice(&diagnostics);
                let mut outcome = rejected(diagnostics);
                outcome.output = notice.as_bytes().to_vec();
                outcome
            }
        },
    }
}

fn rejected(mut diagnostics: Vec<Diagnostic>) -> CliOutcome {
    normalize_inference_resource_limits(&mut diagnostics);
    diagnostics = prioritize_diagnostics(diagnostics);
    let code = classify_diagnostics(&diagnostics);
    CliOutcome {
        code,
        diagnostics,
        usage: None,
        notice: None,
        output: Vec::new(),
    }
}

/// Remove a lowering placeholder that duplicates a source diagnostic at the
/// same primary span.
///
/// Lowering does not yet carry structured recovery origins, so this is the one
/// structural duplicate rule needed for its `NotImplemented` placeholder. It
/// never inspects prose and never removes an `InvariantViolation`. Finalization
/// recovery uses its explicit `DiagnosticOrigin` record instead.
fn prioritize_diagnostics(diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let source_spans: BTreeSet<Span> = diagnostics
        .iter()
        .filter(|diagnostic| has_source_code(diagnostic))
        .map(|diagnostic| diagnostic.primary)
        .collect();
    if source_spans.is_empty() {
        return diagnostics;
    }
    diagnostics
        .into_iter()
        .filter(|diagnostic| {
            !matches!(
                diagnostic.code,
                DiagnosticCode::Internal(InternalCode::NotImplemented)
            ) || !source_spans.contains(&diagnostic.primary)
        })
        .collect()
}

fn has_source_code(diagnostic: &Diagnostic) -> bool {
    matches!(
        diagnostic.code,
        DiagnosticCode::Syntax(_)
            | DiagnosticCode::Type(_)
            | DiagnosticCode::Capability(_)
            | DiagnosticCode::Proof(_)
    )
}

fn has_internal_defect(diagnostic: &Diagnostic) -> bool {
    matches!(
        diagnostic.code,
        DiagnosticCode::Internal(InternalCode::InvariantViolation)
    )
}

/// Map structured diagnostics to the frozen process exit classes.
///
/// Internal invariant defects dominate every other finding so a genuine defect
/// cannot be hidden by a co-occurring source error. Source rejections still
/// outrank resource/unsupported results, which remain exit 2.
pub fn classify_diagnostics(diagnostics: &[Diagnostic]) -> i32 {
    if diagnostics.iter().any(has_internal_defect) {
        return EXIT_INTERNAL_DEFECT;
    }
    if diagnostics.iter().any(has_source_code) {
        return EXIT_SOURCE_REJECTED;
    }
    if diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.code,
            DiagnosticCode::ResourceLimit(_)
                | DiagnosticCode::Internal(InternalCode::NotImplemented)
                | DiagnosticCode::Internal(InternalCode::Io)
                | DiagnosticCode::Internal(InternalCode::Usage)
        )
    }) {
        return EXIT_USAGE_IO_RESOURCE_LIMIT;
    }
    EXIT_SOURCE_REJECTED
}

fn compile_path(
    sources: &mut SourceMap,
    path: &Path,
    session: &mut Session<'_>,
) -> Result<CompiledProgram, CompileFailure> {
    let file = load_file(sources, path)
        .map_err(|error| CompileFailure::new(CompileStage::Source, vec![error]))?;
    compile_loaded(sources, file, path, session)
}

fn source_error_code(error: &crate::source::SourceError) -> DiagnosticCode {
    match error {
        crate::source::SourceError::TooLarge => {
            DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation)
        }
        _ => DiagnosticCode::Internal(InternalCode::Io),
    }
}

fn load_file(sources: &mut SourceMap, path: &Path) -> Result<FileId, Diagnostic> {
    use std::io::Read;

    let name = path.to_string_lossy();
    let io_error = |error| {
        Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::Io),
            format!(
                "cannot read source file '{}': {error}",
                crate::source::display_name(&name)
            ),
            Span::synthetic(),
        )
    };
    let load_error = |error| {
        Diagnostic::new(
            source_error_code(&error),
            format!(
                "cannot load source file '{}': {error}",
                crate::source::display_name(&name)
            ),
            Span::synthetic(),
        )
    };
    let mut options = std::fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // A FIFO can block in open(), before its file type is available.
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY);
    }
    let file = options.open(path).map_err(io_error)?;
    let metadata = file.metadata().map_err(io_error)?;
    if !metadata.is_file() {
        return Err(io_error(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "expected a regular file",
        )));
    }
    if !crate::source::source_length_fits(metadata.len()) {
        return Err(load_error(crate::source::SourceError::TooLarge));
    }
    let mut bytes = Vec::new();
    file.take(u64::from(u32::MAX))
        .read_to_end(&mut bytes)
        .map_err(io_error)?;
    sources
        .add_file_bytes(name.as_ref(), bytes)
        .map_err(load_error)
}

/// Run the CLI over arguments that do not include the program name.
pub fn run_cli(args: impl Iterator<Item = String>, sources: &mut SourceMap) -> CliOutcome {
    let mut outcome = SomeLangDriver::new(sources, args).run();
    emit_cli_output(&mut outcome);
    outcome
}

/// Run the CLI over operating-system arguments without panicking on non-UTF-8.
///
/// The compiler requires UTF-8 options. Arguments after the run separator
/// keep their original bytes.
pub fn run_cli_os(args: impl IntoIterator<Item = OsString>, sources: &mut SourceMap) -> CliOutcome {
    run_os(args, sources, None)
}

/// Only the standalone compiler can start another instance of itself.
/// An application that embeds the driver keeps its own process model.
pub fn run_process(sources: &mut SourceMap) -> CliOutcome {
    let compiler = std::env::current_exe().ok();
    run_os(std::env::args_os().skip(1), sources, compiler.as_deref())
}

fn run_os(
    args: impl IntoIterator<Item = OsString>,
    sources: &mut SourceMap,
    compiler: Option<&Path>,
) -> CliOutcome {
    let mut outcome = SomeLangDriver {
        sources,
        args: args.into_iter().collect(),
    }
    .run_with_output(false, compiler);
    emit_cli_output(&mut outcome);
    outcome
}

fn emit_cli_output(outcome: &mut CliOutcome) {
    let mut stdout = std::io::stdout();
    emit_cli_output_to(outcome, &mut stdout);
}

/// Write the outcome's stdout bytes, turning write/flush failures into the
/// structured I/O exit class (2) instead of silently succeeding.
fn emit_cli_output_to(outcome: &mut CliOutcome, out: &mut dyn std::io::Write) {
    let result = out.write_all(&outcome.output).and_then(|()| out.flush());
    if let Err(error) = result {
        outcome.code = EXIT_USAGE_IO_RESOURCE_LIMIT;
        outcome.diagnostics = vec![Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::Io),
            format!("cannot write standard output: {error}"),
            Span::synthetic(),
        )];
        outcome.usage = None;
        outcome.notice = None;
        outcome.output.clear();
    }
}

impl fmt::Display for CompiledProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "compiled program ({} body(s))", self.bodies.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_analysis_root_is_a_structured_internal_error() {
        let program = compile_source("missing_root.lang", "fn main() -> void {}").unwrap();
        let mut checked = check_main(program, &AnalysisLimits::default()).unwrap();
        checked.0.report.root = ContextId::from_u32(u32::MAX);
        let outcome = execute_checked(&checked, ExecutionLimits::unlimited());
        let ExecutionOutcome::RuntimeError { error, .. } = outcome else {
            panic!("expected a missing-root error, got {outcome:?}");
        };
        assert_eq!(error.kind, RuntimeErrorKind::InvalidIdentity);
        assert!(error.message.contains("root"), "{error:?}");
    }

    #[test]
    fn exit_codes_are_frozen() {
        assert_eq!(EXIT_SUCCESS, 0);
        assert_eq!(EXIT_SOURCE_REJECTED, 1);
        assert_eq!(EXIT_USAGE_IO_RESOURCE_LIMIT, 2);
        assert_eq!(EXIT_SOURCE_ABORT, 3);
        assert_eq!(EXIT_INTERNAL_DEFECT, 4);
    }

    #[test]
    fn a_stalled_schedule_reports_the_waiting_join() {
        let span = Span::synthetic();
        let stalled = execution_stalled(span, b"before join".to_vec());
        assert_eq!(stalled.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
        assert!(stalled.diagnostics.is_empty());
        assert_eq!(stalled.output, b"before join");
        let notice = stalled.notice.unwrap();
        assert_eq!(notice.span, span);
        assert!(notice.message.contains("waiting for a join"));
    }

    #[test]
    fn help_is_successful_and_has_usage() {
        let mut sources = SourceMap::new();
        let outcome = run_cli(["--help".to_owned()].into_iter(), &mut sources);
        assert_eq!(outcome.code, EXIT_SUCCESS);
        assert!(outcome.diagnostics.is_empty());
        assert!(outcome
            .usage
            .as_deref()
            .unwrap()
            .contains("some-lang check"));
    }

    #[test]
    fn interpreter_checks_are_independent_for_expansion_and_run() {
        let parse = |args: &[&str]| cli::Invocation::parse(args);
        let defaults = parse(&["run"]).unwrap().unwrap();
        assert!(!defaults.meta_checks && defaults.run_checks);
        assert_eq!(defaults.instruction_limit, DEFAULT_CLI_INSTRUCTION_LIMIT);
        let longer = parse(&["run", "--instruction-limit", "2000000"])
            .unwrap()
            .unwrap();
        assert!(longer.run_checks);
        assert_eq!(longer.instruction_limit, 2_000_000);
        let both = parse(&["run", "--meta-checks"]).unwrap().unwrap();
        assert!(both.meta_checks && both.run_checks);
        let neither = parse(&["run", "--no-run-checks"]).unwrap().unwrap();
        assert!(!neither.meta_checks && !neither.run_checks);
        let reversed = parse(&["--meta-checks", "run", "--no-run-checks"])
            .unwrap()
            .unwrap();
        assert!(reversed.meta_checks && !reversed.run_checks);
        assert!(parse(&["check", "--no-run-checks"]).is_err());
        assert!(parse(&["run", "--no-run-checks", "--no-run-checks"]).is_err());
        assert!(parse(&["build", "--meta-checks", "--meta-checks"]).is_err());
    }

    #[test]
    fn resource_checks_control_ordinary_loan_tracking_across_executions() {
        let program = compile_source(
            "borrow.lang",
            r#"
            fn main() -> void {
                let @a: Array<i64> = [1, 2];
                let p = &mut a;
                push(move p, 3);
            }
        "#,
        )
        .unwrap();
        let checked = check_main(program, &AnalysisLimits::default()).unwrap();
        let root = checked.program.body_of[&checked.program.entry_main().unwrap().def_id];
        let runtime = build_runtime_program(&checked.program);
        for checks in [true, false] {
            let mut machine =
                Machine::for_checked_program(&runtime, ExecutionLimits::unlimited(), checks);
            for _ in 0..2 {
                let mut saw_loan = false;
                let result = machine.execute_with_boundary(root, |machine| {
                    for (id, _) in machine.loans().iter() {
                        saw_loan = true;
                        assert!(machine.permissions().controller(id).is_some());
                    }
                });
                assert!(
                    matches!(result, ExecutionOutcome::Returned { .. }),
                    "{result:?}"
                );
                assert_eq!(saw_loan, checks);
            }
            machine.storage.max_retained_cells = 1;
            assert!(matches!(
                machine.execute(root),
                ExecutionOutcome::Incomplete {
                    limit: crate::runtime::ExecutionLimit::RetainedCells,
                    ..
                }
            ));
        }
    }

    #[test]
    fn no_arguments_is_a_usage_error() {
        let mut sources = SourceMap::new();
        let outcome = run_cli(std::iter::empty(), &mut sources);
        assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
        assert!(outcome.usage.is_some());
        assert_eq!(
            outcome.diagnostics[0].code,
            DiagnosticCode::Internal(InternalCode::Usage)
        );
    }

    #[test]
    fn unknown_subcommand_is_a_usage_error() {
        let mut sources = SourceMap::new();
        let outcome = run_cli(["explain".to_owned()].into_iter(), &mut sources);
        assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
        assert!(outcome.diagnostics[0]
            .message
            .contains("unknown subcommand"));
    }

    #[test]
    fn missing_file_argument_is_a_usage_error() {
        let mut sources = SourceMap::new();
        let outcome = run_cli(["check".to_owned()].into_iter(), &mut sources);
        assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
        assert!(outcome.usage.is_some());
    }

    #[test]
    fn resource_limit_classifies_as_exit_two() {
        let diagnostic = Diagnostic::new(
            DiagnosticCode::ResourceLimit(ResourceLimitCode::Context),
            "analysis incomplete",
            Span::synthetic(),
        );
        assert_eq!(
            classify_diagnostics(&[diagnostic]),
            EXIT_USAGE_IO_RESOURCE_LIMIT
        );
    }

    #[test]
    fn unknown_dump_mode_is_a_usage_error() {
        let mut sources = SourceMap::new();
        let outcome = run_cli(
            ["dump".to_owned(), "trace".to_owned(), "x.lang".to_owned()].into_iter(),
            &mut sources,
        );
        assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
        assert!(outcome.diagnostics[0].message.contains("unknown dump mode"));
    }

    struct WriteFailure;

    impl std::io::Write for WriteFailure {
        fn write(&mut self, _buffer: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::new(
                std::io::ErrorKind::BrokenPipe,
                "broken pipe",
            ))
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    struct FlushFailure;

    impl std::io::Write for FlushFailure {
        fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
            Ok(buffer.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::other("flush failed"))
        }
    }

    #[test]
    fn stdout_write_and_flush_failures_are_io_outcomes() {
        for writer in [
            &mut WriteFailure as &mut dyn std::io::Write,
            &mut FlushFailure,
        ] {
            let mut outcome = CliOutcome::success(b"dump bytes".to_vec());
            emit_cli_output_to(&mut outcome, writer);
            assert_eq!(outcome.code, EXIT_USAGE_IO_RESOURCE_LIMIT);
            assert_eq!(outcome.diagnostics.len(), 1);
            assert_eq!(
                outcome.diagnostics[0].code,
                DiagnosticCode::Internal(InternalCode::Io)
            );
            assert!(outcome.diagnostics[0].message.contains("standard output"));
            assert!(outcome.output.is_empty());
        }
    }
}
