//! Check open documents with the compiler's module and expansion session.
//! The default interpreter has no foreign host. Never execute the target main.

mod inputs;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use std::time::Duration;

use crate::analysis::AnalysisLimits;
use crate::diagnostic::{Diagnostic, DiagnosticCode, InternalCode};
pub use crate::frontend::interfaces::Navigation as InterfaceNavigation;
use crate::frontend::{ast, lexer, parse_lexed, parser, token::Token, LexOutput};
use crate::ids::{FileId, Span};
use crate::package::{sdk, Packages};
use crate::source::SourceMap;

use super::{
    check_in_place, compile_loaded, modules::load_module, prioritize_diagnostics, CompiledProgram,
    Root, Session,
};

/// Control execution of transformation functions during editor checks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MetaMode {
    /// Parse transformation sites without invoking them.
    Off,
    /// Run checked transformations in the MIR interpreter without a C host.
    #[default]
    Interpreted,
    /// Permit native builds and foreign calls for trusted projects.
    Full,
}

/// The document passed to [`check`] is the first source in its snapshot.
pub const ENTRY: FileId = FileId::from_u32(0);

/// The result of one header, before the next header or expansion round.
/// A missing replacement preserves the preceding input. Appended items
/// always belong to the header that generated them.
#[derive(Debug)]
pub struct Expansion {
    pub replacement: Option<String>,
    pub items: Vec<String>,
}

/// A cached Lean export for navigation only. The span indexes the Lean
/// source in this report. An empty range points to its containing file.
#[derive(Clone, Debug)]
pub struct LawExport {
    pub name: String,
    pub full_name: String,
    pub params: Vec<String>,
    pub span: Span,
}

/// All file IDs and spans belong to this snapshot.
#[derive(Debug)]
pub struct Report {
    /// The latest parsed entry. Use ENTRY for the original document text.
    pub entry: FileId,
    pub sources: SourceMap,
    /// Editable source tokens and comment ranges in [`ENTRY`] coordinates.
    pub tokens: Vec<Token>,
    pub comments: Vec<Span>,
    /// Original transformation sites, including ones that failed or were disabled.
    pub sites: Vec<parser::Site>,
    /// Placeholders still present in the latest syntax, in `entry` coordinates.
    /// A failed round never replaces the output of the preceding complete round.
    pending: Vec<parser::Site>,
    /// Successful transformations keyed by the original callable expression.
    pub expansions: BTreeMap<Span, Expansion>,
    /// Module syntax before name qualification and interface elaboration.
    pub parsed: BTreeMap<FileId, ast::File>,
    /// Resolved import targets in source order. A syntax-only lookup uses
    /// FileId::INVALID for a skipped or unavailable dependency.
    pub imports: BTreeMap<FileId, Vec<FileId>>,
    /// Resolve explicit law imports for navigation without executing Lean.
    pub law_imports: BTreeMap<Span, PathBuf>,
    /// Signatures by import site, including re-exports in dependencies.
    pub law_exports: BTreeMap<Span, Vec<LawExport>>,
    /// Source and symbol index paths that can refresh an import.
    pub law_inputs: BTreeSet<PathBuf>,
    /// Modules that expose public names without a written import.
    pub prelude: Vec<FileId>,
    /// SDK declarations for compiler-provided builtins. These files use
    /// interface syntax and do not contribute application definitions.
    pub builtins: BTreeSet<FileId>,
    /// Interface relationships before the compiler lowers operations to functions.
    pub interfaces: InterfaceNavigation,
    pub diagnostics: Vec<Diagnostic>,
    /// Available after successful lowering, even if ownership checking fails.
    pub program: Option<CompiledProgram>,
}

/// Normalize an absolute document path for use as a buffer key. Resolve
/// symlinks in the existing prefix even if the file has never been saved.
pub fn normalize_path(path: &Path) -> PathBuf {
    for prefix in path.ancestors() {
        if let Ok(mut resolved) = prefix.canonicalize() {
            for part in path.strip_prefix(prefix).unwrap().components() {
                if part == Component::ParentDir {
                    resolved.pop();
                } else {
                    resolved.push(part);
                }
            }
            return resolved;
        }
    }
    path.to_owned()
}

/// Validate the SDK and its dependencies before opening a protocol connection.
pub fn validate_std_root(root: &Path) -> Result<(), String> {
    Packages::validate_sdk(root)
}

/// Check an entry using the nearest package manifest and the selected SDK.
/// Supply absolute, normalized paths. An open buffer overrides a file on disk
/// and can name a file that has never been saved.
pub fn check(path: &Path, buffers: &BTreeMap<PathBuf, String>, std_root: &Path) -> Report {
    check_with_meta(path, buffers, std_root, MetaMode::default())
}

/// Check the current unsaved snapshot with the selected transformation policy.
pub fn check_with_meta(
    path: &Path,
    buffers: &BTreeMap<PathBuf, String>,
    std_root: &Path,
    meta: MetaMode,
) -> Report {
    let mut sources = SourceMap::new();
    let mut report = Report::empty();
    let sdk = sdk::Sdk::external(std_root);
    let interfaces = builtin_paths(&sdk);
    let snapshot = Snapshot {
        buffers,
        meta,
        report: &mut report,
        remaining: Duration::from_secs(10),
        #[cfg(unix)]
        build: Default::default(),
    };
    let errors = match snapshot.compile(
        &mut sources,
        path,
        std_root,
        interfaces.iter().any(|p| p == path),
    ) {
        Ok(None) => Vec::new(),
        Ok(Some(mut program)) => {
            let errors = if program.entry_main().is_some() {
                check_in_place(&mut program, &AnalysisLimits::default(), Root::Target).err()
            } else {
                None
            };
            report.program = Some(program);
            errors.unwrap_or_default()
        }
        Err(errors) => errors,
    };
    report.diagnostics = prioritize_diagnostics(errors);
    // LSP clients only have the original documents, never the transient
    // wrapper programs or generated snapshots used by the compiler.
    for error in &mut report.diagnostics {
        error.primary = sources.original_span(error.primary);
        for label in &mut error.related {
            label.span = sources.original_span(label.span);
        }
    }
    report.sources = sources;
    report.finish_index(path, buffers, &sdk, interfaces);
    report
}

fn builtin_paths(sdk: &sdk::Sdk) -> Vec<PathBuf> {
    crate::types::prelude::FILES
        .iter()
        .map(|name| sdk.prelude(name))
        .collect()
}

/// A fast index for navigation during transformation checks. Do not execute
/// the headers, build native code, or bind the unfinished target module.
pub fn transformation_syntax(
    path: &Path,
    buffers: &BTreeMap<PathBuf, String>,
    std_root: &Path,
) -> Option<Report> {
    let text = buffers.get(path)?;
    if !text.contains('@') {
        return None;
    }
    let mut report = Report::empty();
    let id = load_module(&mut report.sources, path, Some(text)).ok()?;
    let (lexed, comments) = lexer::lex_with_comments(id, text);
    report.tokens = lexed.tokens.clone();
    let parsed = parse_lexed(id, lexed);
    if parsed.sites.is_empty() {
        return None;
    }
    report.comments = comments;
    report.sites = parsed.sites.clone();
    report.pending = parsed.sites;
    report.parsed.insert(id, parsed.file);
    let sdk = sdk::Sdk::external(std_root);
    report.finish_index(path, buffers, &sdk, builtin_paths(&sdk));
    Some(report)
}

impl Report {
    /// Complete expansion for a document preview. A partial round can
    /// supply names for navigation without supplying the final document.
    pub fn expanded_document(&self) -> Option<FileId> {
        (self.entry != ENTRY && self.pending.is_empty()).then_some(self.entry)
    }

    /// Recover written declarations only on the editor's copy of the syntax.
    /// No provisional item enters the compiler's binding or execution paths.
    fn finish_index(
        &mut self,
        path: &Path,
        buffers: &BTreeMap<PathBuf, String>,
        sdk: &sdk::Sdk,
        interfaces: Vec<PathBuf>,
    ) {
        inputs::index(self);
        if !self.pending.is_empty() {
            self.index_header_imports(path, buffers, &sdk.root);
        }
        self.index_prelude(sdk, interfaces, buffers);
        self.index_laws(path, buffers, &sdk.root);
        if self.interfaces.implementations.is_empty() {
            for (&module, file) in &self.parsed {
                if !self.builtins.contains(&module) {
                    self.interfaces.recover(file);
                }
            }
        }
    }

    fn index_laws(&mut self, entry: &Path, buffers: &BTreeMap<PathBuf, String>, std_root: &Path) {
        if self
            .parsed
            .values()
            .all(|file| file.proofs.law_imports.is_empty())
        {
            return;
        }
        let Ok(packages) = Packages::for_editor(entry, std_root) else {
            return;
        };
        for (&id, file) in &self.parsed {
            for import in &file.proofs.law_imports {
                if id != self.entry && !import.exported {
                    continue;
                }
                let span = self.sources.original_range(import.span);
                let Some(name) = self.sources.file_name(span.file) else {
                    continue;
                };
                let owner = PathBuf::from(name);
                if let Some((target, symbols)) = crate::lean::editor_laws(
                    entry,
                    &packages,
                    &owner,
                    &import.path,
                    buffers,
                    &mut self.sources,
                    &mut self.law_inputs,
                ) {
                    if id == self.entry {
                        self.law_imports.insert(span, target);
                    }
                    if !symbols.is_empty() {
                        self.law_exports.insert(span, symbols);
                    }
                }
            }
        }
    }

    fn empty() -> Self {
        Self {
            entry: ENTRY,
            sources: SourceMap::new(),
            tokens: Vec::new(),
            comments: Vec::new(),
            sites: Vec::new(),
            pending: Vec::new(),
            expansions: BTreeMap::new(),
            parsed: BTreeMap::new(),
            imports: BTreeMap::new(),
            law_imports: BTreeMap::new(),
            law_exports: BTreeMap::new(),
            law_inputs: BTreeSet::new(),
            prelude: Vec::new(),
            builtins: BTreeSet::new(),
            interfaces: InterfaceNavigation::default(),
            diagnostics: Vec::new(),
            program: None,
        }
    }

    /// Headers see explicit imports and their public re-exports. Loading only
    /// those edges also keeps this pass independent of failed macro execution.
    fn index_header_imports(
        &mut self,
        path: &Path,
        buffers: &BTreeMap<PathBuf, String>,
        std_root: &Path,
    ) {
        let Ok(packages) = Packages::for_editor(path, std_root) else {
            return;
        };
        let mut pending = vec![(self.entry, path.to_owned())];
        while let Some((id, importer)) = pending.pop() {
            if self.imports.contains_key(&id) {
                continue;
            }
            let imports = &self.parsed[&id].imports;
            let mut edges = vec![FileId::INVALID; imports.len()];
            for (i, edge) in edges.iter_mut().enumerate() {
                let import = &self.parsed[&id].imports[i];
                if id != self.entry && !import.exported {
                    continue;
                }
                let Ok(target) =
                    super::modules::import_path(&packages, &importer, &import.path, Some(buffers))
                else {
                    continue;
                };
                if let Some(file) = self.index_file(&target, buffers, parser::parse_source) {
                    *edge = file;
                    pending.push((file, target));
                }
            }
            self.imports.insert(id, edges);
        }
    }

    pub(super) fn record_sites(&mut self, sources: &SourceMap, sites: &[parser::Site]) {
        self.pending.clear();
        self.pending.extend_from_slice(sites);
        for site in sites {
            if site.span.file == ENTRY {
                self.sites.push(site.clone());
                continue;
            }
            // A later round can expose a nested site retained by its parent.
            // Keep sites written in the document, never generated lookalikes.
            let Some(span) = sources.copied_span(site.span).filter(|s| s.file == ENTRY) else {
                continue;
            };
            let to_source = |s: Span| {
                Span::new(
                    ENTRY,
                    span.start + (s.start - site.span.start),
                    span.start + (s.end - site.span.start),
                )
            };
            let headers = site
                .headers
                .iter()
                .map(|h| parser::Header {
                    span: to_source(h.span),
                    expression: to_source(h.expression),
                    name: h.name.map(to_source),
                })
                .collect();
            self.sites.push(parser::Site {
                span,
                headers,
                input: to_source(site.input),
                category: site.category,
            });
        }
    }

    pub(super) fn record_expansion(
        &mut self,
        sources: &SourceMap,
        header: Span,
        result: &super::services::Expansion,
    ) {
        let Some(header) = sources.copied_span(header).filter(|s| s.file == ENTRY) else {
            return;
        };
        self.expansions.entry(header).or_insert_with(|| Expansion {
            replacement: result.primary.as_ref().map(|f| f.text.clone()),
            items: result.items.iter().map(|item| item.text.clone()).collect(),
        });
    }

    /// Reuse parsed modules when possible. Index the prelude even during recovery.
    fn index_prelude(
        &mut self,
        sdk: &sdk::Sdk,
        interfaces: Vec<PathBuf>,
        buffers: &BTreeMap<PathBuf, String>,
    ) {
        for (_, path) in sdk.defaults() {
            if let Some(id) = self.index_file(&path, buffers, parser::parse_source) {
                self.prelude.push(id);
            }
        }
        for path in interfaces {
            if let Some(id) = self.index_file(&path, buffers, parser::parse_prelude) {
                self.builtins.insert(id);
            }
        }
    }

    fn index_file(
        &mut self,
        path: &Path,
        buffers: &BTreeMap<PathBuf, String>,
        parse: fn(FileId, &str) -> parser::ParseOutput,
    ) -> Option<FileId> {
        if let Some(&id) = self
            .parsed
            .keys()
            .find(|&&id| self.sources.file_name(id).map(Path::new) == Some(path))
        {
            return Some(id);
        }
        let buffer = buffers.get(path).map(String::as_str);
        let file = load_module(&mut self.sources, path, buffer).ok()?;
        let syntax = parse(file, self.sources.text(file)?);
        self.parsed.insert(file, syntax.file);
        Some(file)
    }
}

pub(super) struct Snapshot<'a> {
    pub buffers: &'a BTreeMap<PathBuf, String>,
    pub meta: MetaMode,
    pub remaining: Duration,
    pub report: &'a mut Report,
    #[cfg(unix)]
    pub build: crate::runtime::host::Build,
}

impl Snapshot<'_> {
    fn compile(
        mut self,
        sources: &mut SourceMap,
        path: &Path,
        std_root: &Path,
        builtin: bool,
    ) -> Result<Option<CompiledProgram>, Vec<Diagnostic>> {
        let buffer = self.buffers.get(path).map(String::as_str);
        let entry = load_module(sources, path, buffer).map_err(|error| vec![error])?;
        if builtin {
            // A file reached by Go to Definition is an interface fragment,
            // not a module with executable bodies.
            let lexed = self.lex_entry(sources.text(entry).unwrap());
            let parsed = parser::parse_prelude_lexed(entry, lexed);
            self.report.parsed.insert(entry, parsed.file);
            return if parsed.diagnostics.is_empty() {
                Ok(None)
            } else {
                Err(parsed.diagnostics)
            };
        }
        let packages = Packages::for_editor(path, std_root).map_err(|message| {
            // Retain syntax and lexical diagnostics when a manifest is broken.
            let lexed = self.lex_entry(sources.text(entry).unwrap());
            let parsed = parse_lexed(entry, lexed);
            self.report.record_sites(sources, &parsed.sites);
            self.report.parsed.insert(entry, parsed.file);
            let mut errors = parsed.diagnostics;
            errors.push(Diagnostic::new(
                DiagnosticCode::Internal(InternalCode::Io),
                message,
                Span::empty(entry, 0),
            ));
            errors
        })?;
        let inputs = Default::default();
        let mut session = Session::new(packages, &inputs);
        session.editor = Some(self);
        compile_loaded(sources, entry, path, &mut session)
            .map(Some)
            .map_err(super::CompileFailure::into_diagnostics)
    }

    pub fn lex_entry(&mut self, text: &str) -> LexOutput {
        let (lexed, comments) = lexer::lex_with_comments(ENTRY, text);
        self.report.tokens = lexed.tokens.clone();
        self.report.comments = comments;
        lexed
    }
}

#[cfg(test)]
mod tests;
