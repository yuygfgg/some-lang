//! Each expansion runs in a new interpreter. Consecutive calls to the same
//! named transformation in one round can reuse its checked wrapper.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use super::{
    check_root, compile_loaded,
    editor::{self, MetaMode, ENTRY},
    execute_checked_with_location, load_file,
    services::{Expansion, Fragment, Services, MAX_PACKET},
    CheckedProgram, CompileFailure, CompileStage, Execution, Packages, Root,
};
use crate::{
    analysis::AnalysisLimits,
    diagnostic::{
        Diagnostic, DiagnosticCode, InternalCode, RelatedSpan, ResourceLimitCode, TypeCode,
    },
    frontend::{
        ast,
        lexer::lex,
        parser::{parse_fragment, parse_lexed, Category, Header, ParseOutput, Site},
        token::TokenKind,
    },
    ids::{FileId, Span},
    native::LinkInputs,
    runtime::{ExecutionLimits, ExecutionOutcome, RuntimeErrorKind},
    source::{Origin, OriginKind, SourceMap},
};

const MAX_DEPTH: usize = 12;
pub(super) const MAX_ROUNDS: usize = 32;
const MAX_INVOCATIONS: usize = 1024;
const MAX_GENERATED: usize = 16 << 20;
const MAX_SNAPSHOTS: usize = 64 << 20;
// Short-lived call frames can allocate millions of cells over an invocation.
// Bound retained storage separately, including both backings during growth.
pub(super) const MAX_RETAINED_CELLS: usize = 3_200_000;
const EXECUTION_LIMITS: ExecutionLimits = ExecutionLimits {
    max_instructions: Some(100_000_000),
    max_activations: Some(4096),
    max_cells: Some(20_000_000),
};

pub(super) struct Session<'a> {
    pub meta_checks: bool,
    pub editor: Option<editor::Snapshot<'a>>,
    packages: Packages,
    pub completed: BTreeMap<PathBuf, FileId>,
    active: BTreeSet<PathBuf>,
    wrappers: BTreeMap<FileId, PathBuf>,
    link: &'a LinkInputs,
    fresh: u64,
    invocations: usize,
    generated: usize,
    snapshots: usize,
}

fn failure(diagnostics: Vec<Diagnostic>) -> CompileFailure {
    CompileFailure::new(CompileStage::Expand, diagnostics)
}

fn unavailable(at: Span, message: &str) -> CompileFailure {
    failure(vec![Diagnostic::new(
        DiagnosticCode::Internal(InternalCode::NotImplemented),
        message,
        at,
    )])
}

fn rejected(at: Span, message: impl Into<String>) -> CompileFailure {
    failure(vec![Diagnostic::new(
        DiagnosticCode::Type(TypeCode::Mismatch),
        message,
        at,
    )])
}

fn limit(at: Span, message: &str) -> CompileFailure {
    failure(vec![Diagnostic::new(
        DiagnosticCode::ResourceLimit(ResourceLimitCode::Execution),
        message,
        at,
    )])
}

impl<'a> Session<'a> {
    pub fn new(packages: Packages, link: &'a LinkInputs) -> Self {
        Self {
            meta_checks: false,
            editor: None,
            packages,
            link,
            completed: BTreeMap::new(),
            active: BTreeSet::new(),
            wrappers: BTreeMap::new(),
            fresh: 0,
            invocations: 0,
            generated: 0,
            snapshots: 0,
        }
    }

    /// The wrapper for a transformation has its own isolated import graph.
    /// Only target modules belong in the editor's symbol index.
    pub(super) fn target_report(&mut self) -> Option<&mut editor::Report> {
        if !self.active.is_empty() {
            return None;
        }
        Some(self.editor.as_mut()?.report)
    }

    pub fn record_import(&mut self, from: Span, target: FileId) {
        if let Some(report) = self.target_report() {
            report.imports.entry(from.file).or_default().push(target);
        }
    }

    pub fn root_packages(&self, entry: FileId) -> Packages {
        let mut packages = self.packages.clone();
        if let Some(container) = self.wrappers.get(&entry) {
            packages.visit_containing_package(container);
        }
        packages
    }

    pub fn dump(
        &mut self,
        sources: &mut SourceMap,
        path: &Path,
    ) -> Result<Vec<u8>, CompileFailure> {
        let file = load_file(sources, path).map_err(|e| failure(vec![e]))?;
        let path = path.canonicalize().unwrap_or_else(|_| path.to_owned());
        let expanded = self.prepare(sources, file, &path, true)?;
        if expanded.has_errors() {
            return Err(CompileFailure::new(
                CompileStage::Parse,
                expanded.diagnostics,
            ));
        }
        Ok(sources
            .text(expanded.file.span.file)
            .unwrap()
            .as_bytes()
            .to_vec())
    }

    /// A header imports the entire exposed closure. Recursing through the
    /// ordinary loader finishes those modules before the header can execute.
    pub fn prepare(
        &mut self,
        sources: &mut SourceMap,
        mut file: FileId,
        path: &Path,
        allow_expansion: bool,
    ) -> Result<ParseOutput, CompileFailure> {
        if self.active.contains(path) {
            return Err(rejected(
                Span::empty(file, 0),
                format!("cyclic expansion dependency through '{}'", path.display()),
            ));
        }
        let original = file;
        let container = self.wrappers.remove(&file);
        let template = container.is_some().then_some(file);
        for round in 0..=MAX_ROUNDS {
            let text = sources.text(file).expect("loaded source");
            let mut lexed = match &mut self.editor {
                Some(editor) if file == ENTRY => editor.lex_entry(text),
                _ => lex(file, text),
            };
            // The parser uses unspellable names for compiler-owned bindings.
            // Expanded source retains the human-readable spelling.
            for token in &mut lexed.tokens {
                let TokenKind::Ident(name) = &mut token.kind else {
                    continue;
                };
                if !name.starts_with("__") {
                    continue;
                }
                if sources.is_fresh(token.span) {
                    *name = format!("<fresh:{name}>");
                } else if template.is_some_and(|id| template_token(sources, token.span, id)) {
                    *name = format!("<{name}>");
                }
            }
            let mut parsed = parse_lexed(file, lexed);
            // Each complete round can expose declarations before a later
            // transformation fails. Only the target entry can change identity
            // here. Import edges still refer to the loader's module IDs.
            if let Some(report) = self.target_report() {
                if original == ENTRY {
                    report.record_sites(sources, &parsed.sites);
                    report.parsed.remove(&report.entry);
                    report.entry = file;
                    report.parsed.insert(file, parsed.file.clone());
                } else if file == original || parsed.sites.is_empty() {
                    report.parsed.remove(&original);
                    report.parsed.insert(file, parsed.file.clone());
                }
                // Keep the editor's syntax above. While a header is incomplete,
                // resolve its imports for completion without binding placeholders.
                if file == ENTRY && parsed.has_errors() && !parsed.sites.is_empty() {
                    parsed.file.items.clear();
                    parsed.sites.clear();
                }
            }
            // Recovery must not start another transformation or cache a
            // partially parsed module as a completed expansion.
            if parsed.has_errors() || !allow_expansion && !parsed.sites.is_empty() {
                return Ok(parsed);
            }
            let Some(first) = parsed.sites.first() else {
                if template.is_some() {
                    // This implementation detail must never be exposed to
                    // transformations nested in the header expression.
                    parsed.file.imports.push(ast::Import {
                        path: "/meta".into(),
                        alias: Some("<__meta>".into()),
                        alias_span: None,
                        exported: false,
                        span: Span::empty(file, 0),
                    });
                } else {
                    self.completed.insert(path.to_owned(), file);
                }
                return Ok(parsed);
            };
            if let Some(editor) = &self.editor {
                if editor.meta == MetaMode::Off {
                    return Err(unavailable(
                        first.span,
                        "source transformations are disabled in the editor",
                    ));
                }
                if editor.remaining.is_zero() {
                    return Err(limit(first.span, "editor transformation deadline exceeded"));
                }
            }
            if round == MAX_ROUNDS {
                return Err(limit(first.span, "source expansion round limit exceeded"));
            }
            if self.active.len() >= MAX_DEPTH {
                return Err(limit(
                    first.span,
                    "recursive expansion compilation limit exceeded",
                ));
            }
            self.active.insert(path.to_owned());
            // Nested headers belong to the same module as their outer header.
            let next = self.round(
                sources,
                container.as_deref().unwrap_or(path),
                &parsed.file,
                parsed.sites,
            );
            self.active.remove(path);
            file = next?;
        }
        unreachable!()
    }

    fn round(
        &mut self,
        sources: &mut SourceMap,
        path: &Path,
        module: &ast::File,
        sites: Vec<Site>,
    ) -> Result<FileId, CompileFailure> {
        let file = module.span.file;
        let mut output = Snapshot::default();
        let mut items = Vec::new();
        let mut previous = None;
        let mut offset = 0;
        for site in sites {
            output.copy(sources, Span::new(file, offset, site.span.start));
            offset = site.span.end;
            let input = site.input;
            if input.len() as usize > MAX_PACKET {
                return Err(limit(site.span, "source expansion input limit exceeded"));
            }
            let mut primary = Fragment {
                text: sources.span_text(input).unwrap().to_owned(),
                origins: vec![(0..input.len() as usize, Some(input))],
            };
            let mut responsible = site.headers[0].expression;
            let mut headers = site.headers.into_iter().peekable();
            while let Some(call) = headers.next() {
                let header = call.expression;
                let result = self
                    .invoke(
                        sources,
                        path,
                        &module.imports,
                        call,
                        &primary,
                        &mut previous,
                    )
                    .map_err(|mut err| {
                        for diagnostic in &mut err.diagnostics {
                            diagnostic.related.push(RelatedSpan::new(
                                header,
                                "while expanding this transformation",
                            ));
                        }
                        err
                    })?;
                for part in result.primary.iter().chain(&result.items) {
                    self.generated += part.text.len();
                    if part.text.len() > MAX_PACKET || self.generated > MAX_GENERATED {
                        return Err(limit(header, "generated source size limit exceeded"));
                    }
                }
                if let Some(editor) = &mut self.editor {
                    editor.report.record_expansion(sources, header, &result);
                }
                if let Some(mut replacement) = result.primary {
                    // A later transformation may copy generated text. Its
                    // origin must still name the generator that wrote it.
                    if headers.peek().is_some() {
                        replacement.record_generated(sources, header)?;
                    }
                    primary = replacement;
                    responsible = header;
                }
                items.extend(result.items.into_iter().map(|item| (item, header)));
            }
            // Intermediate text can be invalid. Validate only the stack result.
            output.fragment(sources, primary, site.category, responsible)?;
        }
        output.copy(
            sources,
            Span::new(file, offset, sources.text(file).unwrap().len() as u32),
        );
        for (item, header) in items {
            output.text.push('\n');
            output.fragment(sources, item, Category::Item, header)?;
        }
        let name = sources.file_name(file).unwrap().to_owned();
        self.snapshot(sources, output, name, module.span)
    }

    fn snapshot(
        &mut self,
        sources: &mut SourceMap,
        output: Snapshot,
        name: String,
        at: Span,
    ) -> Result<FileId, CompileFailure> {
        self.snapshots += output.text.len();
        if self.snapshots > MAX_SNAPSHOTS {
            return Err(limit(at, "expansion snapshot size limit exceeded"));
        }
        sources
            .add_expanded_file(name, output.text, output.origins)
            .map_err(|e| limit(at, &e.to_string()))
    }

    fn invoke(
        &mut self,
        sources: &mut SourceMap,
        path: &Path,
        imports: &[ast::Import],
        call: Header,
        input: &Fragment,
        previous: &mut Option<(Span, CheckedProgram)>,
    ) -> Result<Expansion, CompileFailure> {
        let header = call.expression;
        self.invocations += 1;
        if self.invocations > MAX_INVOCATIONS {
            return Err(limit(
                header,
                "source transformation invocation limit exceeded",
            ));
        }
        // Only a plain path in the original source has the same meaning at
        // both sites. Generated names can have distinct hygiene marks and a
        // computed header can itself invoke other transformations.
        let reusable = call.name.is_some() && sources.origin(header).is_none();
        let hit = previous
            .take()
            .filter(|(last, _)| reusable && sources.span_text(*last) == sources.span_text(header));
        let checked = match hit {
            Some((_, checked)) => checked,
            None => self.check_header(sources, path, imports, header)?,
        };
        let result = self.execute_header(&checked, header, input);
        if reusable {
            *previous = Some((header, checked));
        }
        result
    }

    fn check_header(
        &mut self,
        sources: &mut SourceMap,
        path: &Path,
        imports: &[ast::Import],
        header: Span,
    ) -> Result<CheckedProgram, CompileFailure> {
        // Use a sibling path for relative imports. No declarations from the
        // unfinished target (including locals and generic parameters) enter it.
        let entry = path.with_file_name(format!("<expansion-{}>", self.invocations));
        let mut wrapper = Snapshot::default();
        for import in imports {
            wrapper.copy(sources, import.span);
            wrapper.text.push('\n');
        }
        // A return from the header expression must still produce a callable.
        const CALLABLE: &str = "fn(&__meta::Fragment) -> Result<__meta::Expansion, __meta::Error>";
        wrapper.text.push_str(&format!(
            "fn __make() -> {CALLABLE} {{\n    let __f: {CALLABLE} = "
        ));
        wrapper.copy(sources, header);
        wrapper.text.push_str(
            "
    ;
    move __f
}
fn __invoke() -> void {
    let __input = __meta::input();
    let @__transform = __make();
    __meta::finish(__transform(&__input));
}
",
        );
        let id = self.snapshot(
            sources,
            wrapper,
            entry.to_string_lossy().into_owned(),
            header,
        )?;
        self.wrappers.insert(id, path.to_owned());
        let program = compile_loaded(sources, id, &entry, self)?;
        check_root(program, &AnalysisLimits::default(), Root::Expansion).map_err(failure)
    }

    fn execute_header(
        &mut self,
        checked: &CheckedProgram,
        header: Span,
        input: &Fragment,
    ) -> Result<Expansion, CompileFailure> {
        // Compiling a nested header may already have allocated fresh names.
        let mut services = Services::new(input.clone(), self.fresh, header);
        // Static checking has its own work limits. Charge only execution,
        // including host startup, to the shared editor execution budget.
        let started = Instant::now();
        let deadline = started
            + self
                .editor
                .as_ref()
                .map_or(Duration::from_secs(60), |e| e.remaining);
        let editor_mode = self.editor.as_ref().map(|e| e.meta);
        #[cfg(unix)]
        let host = {
            use crate::runtime::host::Access;
            match &self.editor {
                Some(editor) if editor.meta == MetaMode::Full => Access::Detached(&editor.build),
                Some(_) => Access::Disabled,
                None => Access::Inherit(&[]),
            }
        };
        let (outcome, location) = execute_checked_with_location(
            checked,
            EXECUTION_LIMITS,
            self.link,
            Execution::Expand {
                services: &mut services,
                deadline,
                checks: self.meta_checks,
                #[cfg(unix)]
                host,
            },
        );
        if let Some(editor) = &mut self.editor {
            editor.remaining = editor.remaining.saturating_sub(started.elapsed());
        }
        match outcome {
            ExecutionOutcome::Returned { .. } => {
                let (result, fresh) = services.finish().map_err(failure)?;
                self.fresh = fresh;
                Ok(result)
            }
            ExecutionOutcome::Aborted { reason, span, .. } => {
                Err(rejected(span, format!("transformation aborted: {reason}")))
            }
            ExecutionOutcome::Unsupported {
                feature: crate::runtime::UnsupportedFeature::ForeignCall, ..
            } if editor_mode == Some(MetaMode::Interpreted) => Err(unavailable(
                header,
                "this transformation called a foreign function. Full expansion requires a trusted project and --meta full",
            )),
            ExecutionOutcome::Stalled { .. } => {
                Err(limit(header, "transformation execution stalled"))
            }
            ExecutionOutcome::RuntimeError { error, .. }
                if error.kind == RuntimeErrorKind::HostService =>
            {
                if services.limit_exceeded() {
                    Err(limit(header, &error.message))
                } else {
                    Err(rejected(header, error.message))
                }
            }
            ExecutionOutcome::RuntimeError { error, .. }
                if error.kind == RuntimeErrorKind::ForeignHost && Instant::now() >= deadline =>
            {
                Err(limit(header, "transformation execution deadline exceeded"))
            }
            other => {
                let at = if location.is_synthetic() {
                    header
                } else {
                    location
                };
                Err(failure(super::execution_outcome((other, at)).diagnostics))
            }
        }
    }
}

fn template_token(sources: &SourceMap, mut span: Span, template: FileId) -> bool {
    while let Some((previous, header)) = sources.origin(span) {
        if header.is_some() {
            return false;
        }
        span = previous;
    }
    span.file == template
}

#[derive(Default)]
struct Snapshot {
    text: String,
    origins: Vec<Origin>,
}

impl Snapshot {
    fn copy(&mut self, sources: &SourceMap, span: Span) {
        if span.is_empty() {
            return;
        }
        let start = self.text.len();
        self.text
            .push_str(sources.span_text(span).expect("source span"));
        self.origins.push(Origin {
            range: start..self.text.len(),
            kind: OriginKind::Copied(span),
        });
    }

    fn delimiter(&mut self, text: &str, header: Span) {
        let start = self.text.len();
        self.text.push_str(text);
        self.origins.push(Origin {
            range: start..self.text.len(),
            kind: OriginKind::Generated(header),
        });
    }

    fn fragment(
        &mut self,
        sources: &mut SourceMap,
        fragment: Fragment,
        category: Category,
        header: Span,
    ) -> Result<(), CompileFailure> {
        if let Err(mut errors) = parse_fragment(header.file, &fragment.text, category) {
            let origins = fragment.segments(0, header);
            let id = sources
                .add_expanded_file(format!("<generated {category:?}>"), fragment.text, origins)
                .map_err(|e| limit(header, &e.to_string()))?;
            for e in &mut errors {
                e.primary.file = id;
                e.related.push(RelatedSpan::new(
                    header,
                    format!("expected a complete {category:?} expansion here"),
                ));
            }
            return Err(failure(errors));
        }
        // A whole operand's span starts at the inserted '('. Attribute the
        // delimiters to the header, preserving copied origins inside them.
        let expr = category == Category::Expr;
        self.delimiter(if expr { "(" } else { " " }, header);
        self.origins
            .extend(fragment.segments(self.text.len(), header));
        self.text.push_str(&fragment.text);
        // Terminate any trailing line comment before closing the operand.
        self.delimiter(if expr { "\n)" } else { "\n" }, header);
        Ok(())
    }
}

impl Fragment {
    fn segments(&self, start: usize, header: Span) -> Vec<Origin> {
        let mut parts = Vec::new();
        let mut prev = start;
        for (range, span) in &self.origins {
            let range = start + range.start..start + range.end;
            if prev < range.start {
                parts.push(Origin {
                    range: prev..range.start,
                    kind: OriginKind::Generated(header),
                });
            }
            prev = range.end;
            parts.push(Origin {
                range,
                kind: span.map_or(OriginKind::Fresh(header), OriginKind::Spliced),
            });
        }
        if prev < start + self.text.len() || parts.is_empty() {
            parts.push(Origin {
                range: prev..start + self.text.len(),
                kind: OriginKind::Generated(header),
            });
        }
        parts
    }

    fn record_generated(
        &mut self,
        sources: &mut SourceMap,
        header: Span,
    ) -> Result<(), CompileFailure> {
        let parts = self.segments(0, header);
        if parts
            .iter()
            .any(|part| !matches!(part.kind, OriginKind::Spliced(_)))
        {
            let id = sources
                .add_expanded_file(
                    "<intermediate expansion>".into(),
                    self.text.clone(),
                    parts.clone(),
                )
                .map_err(|err| limit(header, &err.to_string()))?;
            self.origins = parts
                .into_iter()
                .map(|o| {
                    let source = match o.kind {
                        OriginKind::Spliced(source) => source,
                        _ => Span::new(id, o.range.start as u32, o.range.end as u32),
                    };
                    (o.range, Some(source))
                })
                .collect();
        }
        Ok(())
    }
}
