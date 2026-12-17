//! Resolve the import graph before collecting declarations for the whole program.

mod bind;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::{expansion::Session, load_file, CompileFailure, CompileStage, FrontendDiagnostics};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::{ast, ParseOutput};
use crate::ids::{FileId, Span};
use crate::source::{display_name, SourceMap};
use crate::types::prelude::definitions::{OUTPUT_MODULE, OUTPUT_NAMES};
use crate::types::prelude::Prelude;

use crate::package::{sdk, ModuleOwners};
const TASK_ABI: &str = include_str!("../../std/runtime/task_abi.lang");

pub(super) fn load_module(
    sources: &mut SourceMap,
    path: &Path,
    buffer: Option<&str>,
) -> Result<FileId, Diagnostic> {
    if let Some(text) = buffer {
        return sources
            .add_file(path.to_string_lossy(), text)
            .map_err(|err| {
                Diagnostic::new(
                    super::source_error_code(&err),
                    err.to_string(),
                    Span::synthetic(),
                )
            });
    }
    load_file(sources, path)
}

fn qualified(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}::{name}")
    }
}

/// The file identity distinguishes different declarations with the same spelling.
/// Two routes to the same export therefore produce one candidate.
type Candidates = BTreeMap<FileId, Span>;
type Table = BTreeMap<String, Candidates>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Namespace {
    Type,
    Value,
    Interface,
    Module,
}

#[derive(Default)]
struct Names {
    by_namespace: BTreeMap<Namespace, Table>,
    selectors: BTreeMap<String, BTreeSet<String>>,
}

impl Names {
    fn insert(&mut self, space: Namespace, name: &str, file: FileId, span: Span) {
        self.by_namespace
            .entry(space)
            .or_default()
            .entry(name.into())
            .or_default()
            .insert(file, span);
    }

    fn get(&self, space: Namespace, name: &str) -> Option<&Candidates> {
        self.by_namespace.get(&space)?.get(name)
    }

    fn import(&mut self, import: &ast::Import, target: FileId, exports: &Names) {
        if let Some(alias) = &import.alias {
            self.insert(Namespace::Module, alias, target, import.span);
        } else {
            for (selector, functions) in &exports.selectors {
                self.selectors
                    .entry(selector.clone())
                    .or_default()
                    .extend(functions.iter().cloned());
            }
            for (&space, table) in &exports.by_namespace {
                for (name, candidates) in table {
                    self.by_namespace
                        .entry(space)
                        .or_default()
                        .entry(name.clone())
                        .or_default()
                        .extend(candidates);
                }
            }
        }
    }
}

struct Module {
    file: ast::File,
    path: PathBuf,
    /// One resolved edge for each import processed so far.
    targets: Vec<FileId>,
}

impl Module {
    fn new(file: ast::File, path: PathBuf) -> Self {
        Self {
            file,
            path,
            targets: Vec::new(),
        }
    }
}

/// Never bind incomplete headers or unexpanded placeholders.
fn admit_module(
    parsed: ParseOutput,
    diagnostics: &mut FrontendDiagnostics,
) -> Result<ast::File, CompileFailure> {
    if !parsed.declarations_valid || !parsed.sites.is_empty() {
        return Err(CompileFailure::new(CompileStage::Parse, parsed.diagnostics));
    }
    diagnostics.record(CompileStage::Parse, parsed.diagnostics);
    Ok(parsed.file)
}

fn prepare_module(
    session: &mut Session<'_>,
    sources: &mut SourceMap,
    path: &Path,
    sdk: &sdk::Sdk,
    diagnostics: &mut FrontendDiagnostics,
    import: Option<Span>,
) -> Result<ast::File, CompileFailure> {
    let source = match session.completed.get(path) {
        Some(&file) => Ok(file),
        None => {
            let buffer = session
                .editor
                .as_ref()
                .and_then(|editor| editor.buffers.get(path))
                .map(String::as_str)
                .or_else(|| sdk.bundle.and_then(|bundle| bundle.text(path)));
            load_module(sources, path, buffer)
                .map_err(|error| CompileFailure::new(CompileStage::Source, vec![error]))
        }
    };
    let mut parsed = source.and_then(|file| {
        let parsed = session.prepare(sources, file, path, diagnostics.first.is_none());
        if let Some(span) = import {
            let target = parsed.as_ref().map_or(file, |p| p.file.span.file);
            session.record_import(span, target);
        }
        parsed
    });
    if let Some(span) = import {
        let errors = match &mut parsed {
            Ok(module) => &mut module.diagnostics,
            Err(failure) => &mut failure.diagnostics,
        };
        for diagnostic in errors {
            if diagnostic.primary.is_synthetic() {
                diagnostic.primary = span;
            } else {
                diagnostic
                    .related
                    .push(crate::diagnostic::RelatedSpan::new(span, "imported here"));
            }
        }
    }
    admit_module(parsed?, diagnostics)
}

fn name_error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(DiagnosticCode::Type(TypeCode::UnknownName), message, span)
}

fn parent(path: &Path) -> &Path {
    path.parent().unwrap_or(Path::new("."))
}

/// Navigation and compilation must honor the same package exports and open
/// buffers, including files which have never existed on disk.
pub(super) fn import_path(
    packages: &crate::package::Packages,
    importer: &Path,
    name: &str,
    buffers: Option<&BTreeMap<PathBuf, String>>,
) -> Result<PathBuf, String> {
    let requested = packages.resolve_import(name, parent(importer))?;
    packages.sdk.module_path(&requested).or_else(|err| {
        if let Some(buffers) = buffers {
            let path = super::editor::normalize_path(&requested);
            if buffers.contains_key(&path) {
                return Ok(path);
            }
        }
        Err(format!(
            "cannot resolve import '{name}' at '{}': {err}",
            display_name(&requested.to_string_lossy())
        ))
    })
}

pub(super) fn load(
    sources: &mut SourceMap,
    entry: FileId,
    path: &Path,
    session: &mut Session<'_>,
    prelude: &Prelude,
    packages: &mut crate::package::Packages,
    diagnostics: &mut FrontendDiagnostics,
) -> Result<(ast::File, bool, ModuleOwners), CompileFailure> {
    // An in-memory entry can import real modules next to its supplied filename.
    let path = path
        .canonicalize()
        .or_else(|_| std::path::absolute(path))
        .unwrap_or_else(|_| path.to_owned());
    let parsed = session.prepare(sources, entry, &path, true)?;
    let file = admit_module(parsed, diagnostics)?;
    let span = file.span;
    let entry = span.file;
    let mut uses_interfaces = false;
    let single_entry = file.imports.is_empty();
    let sdk = packages.sdk.clone();
    let entry_dir = parent(&path).to_owned();
    let mut owners = ModuleOwners::default();
    let output_path = sdk.prelude(sdk::OUTPUT);
    let default_path = sdk.prelude(sdk::CLONE);
    let mut ids = BTreeMap::from([(path.clone(), entry)]);
    let mut stack = vec![Module::new(file, path)];
    // Bind the default library as ordinary source. Its exported names have lower
    // priority than explicit imports. A program that never uses its declarations
    // keeps the normal non-interface compilation path.
    let default_id = if let Some(&id) = ids.get(&default_path) {
        id
    } else {
        let file = prepare_module(session, sources, &default_path, &sdk, diagnostics, None)?;
        let id = file.span.file;
        stack.push(Module::new(file, default_path.clone()));
        ids.insert(default_path.clone(), id);
        id
    };
    let mut default_items = Vec::new();
    let mut needs_defaults = default_id == entry;
    let mut needs_output = false;
    let mut exports = BTreeMap::new();
    let mut prefixes = BTreeMap::new();
    let mut items = Vec::new();
    let prelude_names: BTreeSet<_> = prelude
        .type_headers
        .iter()
        .map(|ty| ty.name)
        .chain(prelude.intrinsics.iter().map(|value| value.name))
        .chain(OUTPUT_NAMES)
        .chain(
            crate::types::prelude::source_declarations()
                .items
                .iter()
                .filter_map(|item| match &item.kind {
                    ast::ItemKind::Marker(m) => Some(m.name.as_str()),
                    ast::ItemKind::Interface(i) => Some(i.function.name.as_str()),
                    ast::ItemKind::InterfaceAlias(a) => Some(a.name.as_str()),
                    _ => None,
                }),
        )
        .collect();

    // A finished module already has its export table. Every other known
    // module is on this DFS stack, so an edge to it closes a cycle.
    while let Some(module) = stack.last_mut() {
        if let Some(import) = module.file.imports.get(module.targets.len()) {
            if let Some(alias) = import.alias.as_deref() {
                if prelude_names.contains(alias) {
                    return Err(CompileFailure::new(
                        CompileStage::Collect,
                        vec![name_error(
                            import.span,
                            format!("module alias `{alias}` is reserved by the prelude"),
                        )],
                    ));
                }
            }
            let import_error = |message: String| {
                CompileFailure::new(
                    CompileStage::Collect,
                    vec![name_error(import.span, message)],
                )
            };
            let path = import_path(
                packages,
                &module.path,
                &import.path,
                session.editor.as_ref().map(|editor| editor.buffers),
            )
            .map_err(import_error)?;
            if let Some(&target) = ids.get(&path) {
                session.record_import(import.span, target);
                needs_defaults |= target == default_id;
                if !exports.contains_key(&target) {
                    let mut error = name_error(
                        import.span,
                        format!(
                            "import cycle through '{}'",
                            display_name(&path.to_string_lossy())
                        ),
                    );
                    for ancestor in stack[..stack.len() - 1]
                        .iter()
                        .skip_while(|ancestor| ancestor.file.span.file != target)
                    {
                        let edge = &ancestor.file.imports[ancestor.targets.len() - 1];
                        error = error.with_related(edge.span, "imported along this cycle");
                    }
                    return Err(CompileFailure::new(CompileStage::Collect, vec![error]));
                }
                module.targets.push(target);
                continue;
            }
            let file = prepare_module(
                session,
                sources,
                &path,
                &sdk,
                diagnostics,
                Some(import.span),
            )?;
            let target = file.span.file;
            ids.insert(path.clone(), target);
            module.targets.push(target);
            stack.push(Module::new(file, path));
            continue;
        }

        let module = stack.pop().expect("module on stack");
        packages.visit(&module.path);
        let file_id = module.file.span.file;
        owners.record(file_id, &module.path, packages, &entry_dir);
        let is_output = module.path == output_path;
        // A copied SDK can use the compiler's private ABI. A custom module
        // at the same path retains ordinary C linkage for its declarations.
        let task_abi = module.path.ends_with("task_abi.lang")
            && sources
                .text(file_id)
                .is_some_and(|text| text.lines().eq(TASK_ABI.lines()));
        let relative = module.path.strip_prefix(&entry_dir).unwrap_or(&module.path);
        prefixes.insert(
            file_id,
            if file_id == default_id {
                "<default-prelude>".into()
            } else if is_output {
                OUTPUT_MODULE.into()
            } else if single_entry && file_id == entry {
                String::new()
            } else {
                relative
                    .as_os_str()
                    .as_encoded_bytes()
                    .escape_ascii()
                    .to_string()
            },
        );
        let mut visible = Names::default();
        for item in &crate::types::prelude::source_declarations().items {
            if let ast::ItemKind::Interface(op) = &item.kind {
                if let Some(selector) = &op.function.selector {
                    visible
                        .selectors
                        .entry(selector.name.clone())
                        .or_default()
                        .insert(op.function.name.clone());
                }
            }
        }
        let mut public = Names::default();
        for (import, target) in module.file.imports.iter().zip(module.targets) {
            visible.import(import, target, &exports[&target]);
            if import.exported {
                public.import(import, target, &exports[&target]);
            }
        }
        let mut declarations = module.file.items;
        for item in &mut declarations {
            let selector = match &item.kind {
                ast::ItemKind::Fn(f) => f.selector.as_ref().map(|s| (&f.name, s)),
                ast::ItemKind::Interface(op) => op
                    .function
                    .selector
                    .as_ref()
                    .map(|s| (&op.function.name, s)),
                ast::ItemKind::Gen(g) => g.selector.as_ref().map(|s| (&g.name, s)),
                _ => None,
            };
            if let Some((name, selector)) = selector {
                let canonical = qualified(&prefixes[&file_id], name);
                visible
                    .selectors
                    .entry(selector.name.clone())
                    .or_default()
                    .insert(canonical.clone());
                if item.exported {
                    public
                        .selectors
                        .entry(selector.name.clone())
                        .or_default()
                        .insert(canonical);
                }
            }
            let (space, name, span) = match &mut item.kind {
                ast::ItemKind::Interface(def) => {
                    let f = &mut def.function;
                    visible.insert(Namespace::Interface, &f.name, file_id, f.name_span);
                    if item.exported {
                        public.insert(Namespace::Interface, &f.name, file_id, f.name_span);
                    }
                    (Namespace::Value, &mut f.name, f.name_span)
                }
                ast::ItemKind::Marker(def) => (Namespace::Interface, &mut def.name, def.name_span),
                ast::ItemKind::InterfaceAlias(def) => {
                    (Namespace::Interface, &mut def.name, def.name_span)
                }
                ast::ItemKind::Fn(def) => {
                    if let Some(binding) = &mut def.foreign {
                        binding.runtime = task_abi;
                    }
                    (Namespace::Value, &mut def.name, def.name_span)
                }
                ast::ItemKind::Gen(def) => (Namespace::Value, &mut def.name, def.name_span),
                ast::ItemKind::Struct(def) => (Namespace::Type, &mut def.name, def.name_span),
                ast::ItemKind::Enum(def) => (Namespace::Type, &mut def.name, def.name_span),
                ast::ItemKind::Impl(_)
                | ast::ItemKind::MarkerImpl(_)
                | ast::ItemKind::Destructor(_)
                | ast::ItemKind::Invalid => continue,
            };
            if !is_output && space == Namespace::Value && OUTPUT_NAMES.contains(&name.as_str()) {
                return Err(CompileFailure::new(
                    CompileStage::Collect,
                    vec![name_error(
                        span,
                        format!("value name `{name}` is reserved by the prelude"),
                    )],
                ));
            }
            visible.insert(space, name, file_id, span);
            if crate::frontend::interfaces::frames::reserved(name) {
                return Err(CompileFailure::new(
                    CompileStage::Collect,
                    vec![name_error(
                        span,
                        format!("name `{name}` is reserved by the prelude"),
                    )],
                ));
            }
            if item.exported {
                public.insert(space, name, file_id, span);
            }
            *name = qualified(&prefixes[&file_id], name);
        }
        let (uses, body_errors) = bind::bind(
            &mut declarations,
            &visible,
            &exports,
            &prefixes,
            exports.get(&default_id),
        )
        .map_err(|errors| CompileFailure::new(CompileStage::Collect, errors))?;
        diagnostics.record(CompileStage::Collect, body_errors);
        needs_output |= uses.output;
        needs_defaults |= uses.defaults;
        if file_id == default_id {
            default_items = declarations;
        } else {
            uses_interfaces |= uses.interfaces;
            items.extend(declarations);
        }
        exports.insert(file_id, public);
        if stack.is_empty() && needs_output && !ids.contains_key(&output_path) {
            let file = prepare_module(session, sources, &output_path, &sdk, diagnostics, None)?;
            let id = file.span.file;
            stack.push(Module::new(file, output_path.clone()));
            ids.insert(output_path.clone(), id);
        }
    }
    if needs_defaults {
        uses_interfaces = true;
        items.extend(default_items);
    }
    Ok((
        ast::File {
            imports: Vec::new(),
            items,
            span,
        },
        uses_interfaces,
        owners,
    ))
}
