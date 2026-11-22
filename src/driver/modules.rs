//! Resolve the import graph before collecting declarations for the whole program.

mod bind;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::{load_file, CompileFailure, CompileStage};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::{ast, parse_source};
use crate::ids::{FileId, Span};
use crate::source::{display_name, SourceMap};
use crate::types::prelude::definitions::{OUTPUT_MODULE, OUTPUT_NAMES};
use crate::types::prelude::Prelude;

const LIBRARY_ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/std");
const TASK_ABI: &str = include_str!("../../std/task_abi.lang");

// Keep implicit prelude functions available when the compiler binary is moved.
fn bundled_source(path: &Path) -> Option<&'static str> {
    match path.strip_prefix(LIBRARY_ROOT).ok()?.to_str()? {
        "output.lang" => Some(include_str!("../../std/output.lang")),
        "task_abi.lang" => Some(TASK_ABI),
        "wait_handle.lang" => Some(include_str!("../../std/wait_handle.lang")),
        "test_output.lang" => Some(include_str!("../../std/test_output.lang")),
        "digits.lang" => Some(include_str!("../../std/digits.lang")),
        "io_bytes.lang" => Some(include_str!("../../std/io_bytes.lang")),
        "io_error.lang" => Some(include_str!("../../std/io_error.lang")),
        _ => None,
    }
}

fn load_module(sources: &mut SourceMap, path: &Path) -> Result<FileId, Diagnostic> {
    if let Some(text) = bundled_source(path) {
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

fn parse(sources: &SourceMap, file: FileId) -> Result<ast::File, CompileFailure> {
    let parsed = parse_source(file, sources.text(file).expect("loaded source"));
    if parsed.has_errors() {
        Err(CompileFailure::new(CompileStage::Parse, parsed.diagnostics))
    } else {
        Ok(parsed.file)
    }
}

fn name_error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(DiagnosticCode::Type(TypeCode::UnknownName), message, span)
}

fn parent(path: &Path) -> &Path {
    path.parent().unwrap_or(Path::new("."))
}

pub(super) fn load(
    sources: &mut SourceMap,
    entry: FileId,
    path: &Path,
    std_root: Option<&Path>,
    prelude: &Prelude,
) -> Result<(ast::File, bool), CompileFailure> {
    let file = parse(sources, entry)?;
    let mut uses_interfaces = false;
    let single_entry = file.imports.is_empty();
    let test_output = prelude.intrinsic_by_name("test_emit").is_some();

    let span = file.span;
    // An in-memory entry can import real modules next to its supplied filename.
    let path = path.canonicalize().unwrap_or_else(|_| path.to_owned());
    let entry_dir = parent(&path).to_owned();
    let output_name = if test_output { "test_output.lang" } else { "output.lang" };
    let output_path = std_root
        .and_then(|root| root.join(output_name).canonicalize().ok())
        .unwrap_or_else(|| Path::new(LIBRARY_ROOT).join(output_name));
    let std_root = std_root.unwrap_or(&entry_dir);
    let mut ids = BTreeMap::from([(path.clone(), entry)]);
    let mut stack = vec![Module {
        file,
        path,
        targets: Vec::new(),
    }];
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
        .chain(["Iterator", "next"])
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
            let base = if import.absolute {
                std_root
            } else {
                parent(&module.path)
            };
            let requested = base.join(&import.path).with_extension("lang");
            let path = if bundled_source(&requested).is_some() {
                requested.clone()
            } else {
                requested.canonicalize().map_err(|err| {
                    CompileFailure::new(
                        CompileStage::Collect,
                        vec![name_error(
                            import.span,
                            format!(
                                "cannot resolve import '{}': {err}",
                                display_name(&requested.to_string_lossy())
                            ),
                        )],
                    )
                })?
            };
            if let Some(&target) = ids.get(&path) {
                if !exports.contains_key(&target) {
                    let mut error = name_error(
                        import.span,
                        format!(
                            "import cycle through '{}'",
                            display_name(&requested.to_string_lossy())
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
            let target = load_module(sources, &path).map_err(|mut error| {
                error.primary = import.span;
                CompileFailure::new(CompileStage::Source, vec![error])
            })?;
            let file = parse(sources, target).map_err(|mut failure| {
                for diagnostic in &mut failure.diagnostics {
                    diagnostic.related.push(crate::diagnostic::RelatedSpan::new(
                        import.span,
                        "imported here",
                    ));
                }
                failure
            })?;
            ids.insert(path.clone(), target);
            module.targets.push(target);
            stack.push(Module {
                file,
                path,
                targets: Vec::new(),
            });
            continue;
        }

        let module = stack.pop().expect("module on stack");
        let file_id = module.file.span.file;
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
            if is_output {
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
                    visible.selectors.entry(selector.name.clone()).or_default().insert(op.function.name.clone());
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
                ast::ItemKind::Interface(op) => op.function.selector.as_ref().map(|s| (&op.function.name, s)),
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
                ast::ItemKind::Impl(_) | ast::ItemKind::Destructor(_) | ast::ItemKind::Invalid => {
                    continue
                }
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
                return Err(CompileFailure::new(CompileStage::Collect, vec![name_error(span, format!("name `{name}` is reserved by the prelude"))]));
            }
            if item.exported {
                public.insert(space, name, file_id, span);
            }
            *name = qualified(&prefixes[&file_id], name);
        }
        needs_output |= bind::bind(
            &mut declarations,
            &visible,
            &exports,
            &prefixes,
            test_output,
            &mut uses_interfaces,
        )
        .map_err(|errors| CompileFailure::new(CompileStage::Collect, errors))?;
        items.extend(declarations);
        exports.insert(file_id, public);
        if stack.is_empty() && needs_output && !ids.contains_key(&output_path) {
            let id = load_module(sources, &output_path)
                .map_err(|err| CompileFailure::new(CompileStage::Source, vec![err]))?;
            ids.insert(output_path.clone(), id);
            stack.push(Module {
                file: parse(sources, id)?,
                path: output_path.clone(),
                targets: Vec::new(),
            });
        }
    }
    Ok((ast::File {
        imports: Vec::new(),
        items,
        span,
    }, uses_interfaces))
}
