//! Resolve the import graph before collecting declarations for the whole program.

mod bind;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::{load_file, CompileFailure, CompileStage};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::{ast, parse_source};
use crate::ids::{FileId, Span};
use crate::source::{display_name, SourceMap};
use crate::types::prelude::Prelude;

/// The file identity distinguishes different declarations with the same spelling.
/// Two routes to the same export therefore produce one candidate.
type Candidates = BTreeMap<FileId, Span>;
type Table = BTreeMap<String, Candidates>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Namespace {
    Type,
    Value,
    Module,
}

#[derive(Default)]
struct Names(BTreeMap<Namespace, Table>);

impl Names {
    fn insert(&mut self, space: Namespace, name: &str, file: FileId, span: Span) {
        self.0
            .entry(space)
            .or_default()
            .entry(name.into())
            .or_default()
            .insert(file, span);
    }

    fn get(&self, space: Namespace, name: &str) -> Option<&Candidates> {
        self.0.get(&space)?.get(name)
    }

    fn import(&mut self, import: &ast::Import, target: FileId, exports: &Names) {
        if let Some(alias) = &import.alias {
            self.insert(Namespace::Module, alias, target, import.span);
        } else {
            for (&space, table) in &exports.0 {
                for (name, candidates) in table {
                    self.0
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
) -> Result<ast::File, CompileFailure> {
    let file = parse(sources, entry)?;
    if file.imports.is_empty() {
        return Ok(file);
    }

    let span = file.span;
    // An in-memory entry can import real modules next to its supplied filename.
    let path = path.canonicalize().unwrap_or_else(|_| path.to_owned());
    let entry_dir = parent(&path).to_owned();
    let std_root = std_root.unwrap_or(&entry_dir);
    let mut ids = BTreeMap::from([(path.clone(), entry)]);
    let mut stack = vec![Module {
        file,
        path,
        targets: Vec::new(),
    }];
    let mut exports = BTreeMap::new();
    let mut prefixes = BTreeMap::new();
    let mut items = Vec::new();
    let prelude_names: BTreeSet<_> = prelude
        .type_headers
        .iter()
        .map(|ty| ty.name)
        .chain(prelude.intrinsics.iter().map(|value| value.name))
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
            let path = requested.canonicalize().map_err(|err| {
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
            })?;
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
            let target = load_file(sources, &path).map_err(|mut error| {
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
        let relative = module.path.strip_prefix(&entry_dir).unwrap_or(&module.path);
        prefixes.insert(
            file_id,
            relative
                .as_os_str()
                .as_encoded_bytes()
                .escape_ascii()
                .to_string(),
        );
        let mut visible = Names::default();
        let mut public = Names::default();
        for (import, target) in module.file.imports.iter().zip(module.targets) {
            visible.import(import, target, &exports[&target]);
            if import.exported {
                public.import(import, target, &exports[&target]);
            }
        }
        let mut declarations = module.file.items;
        for item in &mut declarations {
            let (space, name, span) = match &mut item.kind {
                ast::ItemKind::Fn(def) => (Namespace::Value, &mut def.name, def.name_span),
                ast::ItemKind::Gen(def) => (Namespace::Value, &mut def.name, def.name_span),
                ast::ItemKind::Struct(def) => (Namespace::Type, &mut def.name, def.name_span),
                ast::ItemKind::Enum(def) => (Namespace::Type, &mut def.name, def.name_span),
                ast::ItemKind::Destructor(_) | ast::ItemKind::Invalid => continue,
            };
            visible.insert(space, name, file_id, span);
            if item.exported {
                public.insert(space, name, file_id, span);
            }
            *name = format!("{}::{name}", prefixes[&file_id]);
        }
        bind::bind(&mut declarations, &visible, &exports, &prefixes)
            .map_err(|errors| CompileFailure::new(CompileStage::Collect, errors))?;
        items.extend(declarations);
        exports.insert(file_id, public);
    }
    Ok(ast::File {
        imports: Vec::new(),
        items,
        span,
    })
}
