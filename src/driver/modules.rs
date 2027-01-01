//! Resolve the import graph before collecting declarations for the whole program.

mod bind;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::{expansion::Session, load_file, CompileFailure, CompileStage, FrontendDiagnostics};
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::frontend::{assumption::AssumptionKind, ast, ParseOutput};
use crate::ids::{FileId, Span};
use crate::source::{display_name, SourceMap};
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

pub(super) fn qualified(prefix: &str, name: &str) -> String {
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

#[derive(Debug, Default)]
struct Names {
    by_namespace: BTreeMap<Namespace, Table>,
    selectors: BTreeMap<String, BTreeSet<String>>,
    overloaded: BTreeSet<String>,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum ProofSymbol {
    Type,
    Function,
    Interface,
}

/// Resolve proof references in their source module. Keep the original
/// tables only for programs with source proofs. A private declaration sees
/// its module's imports while a client sees only public exports.
#[derive(Debug, Default)]
pub(super) struct ProofNames {
    local: BTreeMap<FileId, Names>,
    exports: BTreeMap<FileId, Names>,
    defaults: Vec<FileId>,
}

impl super::CompiledProgram {
    /// Imported law signatures name interfaces and callback argument types
    /// in the module that introduced the law, including across re-exports.
    pub(crate) fn bind_law_params(
        &self,
        file: FileId,
        params: &mut [ast::LawParam],
    ) -> Result<(), String> {
        for param in params.iter_mut() {
            let ast::LawParamKind::Type(bounds) = &mut param.kind else {
                continue;
            };
            for term in bounds {
                let path = &mut term.path.segments;
                let name = path
                    .iter()
                    .map(|s| s.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                let canonical = self.proof_name(file, &name, ProofSymbol::Interface)?;
                path.truncate(1);
                path[0].name = canonical;
            }
        }
        let names = &self.proof_names;
        let visible = names
            .local
            .get(&file)
            .ok_or("missing source scope for law signature")?;
        let defaults: Vec<_> = names
            .defaults
            .iter()
            .filter_map(|id| names.exports.get(id).map(|e| (*id, e)))
            .collect();
        bind::law_types(
            visible,
            &names.exports,
            &self.module_prefixes,
            &defaults,
            params,
        )
    }

    pub(crate) fn proof_name(
        &self,
        file: FileId,
        name: &str,
        kind: ProofSymbol,
    ) -> Result<String, String> {
        use crate::frontend::token::PrimitiveType;
        let names = &self.proof_names;
        let visible = names
            .local
            .get(&file)
            .ok_or("missing source scope for proof")?;
        let defaults: Vec<_> = names
            .defaults
            .iter()
            .filter_map(|id| names.exports.get(id).map(|e| (*id, e)))
            .collect();
        let space = match kind {
            ProofSymbol::Type => Namespace::Type,
            ProofSymbol::Function => Namespace::Value,
            ProofSymbol::Interface => Namespace::Interface,
        };
        if let Some(bound) = bind::proof_name(
            visible,
            &names.exports,
            &self.module_prefixes,
            &defaults,
            name,
            space,
        )? {
            return Ok(bound);
        }
        let prelude = match kind {
            ProofSymbol::Type => {
                PrimitiveType::ALL.iter().any(|ty| ty.as_str() == name)
                    || self.definitions.type_def_id(name).is_some_and(|id| {
                        self.definitions
                            .type_def(id)
                            .is_some_and(|ty| ty.span.is_synthetic())
                    })
            }
            ProofSymbol::Function => self
                .definitions
                .value(name)
                .is_some_and(|f| f.span.is_synthetic()),
            ProofSymbol::Interface => crate::types::prelude::source_declarations()
                .items
                .iter()
                .any(|item| match &item.kind {
                    ast::ItemKind::Marker(def) => def.name == name,
                    ast::ItemKind::Interface(def) => def.function.name == name,
                    ast::ItemKind::InterfaceAlias(def) => def.name == name,
                    _ => false,
                }),
        };
        if prelude {
            Ok(name.to_owned())
        } else {
            let what = match kind {
                ProofSymbol::Type => "type",
                ProofSymbol::Function => "function",
                ProofSymbol::Interface => "interface",
            };
            Err(format!("unknown {what} '{name}' in proof"))
        }
    }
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
            self.overloaded.extend(exports.overloaded.iter().cloned());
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

// Only functions with the same dot selector can share a value name.
// Selector validation checks receiver overlap after binding the parameter types.
fn selector_overloads(
    items: &[ast::Item],
    prelude: &Prelude,
) -> Result<BTreeSet<String>, Diagnostic> {
    let mut first = BTreeMap::new();
    let mut overloaded = BTreeSet::new();
    for item in items {
        let (name, span, selector) = match &item.kind {
            ast::ItemKind::Fn(f) => (&f.name, f.name_span, f.selector.as_ref()),
            ast::ItemKind::Gen(g) => (&g.name, g.name_span, g.selector.as_ref()),
            ast::ItemKind::Interface(op) => (&op.function.name, op.function.name_span, None),
            _ => continue,
        };
        let selector = selector.map(|s| &s.name);
        let Some(&(previous, original)) = first.get(name) else {
            first.insert(name, (span, selector));
            continue;
        };
        if original != selector {
            return Err(Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("duplicate value name `{name}`"),
                span,
            )
            .with_related(previous, "first declaration of this name"));
        }
        if selector.is_some() {
            if prelude.intrinsic_by_name(name).is_some()
                || crate::frontend::interfaces::reserved(name)
            {
                return Err(name_error(
                    span,
                    format!("value name `{name}` is reserved by the prelude"),
                ));
            }
            overloaded.insert(name.clone());
        }
    }
    Ok(overloaded)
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
                .or_else(|| sdk.bundled(path).and_then(|bundle| bundle.text(path)));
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

pub(super) struct Loaded {
    pub file: ast::File,
    pub shadowed_assumptions: BTreeSet<(Span, AssumptionKind)>,
    pub proof_modules: BTreeMap<FileId, ast::ProofModule>,
    pub proof_names: ProofNames,
    pub proof_defaults: Vec<ast::Item>,
    pub uses_interfaces: bool,
    pub owners: ModuleOwners,
    pub prefixes: BTreeMap<FileId, String>,
}

pub(super) fn load(
    sources: &mut SourceMap,
    entry: FileId,
    path: &Path,
    session: &mut Session<'_>,
    prelude: &Prelude,
    packages: &mut crate::package::Packages,
    diagnostics: &mut FrontendDiagnostics,
) -> Result<Loaded, CompileFailure> {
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
    let mut shadowed_assumptions = BTreeSet::new();
    let single_entry = file.imports.is_empty();
    let sdk = packages.sdk.clone();
    let entry_dir = parent(&path).to_owned();
    let mut owners = ModuleOwners::default();
    let mut ids = BTreeMap::from([(path.clone(), entry)]);
    let mut stack = vec![Module::new(file, path)];
    // Default modules supply lower-priority names. Only include a module
    // in the program if it is imported or one of its names is used.
    let mut defaults = BTreeMap::new();
    for (prefix, path) in sdk.defaults() {
        let id = if let Some(&id) = ids.get(&path) {
            id
        } else {
            let file = prepare_module(session, sources, &path, &sdk, diagnostics, None)?;
            let id = file.span.file;
            stack.push(Module::new(file, path.clone()));
            ids.insert(path, id);
            id
        };
        defaults.insert(id, prefix);
    }
    let mut default_items = BTreeMap::new();
    let mut used = BTreeSet::from([entry]);
    let mut operators = BTreeMap::new();
    let mut exports = BTreeMap::new();
    let mut proof_modules = BTreeMap::new();
    let mut proof_names = ProofNames::default();
    let mut prefixes = BTreeMap::new();
    let mut items = Vec::new();
    let prelude_names: BTreeSet<_> = prelude
        .type_headers
        .iter()
        .map(|ty| ty.name)
        .chain(prelude.intrinsics.iter().map(|value| value.name))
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
                used.insert(target);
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
        // A copied SDK can use the compiler's private ABI. A custom module
        // at the same path retains ordinary C linkage for its declarations.
        let task_abi = module.path.ends_with("task_abi.lang")
            && sources
                .text(file_id)
                .is_some_and(|text| text.lines().eq(TASK_ABI.lines()));
        let relative = module.path.strip_prefix(&entry_dir).unwrap_or(&module.path);
        prefixes.insert(
            file_id,
            if let Some(&prefix) = defaults.get(&file_id) {
                prefix.into()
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
        let mut proofs = module.file.proofs;
        for (import, target) in module.file.imports.into_iter().zip(module.targets) {
            visible.import(&import, target, &exports[&target]);
            if import.exported {
                public.import(&import, target, &exports[&target]);
            }
            proofs.imports.push((import, target));
        }
        proof_modules.insert(file_id, proofs);
        let mut declarations = module.file.items;
        let overloaded = selector_overloads(&declarations, prelude)
            .map_err(|error| CompileFailure::new(CompileStage::Collect, vec![error]))?;
        for (index, item) in declarations.iter_mut().enumerate() {
            let selector = match &mut item.kind {
                ast::ItemKind::Fn(f) => f.selector.as_ref().map(|s| (&mut f.name, s)),
                ast::ItemKind::Interface(op) => op
                    .function
                    .selector
                    .as_ref()
                    .map(|s| (&mut op.function.name, s)),
                ast::ItemKind::Gen(g) => g.selector.as_ref().map(|s| (&mut g.name, s)),
                _ => None,
            };
            // Symbols have one declaration even if the default library is
            // otherwise unused. A dot selector follows ordinary visibility.
            if let Some((op, span)) = selector
                .as_ref()
                .and_then(|(_, s)| s.operator.map(|op| (op, s.name_span)))
            {
                if let Some(previous) = operators.insert(op, span) {
                    let diagnostic = Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        format!("duplicate operator selector `{}`", op.spelling()),
                        span,
                    )
                    .with_related(previous, "first declaration")
                    .with_note("use impl to supply the operation for new operand types");
                    return Err(CompileFailure::new(CompileStage::Collect, vec![diagnostic]));
                }
            } else if let Some((name, selector)) = selector {
                // Give each overload its own identity before exporting candidates.
                if overloaded.contains(name) {
                    visible.overloaded.insert(name.clone());
                    if item.exported {
                        public.overloaded.insert(name.clone());
                    }
                    *name = format!("<selector:{name}:{index}>");
                }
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
            visible.insert(space, name, file_id, span);
            if crate::frontend::interfaces::reserved(name) {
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
        let default_names: Vec<_> = defaults
            .keys()
            .filter_map(|id| exports.get(id).map(|names| (*id, names)))
            .collect();
        let (uses, body_errors) = bind::bind(
            &mut declarations,
            &visible,
            &exports,
            &prefixes,
            &default_names,
        )
        .map_err(|errors| CompileFailure::new(CompileStage::Collect, errors))?;
        diagnostics.record(CompileStage::Collect, body_errors);
        used.extend(uses.defaults);
        shadowed_assumptions.extend(uses.shadowed_assumptions);
        let proofs = &proof_modules[&file_id];
        if proofs.has_declarations() {
            visible.selectors.clear();
            proof_names.local.insert(file_id, visible);
        }
        if defaults.contains_key(&file_id) {
            default_items.insert(file_id, declarations);
        } else {
            uses_interfaces |= uses.interfaces;
            items.extend(declarations);
        }
        exports.insert(file_id, public);
    }
    let mut proof_defaults = Vec::new();
    for (id, declarations) in default_items {
        if used.contains(&id) {
            uses_interfaces = true;
            items.extend(declarations);
        } else if !proof_names.local.is_empty() {
            // A law may request a prelude interface that is unused at runtime.
            proof_defaults.extend(declarations);
        }
    }
    if !proof_names.local.is_empty() {
        proof_names.exports = exports;
        proof_names.defaults = defaults.into_keys().collect();
    }
    Ok(Loaded {
        shadowed_assumptions,
        file: ast::File {
            imports: Vec::new(),
            items,
            proofs: Default::default(),
            span,
        },
        proof_modules,
        proof_names,
        proof_defaults,
        uses_interfaces,
        owners,
        prefixes,
    })
}
