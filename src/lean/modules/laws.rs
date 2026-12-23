//! Resolve law imports with the same module names, input tracking, and
//! publication locks as explicit Lean imports.

mod editor;

use super::{abi, cache, libraries, module_for_file, module_name, Builder, Source};
use crate::driver::CompiledProgram;
use crate::frontend::ast::{LawParam, LawParamKind};
use crate::frontend::parser::parse_law_params;
pub(crate) use editor::editor_laws;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// One record from Lean's export table. The proof driver reads fresh records.
/// The editor can also read an indexed copy and validates it the same way.
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(in crate::lean) struct Export {
    pub module: String,
    pub name: String,
    pub full_name: String,
    pub params: String,
    kinds: Vec<String>,
    selection: Option<(u32, u32)>,
}

impl Export {
    pub fn parameters(&self) -> Result<Vec<LawParam>, String> {
        let params = parse_law_params(&self.params).map_err(|e| {
            format!(
                "invalid signature for law '{}' in {}: {e}",
                self.full_name, self.module
            )
        })?;
        let declared = params.iter().map(|param| match param.kind {
            LawParamKind::Type(_) => "type",
            LawParamKind::Callable(_) => "operation",
        });
        if params.is_empty() || !declared.eq(self.kinds.iter().map(String::as_str)) {
            return Err(format!(
                "law '{}' in {} declares parameters that do not match its Lean definition",
                self.full_name, self.module
            ));
        }
        Ok(params)
    }
}

#[derive(Default)]
pub(in crate::lean) struct LawImports {
    pub(super) direct: BTreeSet<String>,
    pub(super) built: BTreeMap<String, cache::Checked>,
}

pub(in crate::lean) struct LawLoader<'a> {
    builder: Builder<'a>,
    direct: BTreeMap<String, PathBuf>,
}

impl<'a> LawLoader<'a> {
    pub fn new(program: &'a CompiledProgram) -> Self {
        let mut builder = Builder::for_program(program);
        builder.law_inputs = Some(BTreeMap::new());
        Self {
            builder,
            direct: BTreeMap::new(),
        }
    }

    /// Relative files inside a published module retain that module's
    /// identity. Private files have no public Lean import path.
    fn relative(&self, owner: &Path, import: &str) -> Result<(String, Source), String> {
        let path = owner.with_file_name(import).with_extension("lean");
        let sdk = self.builder.sdk;
        let path = sdk
            .module_path(&path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        // Sibling exports share a Proof directory. A relative import in
        // an exported .lang file belongs to that file, independent of the
        // order of exports in the package.
        let owner = sdk.module_path(owner).unwrap_or_else(|_| owner.to_owned());
        let published = self
            .builder
            .local
            .iter()
            .map(|(name, program)| {
                (
                    name.clone(),
                    program.as_path(),
                    program.with_extension("lean"),
                )
            })
            .chain(libraries(sdk).map(|(title, program)| {
                (
                    format!("SomeLang.Std.{title}"),
                    program,
                    program.with_file_name(title).with_extension("lean"),
                )
            }));
        let mut candidates = BTreeSet::new();
        for (module, program, index) in published {
            let name = if let Ok(child) = path.strip_prefix(program.with_file_name("Proof")) {
                format!("{module}.{}", module_name(child)?)
            } else if path == index {
                module
            } else {
                continue;
            };
            if owner == program {
                candidates.clear();
                candidates.insert(name);
                break;
            }
            candidates.insert(name);
        }
        if candidates.len() > 1 {
            return Err(format!(
                "multiple exports can supply '{}': {}. Import a package law by its exported path",
                path.display(),
                candidates.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }
        let name = match candidates.pop_first() {
            Some(name) => Some(name),
            None => module_for_file(sdk, &path)?,
        };
        if let Some(name) = name {
            // A longer public export can take precedence over a child of
            // another export. Never attach its module name to another file.
            let source = Source::for_module(&self.builder, &name)?
                .ok_or_else(|| format!("unknown law module '{name}'"))?;
            if source.path != path {
                return Err(format!(
                    "law module '{name}' denotes '{}', conflicting with '{}'",
                    source.path.display(),
                    path.display()
                ));
            }
            return Ok((name, source));
        }
        let name = format!("SomeLang.Local.L{:016x}", cache::hash(&path));
        Ok((
            name,
            Source {
                path,
                program: None,
            },
        ))
    }

    fn resolve(&self, owner: &Path, import: &str) -> Result<(String, Source), String> {
        if import.starts_with("./") || import.starts_with("../") {
            self.relative(owner, import)
        } else {
            let name = match import.strip_prefix('/') {
                Some(path) => {
                    let mut path = path.replace('/', ".");
                    path.get_mut(..1)
                        .filter(|head| head.as_bytes()[0].is_ascii_lowercase())
                        .ok_or_else(|| format!("invalid standard law path '{import}'"))?
                        .make_ascii_uppercase();
                    format!("SomeLang.Std.{path}")
                }
                None => format!("SomeLang.Packages.{}", import.replace('/', ".")),
            };
            let source = Source::for_module(&self.builder, &name)?
                .ok_or_else(|| format!("unknown law module '{import}'"))?;
            Ok((name, source))
        }
    }

    pub fn include(&mut self, owner: &Path, import: &str) -> Result<String, String> {
        let (name, source) = self.resolve(owner, import)?;
        let canonical = self
            .builder
            .sdk
            .module_path(&source.path)
            .map_err(|e| format!("{}: {e}", source.path.display()))?;
        for (other, path) in &self.direct {
            if *path == canonical && other != &name {
                let mut names = [other.as_str(), name.as_str()];
                names.sort();
                return Err(format!(
                    "law file '{}' is imported through both '{}' and '{}'. Use one exported path",
                    canonical.display(),
                    names[0],
                    names[1]
                ));
            }
            if other == &name && *path != canonical {
                return Err(format!(
                    "law module '{name}' refers to both '{}' and '{}'",
                    path.display(),
                    canonical.display()
                ));
            }
        }
        self.builder.ensure_source(&name, source)?;
        self.direct.insert(name.clone(), canonical);
        Ok(name)
    }

    /// Load all the direct modules in one Lean environment. Their dependencies
    /// are available to the kernel but do not become source-visible laws.
    pub fn finish(self) -> Result<(LawImports, Vec<Export>), String> {
        if self.direct.is_empty() {
            return Ok((LawImports::default(), Vec::new()));
        }
        let imports = self.builder.resolved()?;
        let metadata = abi::law_exports(
            abi::list(self.direct.keys().map(|name| abi::string(name))),
            abi::list(imports.paths.into_iter()),
        )
        .result()?
        .text();
        let exports: Vec<Export> = serde_json::from_str(&metadata)
            .map_err(|e| format!("invalid law export metadata: {e}"))?;
        // The index is advisory. Only Lean's current response reaches
        // the proof checker, even if publication fails.
        editor::publish(&self, &exports);
        Ok((
            LawImports {
                direct: self.direct.into_keys().collect(),
                built: self.builder.built,
            },
            exports,
        ))
    }
}
