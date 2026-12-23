//! Local package manifests and the public module names used by the driver.

pub(crate) mod proof;
pub(crate) mod sdk;

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::ids::FileId;
use crate::native::NativeTarget;

pub(crate) const MANIFEST: &str = "some.toml";

#[derive(Debug, Clone, Copy, Default)]
pub(crate) enum PackageSource {
    #[default]
    Local,
    LocalSdk,
    Bundled(&'static sdk::Bundle),
}

impl PackageSource {
    fn path(self, path: &Path) -> Result<PathBuf, String> {
        match self {
            Self::Local | Self::LocalSdk => canonical(path),
            Self::Bundled(bundle) => {
                let root = Path::new(bundle.root);
                member(root, path.strip_prefix(root).map_err(|e| e.to_string())?)
            }
        }
    }

    fn load(self, path: &Path) -> Result<Manifest, String> {
        match self {
            Self::Local | Self::LocalSdk => Manifest::load(path),
            Self::Bundled(bundle) => Manifest::parse(
                path,
                bundle
                    .text(path)
                    .ok_or_else(|| format!("missing bundled manifest '{}'", path.display()))?,
            ),
        }
    }
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    manifest_version: u32,
    package: Package,
    project: Option<Entries>,
    #[serde(default)]
    proof: proof::Settings,
    some: Option<Exports>,
    #[serde(default)]
    dependencies: BTreeMap<String, Dependency>,
    #[serde(default)]
    native: Native,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Project,
    Library,
    Stdlib,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Package {
    name: String,
    kind: Kind,
    #[serde(default = "current_directory")]
    root: PathBuf,
}

fn current_directory() -> PathBuf {
    ".".into()
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entries {
    default: Option<String>,
    entries: BTreeMap<String, PathBuf>,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Exports {
    exports: BTreeMap<String, PathBuf>,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Dependency {
    path: PathBuf,
}

#[derive(Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Native {
    #[serde(default)]
    cmake: Vec<CmakeTarget>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CmakeTarget {
    #[serde(skip)]
    pub source: PackageSource,
    #[serde(skip)]
    pub package_root: PathBuf,
    #[serde(skip)]
    pub ffi_package: usize,
    pub path: PathBuf,
    pub target: String,
    #[serde(default)]
    when: When,
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct When {
    os: Option<Vec<String>>,
    arch: Option<Vec<String>>,
}

impl CmakeTarget {
    fn matches(&self, target: NativeTarget) -> bool {
        self.when.os.as_ref().is_none_or(|os| {
            os.iter().any(|o| match o.as_str() {
                "darwin" => target.is_darwin(),
                name => name == target.os(),
            })
        }) && self.when.arch.as_ref().is_none_or(|arch| {
            arch.iter()
                .any(|a| a == target.arch() || (a == "aarch64" && target.arch() == "arm64"))
        })
    }
}

fn member(root: &Path, path: &Path) -> Result<PathBuf, String> {
    let mut relative = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::Normal(name) => relative.push(name),
            Component::ParentDir if relative.pop() => {}
            _ => {
                return Err(format!(
                    "expected a path inside the package, got '{}'",
                    path.display()
                ))
            }
        }
    }
    Ok(root.join(relative))
}

fn source(root: &Path, path: &Path) -> Result<PathBuf, String> {
    if path.extension().is_none_or(|ext| ext != "lang") {
        return Err(format!("expected a .lang source, got '{}'", path.display()));
    }
    member(root, path)
}

fn name_valid(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

impl Manifest {
    fn load(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(path, &text)
    }

    fn parse(path: &Path, text: &str) -> Result<Self, String> {
        let manifest: Self =
            toml::from_str(text).map_err(|e| format!("{}: {e}", path.display()))?;
        manifest
            .resolve(path.parent().unwrap())
            .map_err(|e| format!("{}: {e}", path.display()))
    }

    fn resolve(mut self, dir: &Path) -> Result<Self, String> {
        if self.manifest_version != 1 {
            return Err(format!(
                "unsupported manifest_version {}",
                self.manifest_version
            ));
        }
        if !self.package.name.split('.').all(name_valid) {
            return Err("invalid package.name".into());
        }
        let root = member(dir, &self.package.root)?;
        if self.package.kind == Kind::Project && self.project.is_none() {
            return Err("project.entries is required for projects".into());
        }
        if let Some(project) = &mut self.project {
            if self.package.kind == Kind::Stdlib {
                return Err("project.entries is invalid for a standard library package".into());
            }
            if self.package.kind == Kind::Project && self.some.is_some() {
                return Err("only library and stdlib packages can export modules".into());
            }
            if project.entries.is_empty() {
                return Err("project.entries is empty".into());
            }
            for (key, path) in &mut project.entries {
                if !name_valid(key) {
                    return Err(format!("invalid entry name '{key}'"));
                }
                *path = source(&root, path)?;
            }
            if let Some(name) = &project.default {
                if !project.entries.contains_key(name) {
                    return Err(format!("unknown project.default '{name}'"));
                }
            }
        }
        self.proof.validate(&self)?;
        if let Some(some) = &mut self.some {
            for (name, path) in &mut some.exports {
                if self.package.kind == Kind::Library && name.starts_with('/') {
                    return Err(format!(
                        "module export '{name}' is reserved for the standard library"
                    ));
                }
                if self.package.kind == Kind::Stdlib && !name.starts_with('/') {
                    return Err(format!(
                        "standard library export '{name}' must start with '/'"
                    ));
                }
                let valid = name
                    .strip_prefix('/')
                    .unwrap_or(name)
                    .split('/')
                    .all(|part| {
                        let mut chars = part.chars();
                        chars
                            .next()
                            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                            && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
                    });
                if !valid {
                    return Err(format!("invalid module export '{name}'"));
                }
                *path = source(&root, path)?;
            }
        }
        for target in &mut self.native.cmake {
            if target
                .path
                .file_name()
                .is_none_or(|f| f != "CMakeLists.txt")
            {
                return Err("native.cmake.path must name a CMakeLists.txt file".into());
            }
            if target.target.is_empty()
                || target.target.starts_with('-')
                || !target
                    .target
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"_:.+-".contains(&c))
            {
                return Err(format!("invalid CMake target name '{}'", target.target));
            }
            target.path = member(&root, &target.path)?;
        }
        for dep in self.dependencies.values_mut() {
            if dep.path.is_absolute() || dep.path.as_os_str().is_empty() {
                return Err("dependency path must be relative to the package root".into());
            }
            dep.path = root.join(&dep.path);
        }
        self.package.root = root;
        Ok(self)
    }
}

/// Package identity for source declarations, independent of module aliases.
#[derive(Debug, Clone, Default)]
pub(crate) struct ModuleOwners(BTreeMap<FileId, PathBuf>);

impl ModuleOwners {
    pub(crate) fn same_package(&self, left: FileId, right: FileId) -> bool {
        left == right
            || self
                .0
                .get(&left)
                .is_some_and(|owner| Some(owner) == self.0.get(&right))
    }

    pub(crate) fn record(&mut self, file: FileId, path: &Path, packages: &Packages, entry: &Path) {
        // A nested dependency has its own package even when the project root contains it.
        let owner = path.ancestors().skip(1).find(|parent| {
            *parent == packages.sdk.root
                || packages
                    .sdk
                    .bundle
                    .is_some_and(|b| *parent == Path::new(b.root))
                || packages
                    .manifests
                    .values()
                    .any(|m| m.package.root == *parent)
                || parent.join(MANIFEST).is_file()
        });
        let owner = owner.unwrap_or_else(|| {
            if path.starts_with(entry) {
                entry
            } else {
                path.parent().unwrap_or(path)
            }
        });
        self.0.insert(file, owner.to_path_buf());
    }
}

#[derive(Clone)]
pub(crate) struct Packages {
    pub sdk: sdk::Sdk,
    exports: BTreeMap<String, PathBuf>,
    owners: BTreeMap<PathBuf, PathBuf>,
    manifests: BTreeMap<PathBuf, Manifest>,
    active: BTreeSet<PathBuf>,
    proof_target: Option<proof::Target>,
}

impl Packages {
    fn new(sdk: sdk::Sdk) -> Self {
        Self {
            sdk,
            exports: BTreeMap::new(),
            owners: BTreeMap::new(),
            manifests: BTreeMap::new(),
            active: BTreeSet::new(),
            proof_target: None,
        }
    }

    pub fn resolve_import(&self, name: &str, directory: &Path) -> Result<PathBuf, String> {
        if name.starts_with("./") || name.starts_with("../") {
            return Ok(directory.join(name).with_extension("lang"));
        }
        self.exports.get(name).cloned().ok_or_else(|| {
            if name.starts_with('/') {
                format!("cannot resolve import '{name}': the selected SDK does not export this module")
            } else {
                format!("cannot resolve import '{name}': no package exports this module. Use './{name}' for a relative import")
            }
        })
    }

    pub fn visit(&mut self, source: &Path) {
        if let Some(owner) = self.owners.get(source) {
            self.active.insert(owner.clone());
        }
    }

    /// An expansion root inherits the containing module's native targets
    /// without adding an import edge to the unfinished module.
    pub fn visit_containing_package(&mut self, source: &Path) {
        let owner = self.owners.get(source).or_else(|| {
            // A private module has no export. Prefer the innermost package
            // when a project contains its library dependencies.
            source.ancestors().skip(1).find_map(|dir| {
                self.manifests
                    .iter()
                    .find(|(_, m)| m.package.root == dir)
                    .map(|(path, _)| path)
            })
        });
        if let Some(owner) = owner {
            self.active.insert(owner.clone());
        }
    }

    pub fn into_build_inputs(self, owners: &ModuleOwners) -> PackageInputs {
        let mut inputs = PackageInputs {
            proofs: proof::Plan::new(&self, owners),
            libraries: self.library_exports(),
            ..Default::default()
        };
        let mut packages = BTreeMap::new();
        for (path, mut package) in self.manifests {
            if self.active.contains(&path) && !package.native.cmake.is_empty() {
                // All targets of a package check the same declarations, including
                // those in private modules that have no entry in some.exports.
                let next_id = packages.len();
                let id = *packages.entry(package.package.root).or_insert(next_id);
                for target in &mut package.native.cmake {
                    target.ffi_package = id;
                }
                inputs.native.extend(package.native.cmake);
            }
            inputs.manifests.insert(path);
        }
        for (&file, root) in &owners.0 {
            if let Some(&id) = packages.get(root) {
                inputs.ffi_packages.insert(file, id);
            }
        }
        inputs
    }

    pub fn library_exports(&self) -> BTreeMap<String, PathBuf> {
        self.exports
            .iter()
            .filter(|(name, _)| !name.starts_with('/'))
            .map(|(name, file)| (name.clone(), file.clone()))
            .collect()
    }

    fn register(
        &mut self,
        path: PathBuf,
        mut manifest: Manifest,
        source: PackageSource,
    ) -> Result<(), String> {
        // Module loading follows directory links. Use the same root for
        // ownership, native targets and the proof policy.
        if !matches!(source, PackageSource::Bundled(_)) {
            if let Ok(root) = manifest.package.root.canonicalize() {
                manifest.package.root = root;
            }
        }
        for target in &mut manifest.native.cmake {
            target.source = source;
            target.package_root = manifest.package.root.clone();
        }
        if let Some(some) = &manifest.some {
            for (name, file) in &some.exports {
                let file = match source {
                    PackageSource::Local | PackageSource::LocalSdk => {
                        file.canonicalize().unwrap_or_else(|_| file.clone())
                    }
                    PackageSource::Bundled(_) => file.clone(),
                };
                if self.owners.insert(file.clone(), path.clone()).is_some()
                    || self.exports.insert(name.clone(), file).is_some()
                {
                    return Err(format!(
                        "{}: duplicate package export '{name}' or source",
                        path.display()
                    ));
                }
            }
        }
        self.manifests.insert(path, manifest);
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct PackageInputs {
    manifests: BTreeSet<PathBuf>,
    native: Vec<CmakeTarget>,
    pub ffi_packages: BTreeMap<FileId, usize>,
    pub proofs: proof::Plan,
    pub libraries: BTreeMap<String, PathBuf>,
}

impl PackageInputs {
    pub(crate) fn manifests(&self) -> impl Iterator<Item = &Path> {
        self.manifests.iter().map(PathBuf::as_path)
    }

    pub fn targets(&self, target: NativeTarget) -> Vec<&CmakeTarget> {
        self.native.iter().filter(|t| t.matches(target)).collect()
    }

    #[cfg(feature = "native")]
    pub fn contains(&self, path: &Path) -> bool {
        self.manifests.contains(path)
            || self.native.iter().any(|target| match target.source {
                PackageSource::Local | PackageSource::LocalSdk => {
                    target.path.canonicalize().ok().as_deref() == Some(path)
                }
                PackageSource::Bundled(bundle) => bundle.contains(path),
            })
    }
}

#[derive(Default)]
pub(crate) struct Selection {
    pub manifest: Option<PathBuf>,
    pub entry: Option<String>,
    pub libraries: Vec<PathBuf>,
    pub std_root: Option<PathBuf>,
}

pub(crate) struct Input {
    pub source: PathBuf,
    pub project_output: Option<PathBuf>,
    pub packages: Packages,
}

impl Selection {
    pub fn resolve(&self, file: Option<PathBuf>) -> Result<Input, String> {
        if file.is_some() && self.entry.is_some() {
            return Err("choose a source file or --entry".into());
        }
        let mut packages = Packages::new(sdk::Sdk::compiler(self.std_root.as_deref()));
        let mut libraries: Vec<_> = self
            .libraries
            .iter()
            .map(|p| (None, p.clone(), PackageSource::Local))
            .collect();
        let (source, project_output) = match self.project_path(file.as_deref())? {
            None => (file.expect("a direct source was selected"), None),
            Some(path) => {
                let project = Manifest::load(&path)?;
                let entries = project
                    .project
                    .as_ref()
                    .ok_or_else(|| format!("{}: expected a project package", path.display()))?;
                let (source, output, name) = match file {
                    Some(source) => {
                        let name = entries.name_for_source(&source)?;
                        (source, None, name)
                    }
                    None => {
                        let (name, source) = entries.select(self.entry.as_deref())?;
                        (
                            source.to_owned(),
                            Some(project.package.root.join("build").join(name)),
                            Some(name),
                        )
                    }
                };
                packages.proof_target = Some(proof::Target::select(&project, name)?);
                libraries.extend(dependencies(&project, PackageSource::Local));
                packages.active.insert(path.clone());
                packages.register(path, project, PackageSource::Local)?;
                (source, output)
            }
        };
        packages.load_dependencies(libraries)?;
        Ok(Input {
            source,
            project_output,
            packages,
        })
    }

    fn project_path(&self, file: Option<&Path>) -> Result<Option<PathBuf>, String> {
        if let Some(path) = &self.manifest {
            return canonical(path).map(Some);
        }
        if file.is_some() {
            return Ok(None);
        }
        let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
        let path = nearest_manifest(&cwd)?.ok_or("supply a source file or a project some.toml")?;
        Ok(Some(path))
    }
}

fn nearest_manifest(directory: &Path) -> Result<Option<PathBuf>, String> {
    for parent in directory.ancestors() {
        let path = parent.join(MANIFEST);
        if path
            .try_exists()
            .map_err(|e| format!("{}: {e}", path.display()))?
        {
            return canonical(&path).map(Some);
        }
    }
    Ok(None)
}

impl Packages {
    pub fn proof_sdk(root: Option<&Path>) -> Result<sdk::Sdk, String> {
        let mut packages = Self::new(sdk::Sdk::compiler(root));
        packages.load_dependencies(Vec::new())?;
        Ok(packages.sdk)
    }

    pub fn validate_sdk(root: &Path) -> Result<(), String> {
        let mut packages = Self::new(sdk::Sdk::external(root));
        packages.load_dependencies(Vec::new())?;
        let path = packages.sdk.prelude(sdk::CLONE);
        if !path.is_file() {
            return Err(format!(
                "missing standard library module '{}'",
                path.display()
            ));
        }
        Ok(())
    }

    pub fn for_editor(file: &Path, std_root: &Path) -> Result<Self, String> {
        Self::for_module(file, sdk::Sdk::external(std_root))
    }

    /// An editor or a direct companion check can start at any module
    /// in a project or library. Resolve that module's own dependencies.
    pub fn for_module(file: &Path, sdk: sdk::Sdk) -> Result<Self, String> {
        let mut packages = Self::new(sdk);
        let mut libraries = Vec::new();
        if let Some(path) = nearest_manifest(file.parent().unwrap_or(Path::new(".")))? {
            let manifest = Manifest::load(&path)?;
            if manifest.package.kind != Kind::Stdlib {
                libraries.extend(dependencies(&manifest, PackageSource::Local));
                packages.active.insert(path.clone());
                packages.register(path, manifest, PackageSource::Local)?;
            }
        }
        packages.load_dependencies(libraries)?;
        Ok(packages)
    }

    fn load_dependencies(
        &mut self,
        mut libraries: Vec<(Option<String>, PathBuf, PackageSource)>,
    ) -> Result<(), String> {
        let sdk_source = self.sdk.source();
        let path = sdk_source.path(&self.sdk.root.join(MANIFEST))?;
        let sdk = sdk_source.load(&path)?;
        if sdk.package.kind != Kind::Stdlib {
            return Err(format!("{}: expected a stdlib package", path.display()));
        }
        libraries.extend(dependencies(&sdk, sdk_source));
        self.register(path, sdk, sdk_source)?;
        while let Some((expected, dir, source)) = libraries.pop() {
            let path = source.path(&dir.join(MANIFEST))?;
            if let Some(lib) = self.manifests.get(&path) {
                lib.package
                    .check_dependency(&path, source, expected.as_deref())?;
                continue;
            }
            let lib = source.load(&path)?;
            // Reject invalid dependency kinds before publishing any exports.
            lib.package
                .check_dependency(&path, source, expected.as_deref())?;
            libraries.extend(dependencies(&lib, source));
            self.register(path, lib, source)?;
        }
        // The proof host must use the same resolved exports as source imports,
        // including the package root and any standard library dependencies.
        self.sdk.exports = std::sync::Arc::new(
            self.exports
                .iter()
                .filter(|(name, _)| name.starts_with('/'))
                .map(|(name, path)| (name.clone(), path.clone()))
                .collect(),
        );
        Ok(())
    }
}

impl Package {
    fn check_dependency(
        &self,
        path: &Path,
        source: PackageSource,
        expected: Option<&str>,
    ) -> Result<(), String> {
        let sdk_component = !matches!(source, PackageSource::Local) && self.kind == Kind::Stdlib;
        if self.kind != Kind::Library && !sdk_component {
            return Err(format!("{}: expected a library package", path.display()));
        }
        if let Some(name) = expected {
            if name != self.name {
                return Err(format!(
                    "{}: expected package '{name}', found '{}'",
                    path.display(),
                    self.name
                ));
            }
        }
        Ok(())
    }
}

impl Entries {
    // With --manifest-path an explicit file can still select a proof policy.
    // A source shared by several targets needs an unambiguous entry name.
    fn name_for_source(&self, file: &Path) -> Result<Option<&str>, String> {
        let file = canonical(file)?;
        let mut matches = self.entries.iter().filter(|(_, p)| {
            **p == file || p.canonicalize().is_ok_and(|resolved| resolved == file)
        });
        let name = matches.next().map(|(name, _)| name.as_str());
        if matches.next().is_some() {
            return Err("multiple project entries use this source; select one with --entry".into());
        }
        Ok(name)
    }

    fn select(&self, entry: Option<&str>) -> Result<(&str, &Path), String> {
        if let Some(name) = entry.or(self.default.as_deref()) {
            return self
                .entries
                .get_key_value(name)
                .map(|(n, p)| (n.as_str(), p.as_path()))
                .ok_or_else(|| format!("unknown project entry '{name}'"));
        }
        if self.entries.len() == 1 {
            let (name, path) = self.entries.first_key_value().unwrap();
            return Ok((name, path));
        }
        Err("multiple project entries; select one with --entry".into())
    }
}

fn dependencies(
    manifest: &Manifest,
    source: PackageSource,
) -> impl Iterator<Item = (Option<String>, PathBuf, PackageSource)> + '_ {
    manifest
        .dependencies
        .iter()
        .map(move |(name, dep)| (Some(name.clone()), dep.path.clone(), source))
}

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}
