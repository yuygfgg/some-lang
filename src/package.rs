//! Local package manifests and the public module names used by the driver.

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::native::DarwinTarget;

pub(crate) const MANIFEST: &str = "some.toml";
pub(crate) const STD_ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/std");

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    manifest_version: u32,
    package: Package,
    project: Option<Entries>,
    some: Option<Exports>,
    #[serde(default)]
    dependencies: BTreeMap<String, Dependency>,
    #[serde(default)]
    native: Native,
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Project,
    Library,
    Stdlib,
}

#[derive(Deserialize)]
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entries {
    default: Option<String>,
    entries: BTreeMap<String, PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exports {
    exports: BTreeMap<String, PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Dependency {
    path: PathBuf,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Native {
    #[serde(default)]
    cmake: Vec<CmakeTarget>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CmakeTarget {
    pub path: PathBuf,
    pub target: String,
    #[serde(default)]
    when: When,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct When {
    os: Option<Vec<String>>,
    arch: Option<Vec<String>>,
}

impl CmakeTarget {
    fn matches(&self, target: DarwinTarget) -> bool {
        self.when
            .os
            .as_ref()
            .is_none_or(|os| os.iter().any(|o| matches!(o.as_str(), "macos" | "darwin")))
            && self.when.arch.as_ref().is_none_or(|arch| {
                arch.iter().any(|a| {
                    a == target.arch() || (a == "aarch64" && target == DarwinTarget::Arm64)
                })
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
        if (self.package.kind == Kind::Project) != self.project.is_some() {
            return Err(
                "project.entries is required for projects and is invalid for other package kinds"
                    .into(),
            );
        }
        if let Some(project) = &mut self.project {
            if self.some.is_some() {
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
        if let Some(some) = &mut self.some {
            for (name, path) in &mut some.exports {
                let valid = name.strip_prefix('/').is_some_and(|rest| {
                    rest.split('/').all(|part| {
                        let mut chars = part.chars();
                        chars
                            .next()
                            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                            && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
                    })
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

#[derive(Default)]
pub(crate) struct Packages {
    exports: BTreeMap<String, PathBuf>,
    owners: BTreeMap<PathBuf, PathBuf>,
    manifests: BTreeMap<PathBuf, Manifest>,
    active: BTreeSet<PathBuf>,
}

impl Packages {
    pub fn export(&self, name: &str) -> Option<&PathBuf> {
        self.exports.get(name)
    }

    pub fn visit(&mut self, source: &Path) {
        if let Some(owner) = self.owners.get(source) {
            self.active.insert(owner.clone());
        }
    }

    pub fn into_build_inputs(self) -> PackageInputs {
        let mut inputs = PackageInputs::default();
        for (path, package) in self.manifests {
            if self.active.contains(&path) {
                inputs.native.extend(package.native.cmake);
            }
            inputs.manifests.insert(path);
        }
        inputs
    }

    fn register(&mut self, path: PathBuf, manifest: Manifest) -> Result<(), String> {
        if manifest.project.is_some() {
            self.active.insert(path.clone());
        }
        if let Some(some) = &manifest.some {
            for (name, file) in &some.exports {
                let file = file.canonicalize().unwrap_or_else(|_| file.clone());
                if self.owners.insert(file.clone(), path.clone()).is_some()
                    || self.exports.insert(name[1..].into(), file).is_some()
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

#[derive(Debug, Default)]
pub(crate) struct PackageInputs {
    manifests: BTreeSet<PathBuf>,
    native: Vec<CmakeTarget>,
}

impl PackageInputs {
    pub fn targets(&self, target: DarwinTarget) -> Vec<&CmakeTarget> {
        self.native.iter().filter(|t| t.matches(target)).collect()
    }

    #[cfg(feature = "native")]
    pub fn contains(&self, path: &Path) -> bool {
        self.manifests.contains(path)
            || self
                .native
                .iter()
                .any(|target| target.path.canonicalize().ok().as_deref() == Some(path))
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
        let mut packages = Packages::default();
        let mut libraries: Vec<_> = self.libraries.iter().map(|p| (None, p.clone())).collect();
        let (source, project_output) = match self.project_path(file.as_deref())? {
            None => (file.expect("a direct source was selected"), None),
            Some(path) => {
                let project = Manifest::load(&path)?;
                let entries = project
                    .project
                    .as_ref()
                    .ok_or_else(|| format!("{}: expected a project package", path.display()))?;
                let input = match file {
                    Some(source) => (source, None),
                    None => {
                        let (name, source) = entries.select(self.entry.as_deref())?;
                        (
                            source.to_owned(),
                            Some(project.package.root.join("build").join(name)),
                        )
                    }
                };
                libraries.extend(dependencies(&project));
                packages.register(path, project)?;
                input
            }
        };
        let sdk = match &self.std_root {
            Some(dir) => {
                let path = dir.join(MANIFEST);
                if path
                    .try_exists()
                    .map_err(|e| format!("{}: {e}", path.display()))?
                {
                    let path = canonical(&path)?;
                    Some((Manifest::load(&path)?, path))
                } else {
                    None
                }
            }
            None if !packages.manifests.is_empty() => {
                let path = Path::new(STD_ROOT).join(MANIFEST);
                Some((
                    Manifest::parse(&path, include_str!("../std/some.toml"))?,
                    path,
                ))
            }
            None => None,
        };
        if let Some((sdk, path)) = sdk {
            if sdk.package.kind != Kind::Stdlib {
                return Err(format!("{}: expected a stdlib package", path.display()));
            }
            libraries.extend(dependencies(&sdk));
            packages.register(path, sdk)?;
        }
        while let Some((expected, dir)) = libraries.pop() {
            let path = canonical(&dir.join(MANIFEST))?;
            if !packages.manifests.contains_key(&path) {
                let lib = Manifest::load(&path)?;
                libraries.extend(dependencies(&lib));
                packages.register(path.clone(), lib)?;
            }
            let package = &packages.manifests[&path].package;
            if package.kind != Kind::Library {
                return Err(format!("{}: expected a library package", path.display()));
            }
            if let Some(name) = expected {
                if name != package.name {
                    return Err(format!(
                        "{}: expected package '{name}', found '{}'",
                        path.display(),
                        package.name
                    ));
                }
            }
        }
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
        for parent in cwd.ancestors() {
            let path = parent.join(MANIFEST);
            if path
                .try_exists()
                .map_err(|e| format!("{}: {e}", path.display()))?
            {
                return canonical(&path).map(Some);
            }
        }
        Err("supply a source file or a project some.toml".into())
    }
}

impl Entries {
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

fn dependencies(manifest: &Manifest) -> impl Iterator<Item = (Option<String>, PathBuf)> + '_ {
    manifest
        .dependencies
        .iter()
        .map(|(name, dep)| (Some(name.clone()), dep.path.clone()))
}

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}
