//! Resolve proof obligations separately from automatic theorem imports.
//! Only the selected executable controls the policy, even when a library
//! also declares executable entries of its own.

use super::{canonical, Kind, Manifest, ModuleOwners, Packages, MANIFEST};
use crate::ids::FileId;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Settings {
    #[serde(default)]
    entries: BTreeMap<String, Entry>,
}

#[derive(Clone, Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Entry {
    check: bool,
    check_dependencies: BTreeSet<String>,
    #[serde(alias = "reuse")]
    reuse_dependencies: Reuse,
}

#[derive(Clone, Deserialize)]
#[serde(untagged)]
enum Reuse {
    All(bool),
    Only(BTreeSet<String>),
}

impl Default for Reuse {
    fn default() -> Self {
        Self::All(true)
    }
}

impl Entry {
    fn named_dependencies(&self) -> impl Iterator<Item = &String> {
        let reuse = match &self.reuse_dependencies {
            Reuse::All(_) => None,
            Reuse::Only(names) => Some(names),
        };
        self.check_dependencies
            .iter()
            .chain(reuse.into_iter().flatten())
    }
}

impl Settings {
    pub(super) fn validate(&self, manifest: &Manifest) -> Result<(), String> {
        for (name, entry) in &self.entries {
            if !manifest
                .project
                .as_ref()
                .is_some_and(|p| p.entries.contains_key(name))
            {
                return Err(format!("unknown project entry '{name}' in proof.entries"));
            }
            if !entry.check && !entry.check_dependencies.is_empty() {
                return Err(format!(
                    "proof.entries.{name}.check_dependencies requires check = true"
                ));
            }
            for dep in entry.named_dependencies() {
                if dep != "std" && !manifest.dependencies.contains_key(dep) {
                    return Err(format!(
                        "unknown dependency '{dep}' in proof.entries.{name}"
                    ));
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone)]
pub(super) struct Target {
    name: String,
    root: PathBuf,
    entry: Entry,
    // Use manifest identities. A dependency can have the same package name
    // as a component of the SDK.
    dependencies: BTreeMap<PathBuf, String>,
}

impl Target {
    pub(super) fn select(manifest: &Manifest, name: Option<&str>) -> Result<Self, String> {
        let entry = name
            .and_then(|key| manifest.proof.entries.get(key))
            .cloned()
            .unwrap_or_default();
        let mut dependencies = BTreeMap::new();
        for key in entry.named_dependencies() {
            if let Some(dep) = manifest.dependencies.get(key) {
                dependencies.insert(canonical(&dep.path.join(MANIFEST))?, key.clone());
            }
        }
        Ok(Self {
            name: name.unwrap_or("<unlisted>").to_owned(),
            root: canonical(&manifest.package.root)?,
            entry,
            dependencies,
        })
    }

    fn includes(&self, names: &BTreeSet<String>, path: &Path, package: &Manifest) -> bool {
        self.dependencies
            .get(path)
            .is_some_and(|key| names.contains(key))
            || (package.package.kind == Kind::Stdlib
                && names.contains("std")
                && !self.dependencies.values().any(|key| key == "std"))
    }
}

/// An explicit source without a project selection keeps the standalone
/// checks. For projects, resolve package membership once per compilation.
#[derive(Clone, Debug, Default)]
pub(crate) struct Plan {
    pub target: Option<String>,
    pub enabled: bool,
    required: BTreeSet<FileId>,
    reusable: BTreeSet<FileId>,
}

impl Plan {
    pub(super) fn new(packages: &Packages, owners: &ModuleOwners) -> Self {
        let Some(target) = &packages.proof_target else {
            return Self {
                enabled: true,
                ..Self::default()
            };
        };
        let mut plan = Self {
            target: Some(target.name.clone()),
            enabled: target.entry.check,
            ..Self::default()
        };
        let mut check = BTreeSet::from([target.root.clone()]);
        let mut reuse = check.clone();
        for (path, package) in &packages.manifests {
            let root = &package.package.root;
            if target.includes(&target.entry.check_dependencies, path, package) {
                check.insert(root.clone());
            }
            if match &target.entry.reuse_dependencies {
                Reuse::All(all) => *all,
                Reuse::Only(names) => target.includes(names, path, package),
            } {
                reuse.insert(root.clone());
            }
        }
        for (&id, root) in &owners.0 {
            if check.contains(root) {
                plan.required.insert(id);
            }
            if reuse.contains(root) {
                plan.reusable.insert(id);
            }
        }
        plan
    }

    pub fn checks(&self, id: FileId) -> bool {
        self.enabled && (self.target.is_none() || self.required.contains(&id))
    }

    pub fn reuses(&self, id: FileId) -> bool {
        self.target.is_none() || self.reusable.contains(&id)
    }
}
