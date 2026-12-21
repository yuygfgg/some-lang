//! SDK selection for one compilation. Only the standalone compiler supplies a
//! bundle. The editor always resolves modules against its configured directory.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use super::PackageSource;

pub(crate) const CLONE: &str = "prelude/clone.lang";
pub(crate) const OPS: &str = "prelude/ops.lang";

#[derive(Debug)]
pub(crate) enum Asset {
    Plain(&'static [u8]),
    Packed(&'static [u8], OnceLock<Vec<u8>>),
}

impl Asset {
    const fn packed(bytes: &'static [u8]) -> Self {
        Self::Packed(bytes, OnceLock::new())
    }

    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Plain(bytes) => bytes,
            Self::Packed(bytes, cache) => cache.get_or_init(|| {
                miniz_oxide::inflate::decompress_to_vec(bytes).expect("invalid bundled SDK asset")
            }),
        }
    }
}

#[derive(Debug)]
pub(crate) struct Bundle {
    pub root: &'static str,
    pub files: &'static [(&'static str, Asset)],
}

impl Bundle {
    fn asset(&self, path: &Path) -> Option<&'static Asset> {
        let relative = path.strip_prefix(self.root).ok()?;
        let i = self
            .files
            .binary_search_by(|(name, _)| Path::new(name).cmp(relative))
            .ok()?;
        Some(&self.files[i].1)
    }

    pub fn text(&self, path: &Path) -> Option<&'static str> {
        std::str::from_utf8(self.asset(path)?.bytes()).ok()
    }

    pub fn contains(&self, path: &Path) -> bool {
        self.asset(path).is_some()
    }
}

#[derive(Clone)]
pub(crate) struct Sdk {
    pub root: PathBuf,
    pub bundle: Option<&'static Bundle>,
    pub(super) exports: Arc<BTreeMap<String, PathBuf>>,
}

impl std::fmt::Debug for Sdk {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Sdk")
            .field("root", &self.root)
            .field("bundled", &self.explicit_root().is_none())
            .finish()
    }
}

/// Check the exact spelling on case-insensitive volumes. Report broken
/// symbolic links to the reader instead of ignoring a declared input.
pub(crate) fn adjacent(path: &Path) -> io::Result<bool> {
    match std::fs::symlink_metadata(path) {
        Ok(meta) if meta.is_symlink() => Ok(true),
        Ok(_) => Ok(path.canonicalize()?.file_name() == path.file_name()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error),
    }
}

impl Sdk {
    /// Older and partial SDKs can supply the clone prelude alone.
    pub fn defaults(&self) -> impl Iterator<Item = (&'static str, PathBuf)> {
        let clone = ("<default-prelude>", self.prelude(CLONE));
        let ops = self.module_path(&self.prelude(OPS)).ok();
        std::iter::once(clone).chain(ops.map(|path| ("/ops", path)))
    }

    pub fn external(root: &Path) -> Self {
        Self {
            root: root.canonicalize().unwrap_or_else(|_| root.to_owned()),
            bundle: None,
            exports: Default::default(),
        }
    }

    pub fn compiler(root: Option<&Path>) -> Self {
        static BUILTIN: Bundle = Bundle {
            root: concat!(env!("CARGO_MANIFEST_DIR"), "/std"),
            files: include!(concat!(env!("OUT_DIR"), "/std_files.rs")),
        };
        match root {
            None => Self {
                root: BUILTIN.root.into(),
                bundle: Some(&BUILTIN),
                exports: Default::default(),
            },
            Some(root) => {
                // The CLI also accepts partial SDKs that omit the prelude.
                let mut sdk = Self::external(root);
                if sdk.root != Path::new(BUILTIN.root) {
                    sdk.bundle = Some(&BUILTIN);
                }
                sdk
            }
        }
    }

    pub fn source(&self) -> PackageSource {
        match self.bundle {
            Some(bundle) if self.root == Path::new(bundle.root) => PackageSource::Bundled(bundle),
            _ => PackageSource::LocalSdk,
        }
    }

    pub fn explicit_root(&self) -> Option<&Path> {
        match self.source() {
            PackageSource::Bundled(_) => None,
            _ => Some(&self.root),
        }
    }

    /// Use one source for a library, its proof and its concrete fixtures.
    /// A missing member of the bundled SDK must not fall back to the checkout.
    pub fn bundled(&self, path: &Path) -> Option<&'static Bundle> {
        self.bundle.filter(|bundle| {
            let root = Path::new(bundle.root);
            path.starts_with(root) && (self.root == root || !path.starts_with(&self.root))
        })
    }

    /// Include private runtime bindings as well as public SDK exports.
    pub(crate) fn shadow_files(&self) -> io::Result<Vec<PathBuf>> {
        if let Some(bundle) = self.bundled(&self.root) {
            return Ok(bundle
                .files
                .iter()
                .filter(|(name, _)| name.ends_with(".ffi.lean"))
                .map(|(name, _)| self.root.join(name))
                .collect());
        }
        let mut queue = vec![self.root.clone()];
        let mut files = Vec::new();
        while let Some(path) = queue.pop() {
            for item in std::fs::read_dir(path)? {
                let item = item?;
                let kind = item.file_type()?;
                let name = item.file_name();
                if name.as_encoded_bytes().starts_with(b".") || name == "build" {
                    continue;
                }
                if kind.is_dir() {
                    queue.push(item.path());
                } else if (kind.is_file() || kind.is_symlink())
                    && name.as_encoded_bytes().ends_with(b".ffi.lean")
                {
                    // Keep the declaration's companion name. The shadow
                    // loader validates the target without traversing links.
                    files.push(item.path());
                }
            }
        }
        files.sort();
        Ok(files)
    }

    pub fn has_file(&self, path: &Path) -> io::Result<bool> {
        match self.bundled(path) {
            Some(bundle) => Ok(bundle.contains(path)),
            None => adjacent(path),
        }
    }

    pub fn text(&self, path: &Path) -> io::Result<Cow<'static, str>> {
        match self.bundled(path) {
            Some(bundle) => bundle
                .text(&self.module_path(path)?)
                .map(Cow::Borrowed)
                .ok_or_else(|| io::ErrorKind::InvalidData.into()),
            None => std::fs::read_to_string(path).map(Cow::Owned),
        }
    }

    pub fn exports(&self) -> impl Iterator<Item = (&str, &Path)> {
        self.exports
            .iter()
            .map(|(name, path)| (name.as_str(), path.as_path()))
    }

    pub fn prelude(&self, member: &str) -> PathBuf {
        let path = self.root.join(member);
        match self.bundle {
            Some(bundle) if self.root == Path::new(bundle.root) => path,
            Some(bundle) => path
                .canonicalize()
                .unwrap_or_else(|_| Path::new(bundle.root).join(member)),
            None => path.canonicalize().unwrap_or(path),
        }
    }

    pub fn module_path(&self, path: &Path) -> io::Result<PathBuf> {
        if let Some(bundle) = self.bundled(path) {
            let root = Path::new(bundle.root);
            if let Ok(relative) = path.strip_prefix(root) {
                let canonical = super::member(root, relative).map_err(io::Error::other)?;
                return bundle
                    .contains(&canonical)
                    .then_some(canonical)
                    .ok_or_else(|| io::ErrorKind::NotFound.into());
            }
        }
        path.canonicalize()
    }
}
