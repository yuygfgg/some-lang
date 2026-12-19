//! SDK selection for one compilation. Only the standalone compiler supplies a
//! bundle. The editor always resolves modules against its configured directory.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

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

    pub fn prelude(&self, member: &str) -> PathBuf {
        let path = self.root.join(member);
        match self.bundle {
            Some(bundle) => path
                .canonicalize()
                .unwrap_or_else(|_| Path::new(bundle.root).join(member)),
            None => path.canonicalize().unwrap_or(path),
        }
    }

    pub fn module_path(&self, path: &Path) -> io::Result<PathBuf> {
        if let Some(bundle) = self.bundle {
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
