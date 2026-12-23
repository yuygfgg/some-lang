//! Keep a bounded set of closed assertion theorems beside the checked SDK.
//! The key selects a candidate only. The frontend still parses the companion,
//! resolves the active shadows and compares the new goals with the theorems.

use super::{abi, Imports, OBJECTS};
use sha2::{Digest, Sha256};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

// A project cannot supply an assertion certificate. In particular, never
// use an editor snapshot, a project shadow or an untracked Lean import.
pub(super) struct Dependency {
    pub name: String,
    pub path: PathBuf,
    pub automatic: bool,
}

#[derive(Default)]
pub(in crate::lean) struct Certificate {
    pub name: String,
    staging: Option<tempfile::TempDir>,
}

pub(in crate::lean) enum CertificateMode {
    ReadOnly,
    ReadWrite,
}

const MAX_BYTES: u64 = 256 * 1024 * 1024;
const MAX_FILES: usize = 256;

fn digest(path: &Path) -> io::Result<String> {
    let mut file = fs::File::open(path)?;
    let mut digest = Sha256::new();
    io::copy(&mut file, &mut digest)?;
    Ok(format!("{:x}", digest.finalize()))
}

fn key(source: &str, bindings: &str, dependencies: &[Dependency]) -> io::Result<String> {
    let mut hash = Sha256::new();
    let mut field = |s: &str| {
        hash.update((s.len() as u64).to_le_bytes());
        hash.update(s.as_bytes());
    };
    field(super::cache::logic_id());
    field(env!("SOME_PROOF_COMPILER_ID"));
    field(env!("SOME_LANG_SDK_ID"));
    field(env!("SOME_LEAN_SYSROOT"));
    // Lake can replace the host independently of a Cargo build.
    field(&digest(Path::new(env!("SOME_LEAN_SHARED")))?);
    field(source);
    field(bindings);
    for dep in dependencies {
        field(&dep.name);
        field(if dep.automatic {
            "automatic"
        } else {
            "explicit"
        });
        field(&digest(&dep.path)?);
    }
    Ok(format!("SomeLang.Checked.C{:x}", hash.finalize()))
}

// Atomically published, immutable files have the input key and the content
// digest in their names. A reader holds a shared lock through import.
fn find(dir: &Path, name: &str) -> Option<(PathBuf, fs::File)> {
    let prefix = format!("{name}.");
    for item in fs::read_dir(dir).ok()?.flatten() {
        let path = item.path();
        let Some(expected) = path
            .file_name()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_prefix(&prefix))
            .and_then(|s| s.strip_suffix(".olean"))
        else {
            continue;
        };
        if !item.file_type().is_ok_and(|kind| kind.is_file()) {
            continue;
        }
        let Ok(reader) = fs::File::open(&path) else {
            continue;
        };
        if reader.try_lock_shared().is_ok() && digest(&path).is_ok_and(|d| d == expected) {
            return Some((path, reader));
        }
    }
    None
}

fn prune(dir: &Path) -> io::Result<()> {
    let mut objects = Vec::new();
    for item in fs::read_dir(dir)?.flatten() {
        let path = item.path();
        if path.extension().is_none_or(|e| e != "olean")
            || !item
                .file_name()
                .as_encoded_bytes()
                .starts_with(b"SomeLang.Checked.C")
            || !item.file_type()?.is_file()
        {
            continue;
        }
        let meta = item.metadata()?;
        objects.push((meta.modified()?, meta.len(), path));
    }
    objects.sort_unstable();
    let mut bytes = 0;
    for (i, (_, len, path)) in objects.into_iter().rev().enumerate() {
        bytes += len;
        if i >= MAX_FILES || bytes > MAX_BYTES {
            if let Ok(writer) = fs::File::open(&path) {
                if writer.try_lock().is_ok() {
                    let _ = fs::remove_file(path);
                }
            }
        }
    }
    Ok(())
}

impl Imports<'_> {
    pub(in crate::lean) fn certificate(
        &mut self,
        source: &str,
        bindings: &abi::List<abi::Binding>,
        mode: CertificateMode,
    ) -> Certificate {
        let Some(deps) = &self.dependencies else {
            return Certificate::default();
        };
        let dir = Path::new(OBJECTS).join(".assertions");
        let index = abi::certificate_key(bindings.share()).text();
        let Ok(name) = key(source, &index, deps) else {
            return Certificate::default();
        };
        if let Some((path, lock)) = find(&dir, &name) {
            self._locks.push(lock);
            self.paths.push(abi::import_artifact(
                abi::string(&name),
                abi::string(&path.to_string_lossy()),
                true.into(),
            ));
            return Certificate {
                name,
                staging: None,
            };
        }
        if matches!(mode, CertificateMode::ReadWrite) && fs::create_dir_all(&dir).is_ok() {
            if let Ok(staging) = tempfile::tempdir_in(dir) {
                return Certificate {
                    name,
                    staging: Some(staging),
                };
            }
        }
        Certificate::default()
    }
}

impl Certificate {
    pub(in crate::lean) fn output(&self) -> String {
        self.staging.as_ref().map_or_else(String::new, |dir| {
            dir.path()
                .join("pending.olean")
                .to_string_lossy()
                .into_owned()
        })
    }

    pub(in crate::lean) fn publish(self) -> io::Result<()> {
        let Some(temp) = self.staging else {
            return Ok(());
        };
        let file = temp.path().join("pending.olean");
        // The host writes nothing for a proof that needs its own commands.
        if !file.is_file() || file.metadata()?.len() > MAX_BYTES {
            return Ok(());
        }
        let dir = temp.path().parent().unwrap();
        let path = dir.join(format!("{}.{}.olean", self.name, digest(&file)?));
        fs::rename(file, path)?;
        if std::env::var_os("SOME_PROOF_TRACE").is_some_and(|value| value == "1") {
            eprintln!("proof: saved {}", self.name);
        }
        prune(dir)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_complete_unchanged_object_is_a_candidate() {
        let dir = tempfile::tempdir().unwrap();
        let name = "SomeLang.Checked.C42";
        let stage = || Certificate {
            name: name.to_owned(),
            staging: Some(tempfile::tempdir_in(dir.path()).unwrap()),
        };
        let empty = stage();
        fs::write(format!("{}.partial", empty.output()), b"incomplete").unwrap();
        empty.publish().unwrap();
        assert!(find(dir.path(), name).is_none());

        let checked = stage();
        fs::write(checked.output(), b"checked").unwrap();
        checked.publish().unwrap();
        let (path, pin) = find(dir.path(), name).unwrap();
        assert!(find(dir.path(), "SomeLang.Checked.C4").is_none());
        assert!(fs::File::open(&path).unwrap().try_lock().is_err());
        drop(pin);
        // The object still has the same length.
        fs::write(path, b"changed").unwrap();
        assert!(find(dir.path(), name).is_none());
    }

    #[test]
    fn the_key_covers_the_proof_import_mode_code_and_binding_index() {
        let temp = tempfile::tempdir().unwrap();
        let file = temp.path().join("provider.olean");
        fs::write(&file, "first").unwrap();
        let mut deps = [Dependency {
            name: "SomeLang.Std.Demo".to_owned(),
            path: file.clone(),
            automatic: true,
        }];
        let id = key("first", "graph", &deps).unwrap();
        assert_ne!(id, key("other", "graph", &deps).unwrap());
        assert_ne!(id, key("first", "other", &deps).unwrap());
        deps[0].automatic = false;
        assert_ne!(id, key("first", "graph", &deps).unwrap());
        deps[0].automatic = true;
        fs::write(&file, "other").unwrap();
        assert_ne!(id, key("first", "graph", &deps).unwrap());
    }
}
