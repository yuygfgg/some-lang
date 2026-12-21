//! Cache checked Lean objects. A change to the Rust compiler requires new
//! MIR bindings. If those bindings are unchanged, a client can reuse the
//! proof that imports them. No cache entry contains a serialized MIR graph.

use super::super::proof::Elaboration;
use crate::driver::CompiledProgram;
use crate::package::sdk::Sdk;
use std::collections::BTreeMap;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

pub(super) struct Artifact {
    object: PathBuf,
    // A module that depends on an external Lean search path has no stable
    // identity. Its clients must repeat their checks on the next invocation.
    logic: Option<u64>,
    compiler: u64,
}

pub(super) fn hash(value: impl Hash) -> u64 {
    let mut state = DefaultHasher::new();
    value.hash(&mut state);
    state.finish()
}

/// Each SDK owns its checked modules. A custom package can use the same
/// logical names as the bundled SDK without replacing its object files.
pub(super) fn root(sdk: &Sdk) -> PathBuf {
    let root = Path::new(super::OBJECTS);
    match sdk.explicit_root() {
        Some(path) => root.join(".sdk").join(format!("{:016x}", hash(path))),
        None => root.to_owned(),
    }
}

pub(super) fn object(root: &Path, name: &str) -> PathBuf {
    root.join(name.replace('.', "/")).with_extension("olean")
}

/// The SDK build ID covers embedded files. Track the actual files read
/// for local MIR bindings, including imported modules and project inputs.
#[derive(Default)]
pub(in crate::lean) struct Inputs(BTreeMap<PathBuf, u64>);

impl Inputs {
    pub(in crate::lean) fn record(&mut self, program: &CompiledProgram) -> Result<(), String> {
        // The first snapshot precedes expansion. Hash the bytes the compiler
        // saw, even when an editor saves the file during proof elaboration.
        for (_, file) in program.sources.iter_files() {
            let path = Path::new(file.name());
            if path.extension().is_some_and(|ext| ext == "lang")
                && program.sdk.bundled(path).is_none()
            {
                self.0
                    .entry(path.to_owned())
                    .or_insert_with(|| hash(file.text().as_bytes()));
            }
        }
        for path in program.package_inputs.manifests() {
            if program.sdk.bundled(path).is_some() || self.0.contains_key(path) {
                continue;
            }
            let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
            self.0.insert(path.to_owned(), hash(bytes));
        }
        Ok(())
    }
}

impl Artifact {
    pub(super) fn new(root: &Path, name: &str, source: &str, imports: &[Option<u64>]) -> Self {
        let tracked = imports.iter().copied().collect::<Option<Vec<_>>>();
        Self {
            object: object(root, name),
            logic: tracked.map(|ids| hash((env!("SOME_PROOF_LOGIC_ID"), name, source, ids))),
            compiler: hash((
                env!("SOME_PROOF_COMPILER_ID"),
                env!("SOME_LANG_SDK_ID"),
                root,
            )),
        }
    }

    fn key(&self, logic: u64, requested_mir: bool) -> std::io::Result<u64> {
        let meta = self.object.metadata()?;
        let modified = meta
            .modified()?
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_err(std::io::Error::other)?;
        Ok(hash((
            logic,
            requested_mir.then_some(self.compiler),
            meta.len(),
            modified,
        )))
    }

    fn cached(&self) -> Option<u64> {
        let logic = self.logic?;
        let stamp = fs::read_to_string(self.object.with_extension("proof")).ok()?;
        let mut lines = stamp.lines();
        let mut fields = lines.next()?.split_whitespace();
        let requested: bool = fields.next()?.parse().ok()?;
        let key: u64 = fields.next()?.parse().ok()?;
        if key != self.key(logic, requested).ok()? {
            return None;
        }
        let id = fields.next()?.parse().ok()?;
        let count: usize = fields.next()?.parse().ok()?;
        if count != lines.clone().count() {
            return None;
        }
        for line in lines {
            let (digest, path) = line.split_once('\t')?;
            if digest.parse::<u64>().ok()? != hash(fs::read(path).ok()?) {
                return None;
            }
        }
        Some(id)
    }

    pub(super) fn build(
        &self,
        messages: &mut String,
        compile: impl FnOnce(&Path) -> Result<Elaboration, String>,
    ) -> Result<Option<u64>, String> {
        let object = match self.cached() {
            Some(id) => Some(id),
            None => self.publish(messages, compile).map_err(|e| e.to_string())?,
        };
        // A module can re-export declarations without storing their bodies
        // in its own object. Propagate its entire import closure to clients.
        Ok(self.logic.zip(object).map(hash))
    }

    fn publish(
        &self,
        messages: &mut String,
        compile: impl FnOnce(&Path) -> Result<Elaboration, String>,
    ) -> std::io::Result<Option<u64>> {
        let parent = self.object.parent().unwrap();
        fs::create_dir_all(parent)?;
        let lock = fs::File::create(self.object.with_extension("lock"))?;
        lock.lock()?;
        if let Some(id) = self.cached() {
            return Ok(Some(id));
        }
        // Readers may still have the old object mapped. Never truncate it.
        let staging = tempfile::tempdir_in(parent)?;
        let pending = staging.path().join("module.olean");
        let result = compile(&pending).map_err(std::io::Error::other)?;
        messages.push_str(&result.messages);
        let stamp = staging.path().join("module.proof");
        let Some(logic) = self.logic else {
            // Publish the object for the current import only. Invalidate
            // any stamp left when the file had fully tracked dependencies.
            fs::write(&stamp, "uncached\n")?;
            fs::rename(stamp, self.object.with_extension("proof"))?;
            fs::rename(pending, &self.object)?;
            return Ok(None);
        };
        let id = hash(fs::read(&pending)?);
        fs::rename(pending, &self.object)?;
        let key = self.key(logic, result.requested_mir)?;
        let mut text = format!(
            "{} {key} {id} {}\n",
            result.requested_mir,
            result.inputs.0.len()
        );
        for (path, digest) in result.inputs.0 {
            text.push_str(&format!("{digest}\t{}\n", path.display()));
        }
        fs::write(&stamp, text)?;
        fs::rename(stamp, self.object.with_extension("proof"))?;
        Ok(Some(id))
    }
}
