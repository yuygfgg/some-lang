//! Read imports with Lean's parser. Put each dependency before its users so
//! sequential and parallel checks build the same modules from the same inputs.

use super::{abi, cache, elaborate, fixed_import, load_with_sdk, Builder, Source};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

type Imports = BTreeMap<String, cache::Checked>;

#[derive(Default)]
struct Dependencies {
    names: Vec<String>,
    untracked: bool,
}

impl Dependencies {
    fn ready(&self, built: &Imports) -> bool {
        self.names.iter().all(|name| built.contains_key(name))
    }

    fn ids(&self, built: &Imports) -> Vec<Option<u64>> {
        if self.untracked {
            return vec![None];
        }
        self.names
            .iter()
            .map(|name| built[name].import_id())
            .collect()
    }
}

struct Module {
    index: usize,
    name: String,
    source: Source,
    text: String,
    deps: Dependencies,
}

impl Module {
    fn can_delegate(&self, ids: &[Option<u64>]) -> bool {
        // The file command resolves directory links. Changing the module's
        // parent can change its name, so keep that case in this process.
        self.name.starts_with("Examples.")
            && ids.iter().all(Option::is_some)
            && self
                .source
                .path
                .parent()
                .is_some_and(|dir| dir.canonicalize().is_ok_and(|path| path == dir))
    }
}

#[derive(Default)]
struct Plan {
    visiting: BTreeSet<String>,
    seen: BTreeSet<String>,
    ordered: Vec<Module>,
}

impl Plan {
    fn imports(&mut self, builder: &Builder, text: &str) -> Result<Dependencies, String> {
        let names = abi::imports(abi::string(text)).result()?.text();
        let mut deps = Dependencies {
            untracked: builder.toolchain_overridden,
            ..Dependencies::default()
        };
        for name in names.lines() {
            if let Some(source) = Source::for_module(builder, name)? {
                self.add(builder, name, source)?;
                deps.names.push(name.to_owned());
            } else if !fixed_import(name) {
                // Third-party modules can have dependencies outside our cache.
                deps.untracked = true;
            }
        }
        Ok(deps)
    }

    fn add(&mut self, builder: &Builder, name: &str, source: Source) -> Result<(), String> {
        if builder.built.contains_key(name) || self.seen.contains(name) {
            return Ok(());
        }
        if !self.visiting.insert(name.to_owned()) {
            return Err(format!("cyclic Lean import at '{name}'"));
        }
        let text = source.text(builder.sdk, name)?;
        let deps = self.imports(builder, &text)?;
        self.visiting.remove(name);
        self.seen.insert(name.to_owned());
        self.ordered.push(Module {
            index: self.ordered.len(),
            name: name.to_owned(),
            source,
            text,
            deps,
        });
        Ok(())
    }
}

impl Builder<'_> {
    pub(super) fn imports(&mut self, text: &str) -> Result<Vec<Option<u64>>, String> {
        let mut plan = Plan::default();
        let deps = plan.imports(self, text)?;
        self.build(plan.ordered)?;
        Ok(deps.ids(&self.built))
    }

    pub(super) fn ensure(&mut self, name: &str) -> Result<(), String> {
        let source =
            Source::for_module(self, name)?.ok_or_else(|| format!("unknown module {name}"))?;
        self.ensure_source(name, source)
    }

    pub(super) fn ensure_source(&mut self, name: &str, source: Source) -> Result<(), String> {
        let mut plan = Plan::default();
        plan.add(self, name, source)?;
        self.build(plan.ordered)
    }

    fn compile(
        &mut self,
        module: Module,
        artifact: cache::Artifact,
        messages: &mut String,
    ) -> Result<(), String> {
        let Module {
            name, source, text, ..
        } = module;
        let checked = artifact.build(messages, |output| {
            let imports = self.resolved()?;
            let program = source
                .program
                .as_deref()
                .map(|path| load_with_sdk(path, "", imports.sdk))
                .transpose()?;
            elaborate(
                &source.path,
                &text,
                &name,
                program.as_ref(),
                vec![],
                Some(output),
                imports,
            )
            .map_err(|e| format!("while checking {name}\n{}", e.message))
        })?;
        self.built.insert(name, checked);
        Ok(())
    }
}

// Each worker gets a separate Lean runtime. Bound the number of live
// environments even on machines with many hardware threads.
const JOBS: &str = "SOME_PROOF_JOBS";

fn jobs() -> usize {
    let available = std::thread::available_parallelism().map_or(1, usize::from);
    std::env::var(JOBS)
        .ok()
        .and_then(|text| text.parse::<usize>().ok())
        .unwrap_or(4)
        .clamp(1, available)
}

fn check_module(
    compiler: &Path,
    root: Option<&Path>,
    source: &Path,
    artifact: &cache::Artifact,
) -> Result<(u64, String), String> {
    let mut cmd = std::process::Command::new(compiler);
    cmd.arg("check").arg(source).env(JOBS, "1");
    if let Some(root) = root {
        cmd.arg("--std-root").arg(root);
    }
    let output = cmd
        .output()
        .map_err(|e| format!("cannot start proof checker: {e}"))?;
    if !output.status.success() {
        let error = String::from_utf8_lossy(&output.stderr);
        // The parent CLI renders the diagnostic code once.
        let code = crate::diagnostic::DiagnosticCode::Proof(crate::diagnostic::ProofCode::Invalid);
        return Err(
            match error.strip_prefix(&format!("error[{}]: ", code.code())) {
                Some(message) => message.trim_end().to_owned(),
                None => format!(
                    "{}: {}\n{}",
                    source.display(),
                    output.status,
                    error.trim_end()
                ),
            },
        );
    }
    // The worker checks its inputs independently. Only accept a cache
    // entry for the exact source and import IDs that we scheduled.
    let id = artifact
        .current()
        .ok_or_else(|| format!("proof inputs changed during checking: {}", source.display()))?;
    Ok((id, String::from_utf8_lossy(&output.stdout).into_owned()))
}

impl Builder<'_> {
    fn build(&mut self, mut pending: Vec<Module>) -> Result<(), String> {
        let compiler = self.compiler;
        let root = self.sdk.explicit_root();
        let limit = compiler.map_or(1, |_| jobs());
        let mut active = 0;
        let mut messages = vec![String::new(); pending.len()];
        std::thread::scope(|scope| {
            let (tx, rx) = std::sync::mpsc::channel();
            while !pending.is_empty() || active != 0 {
                while active < limit {
                    let Some(i) = pending.iter().position(|m| m.deps.ready(&self.built)) else {
                        break;
                    };
                    let module = pending.remove(i);
                    if let Some(inputs) = self.law_inputs.as_mut() {
                        inputs.insert(
                            module.name.clone(),
                            (
                                cache::hash((&module.source.path, &module.text)),
                                module.deps.names.clone(),
                            ),
                        );
                    }
                    let index = module.index;
                    let mut ids = module.deps.ids(&self.built);
                    let objects = if module.name.starts_with("SomeLang.Packages.")
                        || module.name.starts_with("SomeLang.Local.")
                    {
                        // Rebinding an export to another source changes the meaning
                        // of relative selectors even if the proof text is identical.
                        ids.push(Some(cache::hash((
                            &module.source.path,
                            &module.source.program,
                        ))));
                        &self.local_objects
                    } else {
                        &self.objects
                    };
                    let artifact = cache::Artifact::new(objects, &module.name, &module.text, &ids);
                    if let Some(id) = artifact.current() {
                        self.built
                            .insert(module.name, cache::Checked { id, artifact });
                        continue;
                    }
                    let parallel = limit > 1
                        && module.can_delegate(&ids)
                        && (active > 0 || pending.iter().any(|m| m.deps.ready(&self.built)));
                    let Some(exe) = compiler.filter(|_| parallel) else {
                        self.compile(module, artifact, &mut messages[index])?;
                        continue;
                    };
                    let tx = tx.clone();
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || {
                            let result = std::panic::catch_unwind(|| {
                                check_module(exe, root, &module.source.path, &artifact)
                            })
                            .unwrap_or_else(|_| {
                                Err(format!("proof worker failed for {}", module.name))
                            });
                            let _ = tx.send((index, module.name, artifact, result));
                        })
                        .map_err(|e| e.to_string())?;
                    active += 1;
                }
                if active == 0 {
                    if !pending.is_empty() {
                        return Err("no proof module has all its dependencies".to_owned());
                    }
                    break;
                }
                let (index, name, artifact, result) = rx.recv().map_err(|e| e.to_string())?;
                active -= 1;
                let (id, log) = result?;
                self.built.insert(name, cache::Checked { id, artifact });
                messages[index] = log;
            }
            self.messages.extend(messages);
            Ok(())
        })
    }
}
