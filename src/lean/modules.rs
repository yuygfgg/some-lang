//! Build proof modules in Lean import order. Only the embedded frontend
//! creates an object file. Publish the file after kernel replay and audit.

mod cache;

use super::abi;
use super::proof::{elaborate, frontend, load_with_sdk};
use crate::package::sdk::{adjacent, Sdk};
use crate::package::Packages;
pub(super) use cache::Inputs;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const LEAN: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/lean");
const OBJECTS: &str = env!("SOME_LEAN_MODULES");

pub(crate) enum Check<'a> {
    StandardLibrary,
    Suite,
    File(&'a Path),
}

/// Only a registered top-level SDK export can own a proof library.
fn libraries(sdk: &Sdk) -> impl Iterator<Item = (String, &Path)> {
    sdk.exports().filter_map(|(name, file)| {
        let stem = name.strip_prefix('/')?;
        if stem.contains('/') || !stem.starts_with(|c: char| c.is_ascii_lowercase()) {
            return None;
        }
        let mut title = stem.to_owned();
        title[..1].make_ascii_uppercase();
        Some((title, file))
    })
}

pub(super) fn standard_module(sdk: &Sdk, path: &Path) -> Result<Option<String>, String> {
    let Some((title, _)) = libraries(sdk).find(|(_, file)| *file == path) else {
        return Ok(None);
    };
    let proof = path.with_file_name(format!("{title}.lean"));
    let found = sdk
        .has_file(&proof)
        .map_err(|e| format!("{}: {e}", proof.display()))?;
    Ok(found.then(|| format!("SomeLang.Std.{title}")))
}

/// Map an explicitly selected proof back to its SDK import. The entry
/// module and all files under Proof/ capture the same library program.
fn library_file(sdk: &Sdk, path: &Path) -> Result<Option<String>, String> {
    for (title, program) in libraries(sdk) {
        if path == program.with_file_name(format!("{title}.lean")) {
            return Ok(Some(format!("SomeLang.Std.{title}")));
        }
        let Ok(child) = path.strip_prefix(program.with_file_name("Proof")) else {
            continue;
        };
        let Some(module) = standard_module(sdk, program)? else {
            continue;
        };
        let mut name = module;
        for part in child.with_extension("").iter() {
            let part = part.to_string_lossy();
            if part.contains('.') {
                return Err(format!(
                    "invalid SDK proof module path '{}'",
                    path.display()
                ));
            }
            name.push('.');
            name.push_str(&part);
        }
        return Ok(Some(name));
    }
    Ok(None)
}

/// A direct editor request names a file in the checkout. Do not report
/// success for a different revision embedded in an older compiler.
fn check_checkout(sdk: &Sdk, path: &Path) -> Result<(), String> {
    let Some(bundle) = sdk.bundled(path) else {
        return Ok(());
    };
    let mismatch = |path: &Path| {
        format!(
            "SDK input '{}' differs from the bundled version. Run `cargo build` or the VS Code \
             task `some-lang: Check current source or proof` to refresh the compiler.",
            path.display()
        )
    };
    if !bundle.contains(path) {
        return Err(mismatch(path));
    }
    let root = Path::new(bundle.root);
    for &(file, ref asset) in bundle.files {
        if !file.ends_with(".lean") && !file.ends_with(".lang") && !file.ends_with("some.toml") {
            continue;
        }
        let file = root.join(file);
        if fs::read(&file).ok().as_deref() != Some(asset.bytes()) {
            return Err(mismatch(&file));
        }
    }
    Ok(())
}

pub(super) fn require(sdk: &Sdk, modules: &BTreeSet<String>) -> Result<(), String> {
    let mut builder = Builder::new(sdk);
    for module in modules {
        builder.ensure(module)?;
    }
    Ok(())
}

pub(super) struct Imports<'a> {
    pub sdk: &'a Sdk,
    pub paths: abi::List<(String, String)>,
}

pub(super) fn require_imports<'a>(sdk: &'a Sdk, text: &str) -> Result<Imports<'a>, String> {
    let mut builder = Builder::new(sdk);
    builder.imports(text)?;
    Ok(builder.resolved())
}

struct Source {
    path: PathBuf,
    program: Option<PathBuf>,
}

impl Source {
    fn for_module(sdk: &Sdk, name: &str) -> Result<Option<Self>, String> {
        if let Some(rest) = name.strip_prefix("SomeLang.Std.") {
            let (top, child) = rest.split_once('.').unwrap_or((rest, ""));
            let (_, program) = libraries(sdk)
                .find(|(title, _)| title == top)
                .ok_or_else(|| format!("the selected SDK has no proof library '{top}'"))?;
            let proof = if child.is_empty() {
                program.with_file_name(top)
            } else {
                program
                    .with_file_name("Proof")
                    .join(child.replace('.', "/"))
            };
            return Ok(Some(Self {
                path: proof.with_extension("lean"),
                program: Some(program.to_owned()),
            }));
        }
        if name == "SomeLang.Std" || name == "Examples" || name.starts_with("Examples.") {
            return Ok(Some(Self {
                path: Path::new(LEAN)
                    .join(name.replace('.', "/"))
                    .with_extension("lean"),
                program: None,
            }));
        }
        Ok(None)
    }

    fn text(&self, sdk: &Sdk, name: &str) -> Result<String, String> {
        if name == "SomeLang.Std" && sdk.explicit_root().is_none() {
            return Ok(include_str!("../../lean/SomeLang/Std.lean").to_owned());
        }
        if name == "SomeLang.Std" {
            // A partial SDK may export a different set of proof libraries.
            let mut text = String::from("import SomeLang\n");
            for (_, file) in libraries(sdk) {
                if let Some(module) = standard_module(sdk, file)? {
                    text.push_str(&format!("import {module}\n"));
                }
            }
            return Ok(text);
        }
        sdk.text(&self.path)
            .map(|source| source.into_owned())
            .map_err(|e| format!("{}: {e}", self.path.display()))
    }
}

struct Builder<'a> {
    sdk: &'a Sdk,
    objects: PathBuf,
    built: BTreeMap<String, u64>,
    visiting: BTreeSet<String>,
    messages: String,
}

impl<'a> Builder<'a> {
    fn new(sdk: &'a Sdk) -> Self {
        Self {
            sdk,
            objects: cache::root(sdk),
            built: BTreeMap::new(),
            visiting: BTreeSet::new(),
            messages: String::new(),
        }
    }

    // Lean resolves a package by its root name. Supply the precise checked
    // files for a custom SDK without shadowing the compiler's SomeLang modules.
    fn resolved(&self) -> Imports<'a> {
        let paths = abi::list(self.built.keys().map(|name| {
            let path = cache::object(&self.objects, name);
            abi::import_artifact(abi::string(name), abi::string(&path.to_string_lossy()))
        }));
        Imports {
            sdk: self.sdk,
            paths,
        }
    }

    fn imports(&mut self, text: &str) -> Result<Vec<u64>, String> {
        let names = abi::imports(abi::string(text)).result()?.text();
        let mut deps = Vec::new();
        for name in names.lines() {
            if let Some(source) = Source::for_module(self.sdk, name)? {
                deps.push(self.build(name, source)?);
            }
        }
        Ok(deps)
    }

    fn ensure(&mut self, name: &str) -> Result<(), String> {
        let source =
            Source::for_module(self.sdk, name)?.ok_or_else(|| format!("unknown module {name}"))?;
        self.build(name, source).map(|_| ())
    }

    fn build(&mut self, name: &str, source: Source) -> Result<u64, String> {
        if let Some(&id) = self.built.get(name) {
            return Ok(id);
        }
        if !self.visiting.insert(name.to_string()) {
            return Err(format!("cyclic Lean import at '{name}'"));
        }
        let text = source.text(self.sdk, name)?;
        let deps = self.imports(&text)?;
        self.visiting.remove(name);

        let artifact = cache::Artifact::new(&self.objects, name, &text, &deps);
        let imports = self.resolved();
        let id = artifact.build(&mut self.messages, |output| {
            let program = source
                .program
                .as_deref()
                .map(|p| load_with_sdk(p, "", imports.sdk))
                .transpose()?;
            elaborate(
                &source.path,
                &text,
                name,
                program.as_ref(),
                vec![],
                Some(output),
                imports,
            )
            .map_err(|e| format!("while checking {name}\n{e}"))
        })?;
        self.built.insert(name.to_owned(), id);
        Ok(id)
    }

    fn file(&mut self, path: &Path) -> Result<(), String> {
        let path = path
            .canonicalize()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if let Some(module) = library_file(self.sdk, &path)? {
            check_checkout(self.sdk, &path)?;
            return self.ensure(&module);
        }
        let companion = path.with_extension("lang");
        if adjacent(&companion).map_err(|e| e.to_string())? {
            let mut program = load_with_sdk(&companion, "", self.sdk)?;
            let result = if program.entry_main().is_some() {
                crate::driver::check_main(program, &crate::analysis::AnalysisLimits::default())
                    .map(|_| String::new())
            } else {
                super::proof::verify_library(&mut program)
            };
            let messages = result.map_err(|errors| {
                errors
                    .into_iter()
                    .map(|e| e.message)
                    .collect::<Vec<_>>()
                    .join("\n")
            })?;
            self.messages.push_str(&messages);
            return Ok(());
        }
        let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        self.imports(&text)?;
        let name = path.file_stem().unwrap().to_string_lossy();
        let messages = elaborate(
            &path,
            &text,
            &format!("Proof.{name}"),
            None,
            vec![],
            None,
            self.resolved(),
        )?;
        self.messages.push_str(&messages.messages);
        Ok(())
    }
}

pub(crate) fn check_proofs(check: Check<'_>, std_root: Option<&Path>) -> Result<String, String> {
    let sdk = Packages::proof_sdk(std_root)?;
    frontend(|| {
        let mut builder = Builder::new(&sdk);
        match check {
            Check::StandardLibrary => builder.ensure("SomeLang.Std")?,
            Check::File(path) => builder.file(path)?,
            Check::Suite => {
                builder.ensure("SomeLang.Std")?;
                builder.ensure("Examples")?;
                for dir in ["Tests", "Tests/assertions"] {
                    let mut tests: Vec<_> = fs::read_dir(Path::new(LEAN).join(dir))
                        .map_err(|e| e.to_string())?
                        .map(|item| item.map(|e| e.path()))
                        .collect::<Result<_, _>>()
                        .map_err(|e| e.to_string())?;
                    tests.sort();
                    for file in tests {
                        if file.extension().is_some_and(|ext| ext == "lean") {
                            builder.file(&file)?;
                        }
                    }
                }
            }
        }
        Ok(builder.messages)
    })
}
