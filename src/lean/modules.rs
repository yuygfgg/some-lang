//! Build proof modules in Lean import order. Only the embedded frontend
//! creates an object file. Publish the file after kernel replay and audit.

mod cache;
mod certificate;
mod laws;
mod plan;

use super::proof::{elaborate, frontend, load_with_sdk};
use super::{abi, foreign};
use crate::driver::CompiledProgram;
use crate::ids::{BodyId, FileId};
use crate::package::sdk::{adjacent, Sdk};
use crate::package::Packages;
pub(super) use cache::Inputs;
pub(super) use certificate::CertificateMode;
pub(crate) use laws::editor_laws;
pub(super) use laws::{Export as LawExport, LawImports, LawLoader};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const LEAN: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/lean");
const OBJECTS: &str = env!("SOME_LEAN_MODULES");
const TOOLCHAIN_ROOTS: &[&str] = &["Init", "Lean", "Std", "Lake"];

// Lean searches LEAN_PATH before the toolchain, but the compiler's package
// directory comes first. A replacement toolchain root also affects the
// implicit imports of an otherwise ordinary proof.
fn toolchain_overridden() -> bool {
    let Some(paths) = std::env::var_os("LEAN_PATH") else {
        return false;
    };
    let builtin = Path::new(env!("SOME_LEAN_SYSROOT")).join("lib/lean");
    std::env::split_paths(&paths)
        .take_while(|dir| dir != &builtin)
        .any(|dir| {
            TOOLCHAIN_ROOTS.iter().any(|root| {
                let path = dir.join(root);
                path.is_dir() || path.with_extension("olean").exists()
            })
        })
}

fn fixed_import(name: &str) -> bool {
    let root = name.split('.').next().unwrap_or_default();
    match root {
        "SomeLang" => !name.starts_with("SomeLang.Foreign."),
        "Crush" => true,
        _ => TOOLCHAIN_ROOTS.contains(&root),
    }
}

pub(crate) enum Check<'a> {
    StandardLibrary,
    Suite,
    File(&'a Path),
}

/// SDK proof modules keep their existing capitalized names.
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

fn module_name(path: &Path) -> Result<String, String> {
    let stem = path.with_extension("");
    let mut parts = Vec::new();
    for part in &stem {
        let Some(part) = part.to_str().filter(|name| !name.contains('.')) else {
            return Err(format!("invalid proof module path '{}'", path.display()));
        };
        parts.push(part);
    }
    Ok(parts.join("."))
}

/// A direct check should publish the same object that an import and the
/// Lean editor use. SDK libraries and optional examples have separate roots.
fn module_for_file(sdk: &Sdk, path: &Path) -> Result<Option<String>, String> {
    if let Ok(file) = path.strip_prefix(LEAN) {
        if file.with_extension("").starts_with("Examples") {
            return module_name(file).map(Some);
        }
    }
    for (title, program) in libraries(sdk) {
        if path == program.with_file_name(format!("{title}.lean")) {
            return Ok(Some(format!("SomeLang.Std.{title}")));
        }
        let Ok(child) = path.strip_prefix(program.with_file_name("Proof")) else {
            continue;
        };
        return Ok(Some(format!(
            "SomeLang.Std.{title}.{}",
            module_name(child)?
        )));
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
    pub paths: Vec<abi::Owned<abi::ImportArtifact>>,
    dependencies: Option<Vec<certificate::Dependency>>,
    // Retain the checked versions until the frontend has opened the files.
    _locks: Vec<fs::File>,
}

pub(super) fn require_imports<'a>(
    program: &'a CompiledProgram,
    text: &str,
) -> Result<Imports<'a>, String> {
    let mut builder = Builder::for_program(program);
    builder.imports(text)?;
    builder.resolved()
}

/// Only a body defined by an actual export can request a provider.
/// A local module may have the same file stem and the same function name.
fn assertion_providers(
    program: &CompiledProgram,
    bodies: &BTreeSet<BodyId>,
    local: &BTreeMap<String, PathBuf>,
) -> Result<BTreeSet<String>, String> {
    let sdk = &program.sdk;
    let exports: BTreeMap<_, _> = libraries(sdk)
        .map(|(title, path)| (path, format!("SomeLang.Std.{title}")))
        .chain(
            local
                .iter()
                .map(|(name, path)| (path.as_path(), name.clone())),
        )
        .collect();
    let mut providers = BTreeSet::new();
    for &body in bodies {
        let Some((file, function)) = program.function_identifier(body) else {
            continue;
        };
        if !program.package_inputs.proofs.reuses(file) {
            continue;
        }
        let Some(path) = program.sources.file_name(file).map(Path::new) else {
            continue;
        };
        let Some(module) = exports.get(path) else {
            continue;
        };
        let proof = path
            .with_file_name("Proof")
            .join("Auto")
            .join(format!("{function}.lean"));
        if sdk
            .has_file(&proof)
            .map_err(|e| format!("{}: {e}", proof.display()))?
        {
            providers.insert(format!("{module}.Auto.{function}"));
        }
    }
    Ok(providers)
}

/// Load checked call theorems independently from foreign specifications.
pub(super) fn assertion_imports<'a>(
    program: &'a CompiledProgram,
    bodies: &BTreeSet<BodyId>,
    text: &str,
    laws: &LawImports,
) -> Result<Imports<'a>, String> {
    let mut builder = Builder::for_program(program);
    // Use the exact checked objects whose exports supplied the law signatures.
    // read_lock rejects a replacement between lookup and proof elaboration.
    builder.built.clone_from(&laws.built);
    let tracked = builder.imports(text)?.iter().all(Option::is_some);
    let mut providers = assertion_providers(program, bodies, &builder.local)?;
    for module in &providers {
        builder.ensure(module)?;
    }
    providers.extend(laws.direct.iter().cloned());
    let mut owners: BTreeSet<_> = program
        .foreign_functions()
        .filter(|(id, _, _)| bodies.contains(id))
        .map(|(_, _, def)| def.span.file)
        .collect();
    if !owners.is_empty() {
        owners.insert(program.file);
    }
    let mut shadows = Vec::new();
    for (file, source) in program
        .source_modules()
        .filter(|(id, _)| owners.contains(id))
    {
        let path = source.with_extension("ffi.lean");
        if program
            .sdk
            .has_file(&path)
            .map_err(|e| format!("{}: {e}", path.display()))?
        {
            shadows.push(builder.shadow(program, file, &path)?);
        }
    }
    let mut imports = builder.with_automatic_imports(&providers, &shadows)?;
    if !tracked {
        imports.dependencies = None;
    }
    Ok(imports)
}

struct Source {
    path: PathBuf,
    program: Option<PathBuf>,
}

impl Source {
    fn library(program: &Path, child: &str, index: PathBuf) -> Result<Self, String> {
        let path = if child.is_empty() {
            index
        } else {
            let mut path = program.with_file_name("Proof");
            for part in child.split('.') {
                if part.is_empty() || part.contains(['/', '\\']) {
                    return Err(format!("invalid proof module name '{child}'"));
                }
                path.push(part);
            }
            path
        };
        Ok(Self {
            path: path.with_extension("lean"),
            program: Some(program.to_owned()),
        })
    }

    fn for_module(builder: &Builder, name: &str) -> Result<Option<Self>, String> {
        if name.starts_with("SomeLang.Packages.") {
            // Use the longest matching export for a nested name such as a/b.
            let mut prefix = name;
            while !builder.local.contains_key(prefix) {
                let Some((parent, _)) = prefix.rsplit_once('.') else {
                    return Err(format!("no package exports a proof library for '{name}'"));
                };
                prefix = parent;
            }
            let program = &builder.local[prefix];
            let child = name[prefix.len()..].strip_prefix('.').unwrap_or_default();
            return Self::library(program, child, program.clone()).map(Some);
        }
        if let Some(rest) = name.strip_prefix("SomeLang.Std.") {
            let (top, child) = rest.split_once('.').unwrap_or((rest, ""));
            let (_, program) = libraries(builder.sdk)
                .find(|(title, _)| title == top)
                .ok_or_else(|| format!("the selected SDK has no proof library '{top}'"))?;
            return Self::library(program, child, program.with_file_name(top)).map(Some);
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

type LawInputs = BTreeMap<String, (u64, Vec<String>)>;

struct Builder<'a> {
    sdk: &'a Sdk,
    objects: PathBuf,
    local: BTreeMap<String, PathBuf>,
    local_objects: PathBuf,
    /// Source fingerprints and direct imports for proof-only navigation.
    law_inputs: Option<LawInputs>,
    built: BTreeMap<String, cache::Checked>,
    toolchain_overridden: bool,
    compiler: Option<&'a Path>,
    messages: String,
}

impl<'a> Builder<'a> {
    fn new(sdk: &'a Sdk) -> Self {
        Self {
            sdk,
            objects: cache::root(sdk),
            local: BTreeMap::new(),
            local_objects: PathBuf::new(),
            law_inputs: None,
            built: BTreeMap::new(),
            toolchain_overridden: toolchain_overridden(),
            compiler: None,
            messages: String::new(),
        }
    }

    fn for_program(program: &'a CompiledProgram) -> Self {
        let mut builder = Self::new(&program.sdk);
        let source = program
            .sources
            .file_name(program.file)
            .unwrap_or("main.lang");
        builder.set_libraries(Path::new(source), &program.package_inputs.libraries);
        builder
    }

    fn set_libraries(&mut self, caller: &Path, exports: &BTreeMap<String, PathBuf>) {
        self.local_objects = caller
            .parent()
            .unwrap_or(Path::new("."))
            .join(".some-build/lean");
        self.local = exports
            .iter()
            .map(|(name, path)| {
                (
                    format!("SomeLang.Packages.{}", name.replace('/', ".")),
                    path.clone(),
                )
            })
            .collect();
    }

    // Lean resolves a package by its root name. Supply the precise checked
    // files for a custom SDK without shadowing the compiler's SomeLang modules.
    fn resolved(&self) -> Result<Imports<'a>, String> {
        self.with_automatic_imports(&BTreeSet::new(), &[])
    }

    fn with_automatic_imports(
        &self,
        providers: &BTreeSet<String>,
        shadows: &[(String, cache::Checked)],
    ) -> Result<Imports<'a>, String> {
        let modules = self
            .built
            .iter()
            .map(|(name, checked)| (name, checked, providers.contains(name)))
            .chain(shadows.iter().map(|(name, checked)| (name, checked, true)));
        let mut paths = Vec::new();
        let mut locks = Vec::new();
        let mut dependencies =
            (!self.toolchain_overridden && self.sdk.explicit_root().is_none()).then(Vec::new);
        for (name, checked, automatic) in modules {
            locks.push(checked.read_lock()?);
            if checked.import_id().is_none() || !checked.path().starts_with(&self.objects) {
                dependencies = None;
            } else if let Some(deps) = &mut dependencies {
                deps.push(certificate::Dependency {
                    name: name.clone(),
                    path: checked.path().to_owned(),
                    automatic,
                });
            }
            paths.push(abi::import_artifact(
                abi::string(name),
                abi::string(&checked.path().to_string_lossy()),
                automatic.into(),
            ));
        }
        Ok(Imports {
            sdk: self.sdk,
            paths,
            dependencies,
            _locks: locks,
        })
    }

    fn shadow(
        &mut self,
        program: &CompiledProgram,
        file: FileId,
        path: &Path,
    ) -> Result<(String, cache::Checked), String> {
        if self.sdk.bundled(path).is_none() {
            let meta = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
            if !meta.is_file() {
                return Err(format!(
                    "{}: expected a regular shadow file",
                    path.display()
                ));
            }
        }
        let text = self
            .sdk
            .text(path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let decls = foreign::declarations(program, file)?;
        let mut deps = self.imports(&text)?;
        deps.push(Some(decls.fingerprint));
        let scope = if decls.entry { "Entry" } else { "Library" };
        let name = format!("SomeLang.Foreign.{scope}.F{:016x}", cache::hash(path));
        // Store project proofs beside the caller, including shadows from
        // dependencies whose source trees can be read-only.
        let root = if self.sdk.bundled(path).is_some() || path.starts_with(&self.sdk.root) {
            &self.objects
        } else {
            &self.local_objects
        };
        let artifact = cache::Artifact::new(root, &name, &text, &deps);
        let mut messages = String::new();
        let checked = artifact.build(&mut messages, |output| {
            let imports = self.resolved()?;
            foreign::compile(path, &text, &name, decls, imports, output)
                .map_err(|e| format!("while checking {}\n{e}", path.display()))
        })?;
        self.messages.push_str(&messages);
        Ok((name, checked))
    }

    fn check_shadow(&mut self, path: &Path) -> Result<(), String> {
        let source = path.with_extension("").with_extension("lang");
        let program = load_with_sdk(&source, "", self.sdk)?;
        self.set_libraries(path, &program.package_inputs.libraries);
        self.shadow(&program, program.file, path).map(|_| ())
    }

    fn standard_library(&mut self) -> Result<(), String> {
        self.ensure("SomeLang.Std")?;
        for path in self.sdk.proof_files().map_err(|e| e.to_string())? {
            if path.as_os_str().as_encoded_bytes().ends_with(b".ffi.lean") {
                self.check_shadow(&path)?;
            } else if path.parent().is_some_and(|dir| dir.ends_with("Proof/Auto")) {
                if let Some(provider) = module_for_file(self.sdk, &path)? {
                    self.ensure(&provider)?;
                }
            }
        }
        Ok(())
    }

    fn file(&mut self, path: &Path) -> Result<(), String> {
        // The name beside the declaration selects the module, the source
        // program and the ABI. A file link can share the proof text only.
        let name = path
            .file_name()
            .ok_or_else(|| format!("expected a proof file at '{}'", path.display()))?;
        let path = path
            .with_file_name(".")
            .canonicalize()
            .map_err(|e| format!("{}: {e}", path.display()))?
            .join(name);
        if path.to_string_lossy().ends_with(".ffi.lean") {
            check_checkout(self.sdk, &path)?;
            return self.check_shadow(&path);
        }
        if let Some(module) = module_for_file(self.sdk, &path)? {
            check_checkout(self.sdk, &path)?;
            return self.ensure(&module);
        }
        let companion = path.with_extension("lang");
        if adjacent(&companion).map_err(|e| e.to_string())? {
            let mut program = load_with_sdk(&companion, "", self.sdk)?;
            let result = super::proof::verify_companion(&mut program, &path);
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
        if !path.starts_with(LEAN) && !path.starts_with(&self.sdk.root) {
            let packages = Packages::for_module(&path, self.sdk.clone())?;
            self.set_libraries(&path, &packages.library_exports());
            for (module, program) in &self.local {
                if let Ok(child) = path.strip_prefix(program.with_file_name("Proof")) {
                    return self.ensure(&format!("{module}.{}", module_name(child)?));
                }
            }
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
            self.resolved()?,
        )
        .map_err(|e| e.message)?;
        self.messages.push_str(&messages.messages);
        Ok(())
    }
}

pub(crate) fn check_proofs(
    check: Check<'_>,
    std_root: Option<&Path>,
    compiler: Option<&Path>,
) -> Result<String, String> {
    let sdk = Packages::proof_sdk(std_root)?;
    frontend(|| {
        let mut builder = Builder::new(&sdk);
        builder.compiler = compiler;
        match check {
            Check::StandardLibrary => builder.standard_library()?,
            Check::File(path) => builder.file(path)?,
            Check::Suite => {
                builder.standard_library()?;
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
