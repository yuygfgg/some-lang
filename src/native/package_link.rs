//! Package and SDK inputs shared by the executable and interpreter C host.
use crate::native::LinkInputs;
use crate::package::{sdk::Bundle, CmakeTarget, PackageSource};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
};
// CMake bracket arguments preserve spaces, quotes and variable references.
pub(super) fn literal(s: &str) -> String {
    let mut equals = String::new();
    let end = format!("{s}]");
    while end.contains(&format!("]{equals}]")) {
        equals.push('=');
    }
    format!("[{equals}[{s}]{equals}]")
}

pub(crate) fn path_arg(path: &Path) -> Result<String, String> {
    path.to_str()
        .map(literal)
        .ok_or_else(|| format!("CMake requires a UTF-8 path: {}", path.display()))
}

pub(crate) fn write_changed(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if fs::read(path).is_ok_and(|existing| existing == bytes) {
        return Ok(());
    }
    fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

// Keep stable paths and timestamps for CMake. Importing one component must
// not unpack another component's resources, such as SQLite's C sources.
fn extract_component(bundle: &Bundle, component: &Path, sdk_dir: &Path) -> Result<(), String> {
    for (name, asset) in bundle.files {
        if !Path::new(name).starts_with(component) {
            continue;
        }
        let file = sdk_dir.join(name);
        fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
        write_changed(&file, asset.bytes())?;
    }
    Ok(())
}

pub(crate) fn append_packages(
    script: &mut String,
    root: &Path,
    targets: &[&CmakeTarget],
    inputs: &LinkInputs,
) -> Result<(), String> {
    let mut dirs = BTreeSet::new();
    let mut names = BTreeMap::new();
    let mut extracted = BTreeSet::new();
    let sdk_dir = root.join("sdk").join(env!("SOME_LANG_SDK_ID"));
    for target in targets {
        let path = match target.source {
            PackageSource::Local | PackageSource::LocalSdk => target.path.clone(),
            PackageSource::Bundled(bundle) => {
                let component = target.package_root.strip_prefix(bundle.root).unwrap();
                if extracted.insert(component) {
                    extract_component(bundle, component, &sdk_dir)?;
                }
                sdk_dir.join(target.path.strip_prefix(bundle.root).unwrap())
            }
        };
        if !path.is_file() {
            return Err(format!(
                "missing CMake build file '{}'",
                target.path.display()
            ));
        }
        let source_dir = path.parent().unwrap();
        let directory = source_dir
            .canonicalize()
            .map_err(|e| format!("{}: {e}", source_dir.display()))?;
        let dir = directory.as_path();
        if let Some(previous) = names.insert(&target.target, dir.to_owned()) {
            if previous == dir {
                continue;
            }
            return Err(format!(
                "CMake target '{}' is declared by both {} and {}",
                target.target,
                previous.display(),
                dir.display()
            ));
        }
        if dirs.insert(dir.to_owned()) {
            writeln!(script, "set(SOME_FFI_PACKAGE {})", target.ffi_package).unwrap();
            writeln!(
                script,
                "add_subdirectory({} pkg-{} EXCLUDE_FROM_ALL)",
                path_arg(dir)?,
                dirs.len()
            )
            .unwrap();
        }
        let name = literal(&target.target);
        writeln!(
            script,
            "if(NOT TARGET {name})\n  message(FATAL_ERROR \"Missing package target: {}\")\nendif()",
            target.target
        )
        .unwrap();
        writeln!(script, "target_link_libraries(some_program PRIVATE {name})").unwrap();
    }
    for dir in &inputs.library_dirs {
        let dir = std::path::absolute(dir).map_err(|e| e.to_string())?;
        writeln!(
            script,
            "target_link_directories(some_program PRIVATE {})",
            path_arg(&dir)?
        )
        .unwrap();
    }
    for lib in &inputs.libraries {
        writeln!(
            script,
            "target_link_libraries(some_program PRIVATE {})",
            literal(&format!("-l{lib}"))
        )
        .unwrap();
    }
    Ok(())
}

#[test]
fn bundled_sources_follow_the_selected_native_components() {
    use crate::{native::NativeTarget, package::Selection};

    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("sdk").join(env!("SOME_LANG_SDK_ID"));
    let packages = Selection::default()
        .resolve(Some("main.lang".into()))
        .unwrap()
        .packages;
    let extract = |module| {
        let mut active = packages.clone();
        active.visit(&packages.resolve_import(module, dir.path()).unwrap());
        let inputs = active.into_build_inputs(&Default::default());
        append_packages(
            &mut String::new(),
            dir.path(),
            &inputs.targets(NativeTarget::LinuxX86_64),
            &LinkInputs::default(),
        )
        .unwrap();
    };

    extract("/net");
    assert!(cache.join("net/sockets.c").is_file());
    assert!(!cache.join("sqlite").exists());
    extract("/sqlite");
    let source = packages.sdk.root.join("sqlite/vendor");
    for name in ["sqlite3.c", "sqlite3.h", "LICENSE-SQLITE.txt"] {
        let expected = fs::read(source.join(name)).unwrap();
        let actual = fs::read(cache.join("sqlite/vendor").join(name)).unwrap();
        assert!(actual == expected, "SDK changed the contents of {name}");
    }
}
