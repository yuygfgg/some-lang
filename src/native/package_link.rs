//! Package and SDK inputs shared by the executable and interpreter C host.
use crate::native::LinkInputs;
use crate::package::{CmakeTarget, PackageSource};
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

pub(super) fn write_changed(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if fs::read(path).is_ok_and(|existing| existing == bytes) {
        return Ok(());
    }
    fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) fn append_packages(
    script: &mut String,
    root: &Path,
    targets: &[&CmakeTarget],
    inputs: &LinkInputs,
) -> Result<(), String> {
    let mut dirs = BTreeSet::new();
    let mut names = BTreeMap::new();
    // CMake requires a real source tree. Keep the bundled SDK in this output's
    // locked build cache so incremental builds see stable paths and timestamps.
    let sdk_dir = root.join("sdk").join(env!("SOME_LANG_SDK_ID"));
    if let Some(bundle) = targets.iter().find_map(|t| match t.source {
        PackageSource::Bundled(bundle) => Some(bundle),
        _ => None,
    }) {
        for (name, contents) in bundle.files {
            let file = sdk_dir.join(name);
            fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
            write_changed(&file, contents)?;
        }
    }
    for target in targets {
        let path = match target.source {
            PackageSource::Local | PackageSource::LocalSdk => target.path.clone(),
            PackageSource::Bundled(bundle) => {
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
