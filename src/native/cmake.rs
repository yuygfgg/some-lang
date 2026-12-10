//! Link compiler-owned objects with the package-owned CMake target graph.

use super::{run_tool, BuildOptions, LinkInputs, NativeObjects};
use crate::package::{sdk, CmakeTarget, PackageSource};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

// CMake bracket arguments preserve spaces, quotes and variable references.
fn literal(s: &str) -> String {
    let mut equals = String::new();
    let end = format!("{s}]");
    while end.contains(&format!("]{equals}]")) {
        equals.push('=');
    }
    format!("[{equals}[{s}]{equals}]")
}

fn path_arg(path: &Path) -> Result<String, String> {
    path.to_str()
        .map(literal)
        .ok_or_else(|| format!("CMake requires a UTF-8 path: {}", path.display()))
}

fn inputs_file(
    root: &Path,
    output: &Path,
    objects: &NativeObjects,
    targets: &[&CmakeTarget],
    inputs: &LinkInputs,
) -> Result<String, String> {
    let include = root.join("include");
    let object_dir = root.join("objects");
    for dir in [&include, &object_dir] {
        fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    for header in ["some_lang_ffi.h", "some_event.h"] {
        sync_file(&objects.include.join(header), &include.join(header))?;
    }
    let mut script = format!("set(SOME_FFI_INCLUDE_DIR {})\n", path_arg(&include)?);
    let output = output.canonicalize().unwrap_or_else(|_| output.to_owned());
    writeln!(script, "set(SOME_FINAL_OUTPUT {})", path_arg(&output)?).unwrap();
    for file in &objects.files {
        let cached = object_dir.join(file.file_name().unwrap());
        sync_file(file, &cached)?;
        let file = path_arg(&cached)?;
        writeln!(
            script,
            "set_source_files_properties({file} PROPERTIES EXTERNAL_OBJECT TRUE LANGUAGE C)"
        )
        .unwrap();
        writeln!(script, "target_sources(some_program PRIVATE {file})").unwrap();
    }
    let mut dirs = BTreeSet::new();
    let mut names = BTreeMap::new();
    // CMake requires a real source tree. Keep the bundled SDK in this output's
    // locked build cache so incremental builds see stable paths and timestamps.
    let sdk_dir = root.join("sdk").join(env!("SOME_LANG_SDK_ID"));
    if targets.iter().any(|t| t.source == PackageSource::Bundled) {
        for (name, contents) in sdk::FILES {
            let file = sdk_dir.join(name);
            fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
            write_changed(&file, contents)?;
        }
    }
    for target in targets {
        let path = match target.source {
            PackageSource::Local | PackageSource::LocalSdk => target.path.clone(),
            PackageSource::Bundled => sdk_dir.join(target.path.strip_prefix(sdk::ROOT).unwrap()),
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
    let runtime = object_dir.join(objects.runtime.file_name().unwrap());
    sync_file(&objects.runtime, &runtime)?;
    writeln!(
        script,
        "target_link_libraries(some_program PRIVATE {})",
        path_arg(&runtime)?
    )
    .unwrap();
    for flag in objects.link_flags() {
        writeln!(
            script,
            "target_link_libraries(some_program PRIVATE {})",
            literal(flag)
        )
        .unwrap();
    }
    Ok(script)
}

fn write_changed(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if fs::read(path).is_ok_and(|existing| existing == bytes) {
        return Ok(());
    }
    fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn sync_file(source: &Path, destination: &Path) -> Result<(), String> {
    let bytes = fs::read(source).map_err(|e| format!("{}: {e}", source.display()))?;
    write_changed(destination, &bytes)
}

fn definition(name: &str, value: impl AsRef<std::ffi::OsStr>) -> OsString {
    let mut arg = OsString::from(format!("-D{name}="));
    arg.push(value);
    arg
}

pub(super) fn link(
    objects: &NativeObjects,
    targets: &[&CmakeTarget],
    inputs: &LinkInputs,
    options: BuildOptions,
    output: &Path,
    staged: &Path,
) -> Result<fs::File, String> {
    let profile = match (options.optimize, options.debug) {
        (true, true) => "RelWithDebInfo",
        (true, false) => "Release",
        (false, _) => "Debug",
    };
    let output = std::path::absolute(output).map_err(|e| e.to_string())?;
    let root = output
        .parent()
        .unwrap()
        .join(".some-build")
        .join(output.file_name().unwrap())
        .join(objects.target.triple())
        .join(profile);
    let build = root.join("build");
    fs::create_dir_all(&root).map_err(|e| format!("{}: {e}", root.display()))?;
    // All CMake invocations for an output share its package build products.
    // The caller holds the lock through publication of the staged executable.
    let lock = fs::File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(root.join("build.lock"))
        .map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    let script = inputs_file(&root, &output, objects, targets, inputs)?;
    write_changed(&root.join("CMakeLists.txt"), include_bytes!("link.cmake"))?;
    write_changed(&root.join("inputs.cmake"), script.as_bytes())?;
    let mut configure = Command::new("cmake");
    configure
        .arg("-S")
        .arg(&root)
        .arg("-B")
        .arg(&build)
        .arg(definition("CMAKE_BUILD_TYPE", profile));
    if objects.target.is_darwin() {
        configure.arg(definition("CMAKE_OSX_ARCHITECTURES", objects.target.arch()));
        for (key, env) in [
            ("CMAKE_OSX_SYSROOT", "SDKROOT"),
            ("CMAKE_OSX_DEPLOYMENT_TARGET", "MACOSX_DEPLOYMENT_TARGET"),
        ] {
            configure.arg(definition(key, std::env::var_os(env).unwrap_or_default()));
        }
    }
    if let Some(clang) = std::env::var_os("SOME_LANG_CLANG") {
        configure.arg(definition("CMAKE_C_COMPILER", clang));
    }
    run_tool(&mut configure, "configure CMake packages")?;
    run_tool(
        Command::new("cmake").arg("--build").arg(&build).args([
            "--config",
            profile,
            "--target",
            "some_program",
        ]),
        "build CMake packages",
    )?;
    fs::copy(build.join("out").join(profile).join("some_program"), staged)
        .map_err(|e| format!("cannot stage linked executable: {e}"))?;
    Ok(lock)
}
