//! Link compiler-owned objects with the package-owned CMake target graph.

use super::package_link::{append_packages, literal, path_arg, write_changed};
use super::{run_tool, BuildOptions, LinkInputs, NativeObjects};
use crate::package::CmakeTarget;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;
use std::process::Command;

const HEADERS: [&str; 2] = ["some_lang_ffi.h", "some_event.h"];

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
    for header in HEADERS {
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
    append_packages(&mut script, root, targets, inputs)?;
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
    // The first invocation has no executable yet. Resolve the parent now so
    // a symlink in its path does not change the cache key on the second one.
    let parent = output
        .parent()
        .unwrap()
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let output = parent.join(output.file_name().unwrap());
    let root = parent
        .join(".some-build")
        .join(output.file_name().unwrap())
        .join(objects.target.triple())
        .join(profile);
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
    // Make can miss changes within one clock tick. Give each package
    // graph and ABI its own build tree, independent of the program bytes.
    let mut key = DefaultHasher::new();
    script.hash(&mut key);
    include_bytes!("link.cmake").hash(&mut key);
    for header in HEADERS {
        fs::read(objects.include.join(header))
            .map_err(|e| e.to_string())?
            .hash(&mut key);
    }
    for arg in configure.get_args() {
        arg.hash(&mut key);
    }
    std::env::var_os("CMAKE_GENERATOR").hash(&mut key);
    // find_package caches the selected <Package>_DIR in the build tree.
    std::env::var_os("CMAKE_PREFIX_PATH").hash(&mut key);
    let build = root.join("build").join(format!("{:016x}", key.finish()));
    configure.arg("-B").arg(&build);
    run_tool(&mut configure, "configure CMake packages")?;
    let sources = fs::read(build.join("package-inputs")).map_err(|e| e.to_string())?;
    let previous = build.join("built-inputs");
    let mut compile = Command::new("cmake");
    compile.arg("--build").arg(&build);
    if previous.exists() && fs::read(&previous).map_err(|e| e.to_string())? != sources {
        compile.arg("--clean-first");
    }
    // An interrupted build can leave a mix of old and new package objects.
    // Commit the source record only after staging the new executable.
    write_changed(&previous, b"")?;
    run_tool(
        compile.args(["--config", profile, "--target", "some_program"]),
        "build CMake packages",
    )?;
    // Only the package objects stay cached. Removing the link output makes
    // the next build link fresh program objects even within the same tick.
    fs::rename(build.join("out").join(profile).join("some_program"), staged)
        .map_err(|e| format!("cannot stage linked executable: {e}"))?;
    write_changed(&previous, &sources)?;
    Ok(lock)
}
