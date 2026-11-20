//! Ahead-of-time compilation of capability-checked programs to host executables.

#[cfg(feature = "native")]
mod artifact;
#[cfg(feature = "native")]
mod debug;
#[cfg(feature = "native")]
mod emit;

#[cfg(feature = "native")]
use std::fs;
use std::path::{Path, PathBuf};
#[cfg(feature = "native")]
use std::process::Command;

use crate::driver::CheckedProgram;

#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions {
    pub emit_llvm: bool,
    pub debug: bool,
    pub optimize: bool,
}

pub(crate) fn arguments(args: &[String]) -> Result<(&Path, PathBuf, BuildOptions), String> {
    let mut args = args.iter().map(String::as_str);
    let mut entry = None;
    let mut output = None;
    let mut options = BuildOptions::default();
    while let Some(arg) = args.next() {
        match arg {
            "-g" => options.debug = true,
            "-O0" => options.optimize = false,
            "-O2" => options.optimize = true,
            "--emit-llvm" => options.emit_llvm = true,
            "-o" if output.is_none() => {
                output = Some(PathBuf::from(
                    args.next().ok_or("-o requires an output path")?,
                ))
            }
            flag if flag.starts_with('-') => {
                return Err(format!("unknown or repeated build option '{flag}'"))
            }
            path if entry.is_none() => entry = Some(Path::new(path)),
            _ => return Err("build requires exactly one entry file".into()),
        }
    }
    let entry = entry.ok_or("build requires an entry file")?;
    let output = output.unwrap_or_else(|| {
        entry.with_extension(if options.emit_llvm {
            "ll"
        } else {
            std::env::consts::EXE_EXTENSION
        })
    });
    Ok((entry, output, options))
}

#[cfg(not(feature = "native"))]
pub fn build(_: &CheckedProgram, _: &Path, _: BuildOptions) -> Result<(), String> {
    Err("native compilation requires the native Cargo feature".into())
}

#[cfg(feature = "native")]
pub fn build(checked: &CheckedProgram, output: &Path, options: BuildOptions) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if output.is_dir() {
        return Err(format!("output '{}' is a directory", output.display()));
    }
    if let Ok(existing) = output.canonicalize() {
        if checked
            .program
            .sources
            .iter_files()
            .any(|(_, file)| Path::new(file.name()).canonicalize().ok().as_ref() == Some(&existing))
        {
            return Err(format!(
                "output would overwrite source file '{}'",
                existing.display()
            ));
        }
    }
    let temp = tempfile::Builder::new()
        .prefix(".some-lang-")
        .tempdir_in(parent)
        .map_err(|e| {
            format!(
                "cannot create build directory under '{}': {e}",
                parent.display()
            )
        })?;
    let module = temp.path().join(if options.emit_llvm {
        "program.ll"
    } else {
        "program.o"
    });
    artifact::write(checked, options, &module)?;
    let artifact = if options.emit_llvm {
        module
    } else {
        for (name, text) in RUNTIME_FILES {
            fs::write(temp.path().join(name), text).map_err(|e| e.to_string())?;
        }
        let bin_dir = temp.path().join("bin");
        fs::create_dir(&bin_dir).map_err(|e| e.to_string())?;
        let executable = bin_dir.join(output.file_name().ok_or("missing output file name")?);
        let mut clang =
            Command::new(std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into()));
        clang.arg(if options.optimize { "-O2" } else { "-O0" });
        clang
            .arg("-std=c11")
            .arg("-pthread")
            .arg(&module)
            .args(
                RUNTIME_FILES
                    .iter()
                    .filter(|(name, _)| name.ends_with(".c"))
                    .map(|(name, _)| temp.path().join(name)),
            )
            .arg("-lm")
            .arg("-o")
            .arg(&executable);
        run_tool(&mut clang, "native link")?;
        #[cfg(target_os = "macos")]
        if options.debug {
            let mut bundle = output.as_os_str().to_owned();
            bundle.push(".dSYM");
            run_tool(
                Command::new("dsymutil")
                    .arg(&executable)
                    .arg("-o")
                    .arg(bundle),
                "dsymutil",
            )?;
        }
        executable
    };
    fs::rename(artifact, output).map_err(|e| format!("cannot install '{}': {e}", output.display()))
}

#[cfg(feature = "native")]
fn run_tool(command: &mut Command, step: &str) -> Result<(), String> {
    let result = command
        .output()
        .map_err(|error| format!("cannot start {step}: {error}"))?;
    if result.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{step} failed ({}):\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ))
    }
}

#[cfg(feature = "native")]
const RUNTIME_FILES: &[(&str, &str)] = &[
    ("rt.h", include_str!("rt.h")),
    ("rt.c", include_str!("rt.c")),
    ("calls.h", include_str!("calls.h")),
    ("calls.c", include_str!("calls.c")),
    ("numeric.c", include_str!("numeric.c")),
];
