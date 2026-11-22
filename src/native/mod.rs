//! Ahead-of-time compilation of capability-checked programs to host executables.

#[cfg(feature = "native")]
mod artifact;
#[cfg(feature = "native")]
mod debug;
#[cfg(feature = "native")]
mod emit;
#[cfg(feature = "native")]
mod ffi;
#[cfg(feature = "native")]
mod stack_abi;
#[cfg(feature = "native")]
mod stack_codegen;
mod target;
pub use target::DarwinTarget;

#[cfg(feature = "native")]
use std::fs;
use std::path::{Path, PathBuf};
#[cfg(feature = "native")]
use std::process::Command;

use crate::driver::CheckedProgram;

#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions {
    pub target: Option<DarwinTarget>,
    pub emit_llvm: bool,
    pub debug: bool,
    pub optimize: bool,
}

#[derive(Debug, Default)]
pub struct LinkInputs {
    pub c_shims: Vec<PathBuf>,
    pub include_dirs: Vec<PathBuf>,
    pub library_dirs: Vec<PathBuf>,
    pub libraries: Vec<String>,
}

pub(crate) fn arguments(
    args: &[String],
) -> Result<(&Path, PathBuf, BuildOptions, LinkInputs), String> {
    let mut args = args.iter().map(String::as_str);
    let mut entry = None;
    let mut output = None;
    let mut options = BuildOptions::default();
    let mut inputs = LinkInputs::default();
    while let Some(arg) = args.next() {
        match arg {
            "--target" if options.target.is_none() => {
                options.target = Some(
                    args.next()
                        .ok_or("--target requires a target triple")?
                        .parse()?,
                );
            }
            "-g" => options.debug = true,
            "-O0" => options.optimize = false,
            "-O2" => options.optimize = true,
            "--emit-llvm" => options.emit_llvm = true,
            "--c-shim" => inputs.c_shims.push(
                args.next()
                    .ok_or("--c-shim requires a C source path")?
                    .into(),
            ),
            flag if ["-I", "-L", "-l"]
                .iter()
                .any(|prefix| flag.starts_with(prefix)) =>
            {
                let (kind, attached) = flag.split_at(2);
                let value = if attached.is_empty() {
                    args.next()
                        .ok_or_else(|| format!("{kind} requires an argument"))?
                } else {
                    attached
                };
                match kind {
                    "-I" => inputs.include_dirs.push(value.into()),
                    "-L" => inputs.library_dirs.push(value.into()),
                    _ => inputs.libraries.push(value.to_owned()),
                }
            }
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
    Ok((entry, output, options, inputs))
}

pub fn build(checked: &CheckedProgram, output: &Path, options: BuildOptions) -> Result<(), String> {
    build_with_inputs(checked, output, options, &LinkInputs::default())
}

#[cfg(not(feature = "native"))]
pub fn build_with_inputs(
    _: &CheckedProgram,
    _: &Path,
    _: BuildOptions,
    _: &LinkInputs,
) -> Result<(), String> {
    Err("native compilation requires the native Cargo feature".into())
}

#[cfg(feature = "native")]
pub fn build_with_inputs(
    checked: &CheckedProgram,
    output: &Path,
    options: BuildOptions,
    inputs: &LinkInputs,
) -> Result<(), String> {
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
            .map(|(_, file)| Path::new(file.name()))
            .chain(inputs.c_shims.iter().map(PathBuf::as_path))
            .any(|path| path.canonicalize().ok().as_ref() == Some(&existing))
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
    let target = match options.target {
        Some(target) => target,
        None => DarwinTarget::from_env()?,
    };
    let adapters = ffi::adapters(checked)?;
    let (bitcode, mut objects) = compile_shims(temp.path(), adapters, target, options, inputs)?;
    objects.extend(artifact::write(
        checked,
        target,
        options,
        &module,
        bitcode.as_deref(),
    )?);
    let artifact = if options.emit_llvm {
        module
    } else {
        let bin_dir = temp.path().join("bin");
        fs::create_dir(&bin_dir).map_err(|e| e.to_string())?;
        let executable = bin_dir.join(output.file_name().ok_or("missing output file name")?);
        let mut clang =
            Command::new(std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into()));
        clang
            .args(["-target", target.triple(), "-pthread"])
            .arg(&module)
            .args(objects);
        for dir in &inputs.library_dirs {
            clang.arg("-L").arg(dir);
        }
        for lib in &inputs.libraries {
            clang.arg(format!("-l{lib}"));
        }
        clang.arg("-lm").arg("-o").arg(&executable);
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
fn compile_shims(
    dir: &Path,
    adapters: Option<ffi::AdapterSource>,
    target: DarwinTarget,
    options: BuildOptions,
    inputs: &LinkInputs,
) -> Result<(Option<Vec<u8>>, Vec<PathBuf>), String> {
    let write = |name: &str, contents: &str| {
        let path = dir.join(name);
        fs::write(&path, contents)
            .map_err(|e| format!("cannot write '{}': {e}", path.display()))?;
        Ok::<_, String>(path)
    };
    let compiler = || {
        let mut cmd = Command::new(
            std::env::var_os("SOME_LANG_BITCODE_CLANG")
                .unwrap_or_else(|| env!("SOME_LANG_BITCODE_CLANG").into()),
        );
        cmd.args(["-target", target.triple(), "-std=c11", "-fPIC"]);
        cmd
    };
    let include_dir = dir.join("include");
    let header = include_dir.join("some_lang_ffi.h");
    let bitcode = if let Some(adapters) = adapters {
        fs::create_dir(&include_dir).map_err(|e| e.to_string())?;
        write("include/some_lang_ffi.h", &adapters.header)?;
        write("include/some_event.h", include_str!("some_event.h"))?;
        write("rt.h", include_str!("rt.h"))?;
        let source = write("adapters.c", &adapters.source)?;
        let bc = dir.join("adapters.bc");
        run_tool(
            compiler()
                .args([
                    "-O1",
                    "-Xclang",
                    "-disable-llvm-passes",
                    "-emit-llvm",
                    "-c",
                    "-I",
                ])
                .arg(&include_dir)
                .arg(&source)
                .arg("-o")
                .arg(&bc),
            "compile FFI adapters",
        )?;
        Some(fs::read(bc).map_err(|e| e.to_string())?)
    } else {
        None
    };
    let mut objects = Vec::new();
    for (index, source) in inputs.c_shims.iter().enumerate() {
        // Keep the supplied directory for the shim's quoted includes, even
        // when the input is a symlink. An absolute path also handles "-*.c".
        let source = std::path::absolute(source)
            .map_err(|e| format!("cannot locate C shim '{}': {e}", source.display()))?;
        let mut cmd = compiler();
        cmd.args(["-x", "c"]);
        if bitcode.is_some() {
            cmd.arg("-I").arg(&include_dir).arg("-include").arg(&header);
        }
        for include in &inputs.include_dirs {
            cmd.arg("-I").arg(include);
        }
        if options.debug {
            cmd.arg("-g");
        }
        cmd.arg(if options.optimize { "-O2" } else { "-O0" });
        if options.emit_llvm {
            cmd.arg("-fsyntax-only");
        } else {
            let object = dir.join(format!("shim-{index}.o"));
            cmd.arg("-c").arg("-o").arg(&object);
            objects.push(object);
        }
        run_tool(cmd.arg(&source), "compile C shim")?;
    }
    Ok((bitcode, objects))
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
