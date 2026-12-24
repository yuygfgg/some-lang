//! Ahead-of-time compilation of capability-checked programs to host executables.

#[cfg(feature = "native")]
mod artifact;
#[cfg(feature = "native")]
mod cmake;
#[cfg(feature = "native")]
mod debug;
#[cfg(feature = "native")]
mod emit;
pub(crate) mod ffi;
pub(crate) mod package_link;
#[cfg(feature = "native")]
mod stack_abi;
#[cfg(feature = "native")]
mod stack_codegen;
mod target;
#[cfg(feature = "native")]
mod trace;
pub use target::NativeTarget;
pub type DarwinTarget = NativeTarget;

#[cfg(feature = "native")]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::driver::CheckedProgram;

#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions {
    pub target: Option<NativeTarget>,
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

pub fn build(checked: &CheckedProgram, output: &Path, options: BuildOptions) -> Result<(), String> {
    build_with_inputs(checked, output, options, &LinkInputs::default())
}

pub fn build_with_inputs(
    checked: &CheckedProgram,
    output: &Path,
    options: BuildOptions,
    inputs: &LinkInputs,
) -> Result<(), String> {
    let target = options
        .target
        .map(Ok)
        .unwrap_or_else(NativeTarget::from_env)?;
    if !target.supported_on_host() {
        return Err(format!(
            "cannot build the {} runtime on this host",
            target.triple()
        ));
    }
    let targets = checked.program.package_inputs.targets(target);
    link_program(checked, output, options, inputs, target, &targets)
}

#[cfg(not(feature = "native"))]
fn link_program(
    _: &CheckedProgram,
    _: &Path,
    _: BuildOptions,
    _: &LinkInputs,
    _: NativeTarget,
    _: &[&crate::package::CmakeTarget],
) -> Result<(), String> {
    Err("native compilation requires the native Cargo feature".into())
}

#[cfg(feature = "native")]
fn link_program(
    checked: &CheckedProgram,
    output: &Path,
    options: BuildOptions,
    inputs: &LinkInputs,
    target: NativeTarget,
    targets: &[&crate::package::CmakeTarget],
) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if output.is_dir() {
        return Err(format!("output '{}' is a directory", output.display()));
    }
    if let Ok(existing) = output.canonicalize() {
        if checked.program.package_inputs.contains(&existing)
            || checked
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
    let dir = temp.path().canonicalize().map_err(|e| e.to_string())?;
    let product = prepare(&dir, checked, target, options, inputs)?;
    let _package_build_lock;
    let artifact = match product {
        Product::Llvm(path) => path,
        Product::Objects(objects) => {
            let bin_dir = dir.join("bin");
            fs::create_dir(&bin_dir).map_err(|e| e.to_string())?;
            let executable = bin_dir.join(output.file_name().ok_or("missing output file name")?);
            if targets.is_empty() {
                objects.link(&executable, inputs)?;
            } else {
                _package_build_lock =
                    cmake::link(&objects, targets, inputs, options, output, &executable)?;
            }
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
        }
    };
    fs::rename(artifact, output).map_err(|e| format!("cannot install '{}': {e}", output.display()))
}

#[cfg(feature = "native")]
enum Product {
    Llvm(PathBuf),
    Objects(NativeObjects),
}

#[cfg(feature = "native")]
struct NativeObjects {
    target: NativeTarget,
    debug: bool,
    files: Vec<PathBuf>,
    include: PathBuf,
    runtime: PathBuf,
}

#[cfg(feature = "native")]
impl NativeObjects {
    fn link_flags(&self) -> impl Iterator<Item = &'static str> {
        // The default executable only needs the trace table. Its temporary
        // DWARF object is gone after the build, so omit the linker debug map.
        ["-pthread", "-lm"]
            .into_iter()
            .chain((self.target == NativeTarget::LinuxX86_64).then_some("-ldl"))
            .chain((!self.debug).then_some("-Wl,-S"))
    }

    fn link(&self, output: &Path, inputs: &LinkInputs) -> Result<(), String> {
        let mut clang =
            Command::new(std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into()));
        clang
            .args(["-target", self.target.triple()])
            .args(&self.files);
        for dir in &inputs.library_dirs {
            clang.arg("-L").arg(dir);
        }
        for lib in &inputs.libraries {
            clang.arg(format!("-l{lib}"));
        }
        run_tool(
            clang
                .arg(&self.runtime)
                .args(self.link_flags())
                .arg("-o")
                .arg(output),
            "native link",
        )
    }
}

#[cfg(feature = "native")]
fn prepare(
    dir: &Path,
    checked: &CheckedProgram,
    target: NativeTarget,
    options: BuildOptions,
    inputs: &LinkInputs,
) -> Result<Product, String> {
    let module = dir.join(if options.emit_llvm {
        "program.ll"
    } else {
        "program.o"
    });
    let adapters = ffi::adapters_for(checked, target)?;
    let (bitcode, shims) = compile_shims(dir, adapters, target, options, inputs)?;
    let gates = artifact::write(checked, target, options, &module, bitcode.as_deref())?;
    if options.emit_llvm {
        return Ok(Product::Llvm(module));
    }
    let table = trace::write(&module)
        .map_err(|e| format!("cannot build the native backtrace table: {e}"))?;
    let mut files = vec![module, table];
    files.extend(shims);
    files.extend(gates);
    let archive = dir.join("libsome_runtime.a");
    fs::write(&archive, target::runtime_file!(target, "libsome_runtime.a"))
        .map_err(|e| format!("cannot stage native runtime: {e}"))?;
    Ok(Product::Objects(NativeObjects {
        target,
        debug: options.debug,
        files,
        include: dir.join("include"),
        runtime: archive,
    }))
}

#[cfg(feature = "native")]
fn compile_shims(
    dir: &Path,
    adapters: Option<ffi::AdapterSource>,
    target: NativeTarget,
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
    fs::create_dir(&include_dir).map_err(|e| e.to_string())?;
    write("include/some_event.h", include_str!("some_event.h"))?;
    write(
        "include/some_lang_ffi.h",
        adapters
            .as_ref()
            .map_or("#pragma once\n", |a| a.header.as_str()),
    )?;
    let bitcode = if let Some(adapters) = adapters {
        write("rt.h", include_str!("rt.h"))?;
        write("foreign.h", include_str!("foreign.h"))?;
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

pub(crate) fn run_tool(command: &mut Command, step: &str) -> Result<(), String> {
    let result = command
        .output()
        .map_err(|error| format!("cannot start {step}: {error}"))?;
    if result.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{step} failed ({}):\n{}{}",
            result.status,
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        ))
    }
}
