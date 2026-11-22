use std::env;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

fn query(program: &Path, arg: &str) -> Result<String, String> {
    let result = Command::new(program)
        .arg(arg)
        .output()
        .map_err(|err| format!("{} {arg}: {err}", program.display()))?;
    if !result.status.success() {
        return Err(format!(
            "{} {arg}: {}",
            program.display(),
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&result.stdout).trim().to_owned())
}

fn clang_for(config: &Path) -> Result<PathBuf, String> {
    let version = query(config, "--version")?;
    let major = version.split('.').next().unwrap_or(&version);
    let bin = PathBuf::from(query(config, "--bindir")?);
    let versioned = format!("clang-{major}");
    for candidate in [
        bin.join("clang"),
        bin.join(&versioned),
        versioned.into(),
        "clang".into(),
    ] {
        let Ok(output) = query(&candidate, "--version") else {
            continue;
        };
        let mut words = output.split_whitespace();
        if words.find(|&word| word == "version").is_some()
            && words.next().and_then(|v| v.split('.').next()) == Some(major)
        {
            return Ok(candidate);
        }
    }
    Err(format!(
        "native runtime bitcode requires Clang {major} for LLVM {version} selected by {}",
        config.display()
    ))
}

// Generate the embedded SDK from the same module directory as the source distribution.
fn bundle_std() -> std::io::Result<()> {
    use std::fmt::Write;
    println!("cargo:rerun-if-changed=std");
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("std");
    let mut modules = std::fs::read_dir(&root)?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<Result<Vec<_>, _>>()?;
    modules.sort();
    let mut table = String::from("match name {\n");
    for module in modules {
        if module.extension() == Some(OsStr::new("lang")) {
            writeln!(
                table,
                "{:?} => Some(include_str!({:?})),",
                module.file_name().unwrap(),
                module
            )
            .unwrap();
        }
    }
    table.push_str("_ => None,\n}\n");
    std::fs::write(
        Path::new(&env::var_os("OUT_DIR").unwrap()).join("std_sources.rs"),
        table,
    )
}

fn main() -> Result<(), String> {
    println!("cargo:rerun-if-changed=build.rs");
    bundle_std().map_err(|e| format!("cannot bundle standard library: {e}"))?;
    if env::var_os("CARGO_FEATURE_NATIVE").is_none() {
        return Ok(());
    }
    let target = env::var("TARGET").map_err(|e| e.to_string())?;
    if !matches!(
        target.as_str(),
        "aarch64-apple-darwin" | "x86_64-apple-darwin"
    ) {
        return Err(format!(
            "native compilation requires macOS arm64 or x86-64, got {target}. Use --no-default-features for the interpreter."
        ));
    }
    let config = env::var_os("DEP_LLVM_23_CONFIG_PATH")
        .ok_or("llvm-sys did not supply its llvm-config path")?;
    let clang = clang_for(Path::new(&config))?;
    println!(
        "cargo:rustc-env=SOME_LANG_BITCODE_CLANG={}",
        clang.display()
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let bin = PathBuf::from(query(Path::new(&config), "--bindir")?);
    println!(
        "cargo:rustc-env=SOME_LANG_LLC={}",
        bin.join("llc").display()
    );
    for var in ["PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET"] {
        println!("cargo:rerun-if-env-changed={var}");
    }
    for (arch, triple) in [
        ("arm64", "aarch64-apple-darwin"),
        ("x86_64", "x86_64-apple-darwin"),
    ] {
        compile_runtime(
            &clang,
            triple,
            &format!("stack_darwin_{arch}.S"),
            &out.join(triple),
        )?;
    }
    Ok(())
}

fn compile_runtime(clang: &Path, target: &str, entry: &str, out: &Path) -> Result<(), String> {
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    for file in [
        "stack_runtime.h",
        "scheduler.h",
        "some_event.h",
        "io_darwin.h",
        "io_darwin.c",
        "io.c",
        "stacklet.c",
        "scheduler.c",
        entry,
    ] {
        let path = Path::new("src/native").join(file);
        println!("cargo:rerun-if-changed={}", path.display());
        if file.ends_with(".h") {
            continue;
        }
        let object = if file == entry {
            out.join("stack_entry.o")
        } else {
            out.join(file).with_extension("o")
        };
        let status = Command::new(clang)
            .arg("-target")
            .arg(target)
            .args(["-pthread", "-fPIC", "-O2", "-c"])
            .arg(&path)
            .arg("-o")
            .arg(object)
            .status()
            .map_err(|e| e.to_string())?;
        if !status.success() {
            return Err(format!("cannot compile {} for {target}", path.display()));
        }
    }
    for file in [
        "rt.h",
        "calls.h",
        "rt.c",
        "calls.c",
        "numeric.c",
        "io_wait.c",
    ] {
        let path = Path::new("src/native").join(file);
        println!("cargo:rerun-if-changed={}", path.display());
        if path.extension() == Some(OsStr::new("c")) {
            let result = Command::new(clang)
                .args(["-target"])
                .arg(target)
                .args([
                    "-std=c11",
                    "-pthread",
                    "-fPIC",
                    "-O1",
                    "-Xclang",
                    "-disable-llvm-passes",
                    "-emit-llvm",
                    "-c",
                ])
                .arg(&path)
                .arg("-o")
                .arg(out.join(file).with_extension("bc"))
                .status()
                .map_err(|err| format!("{}: {err}", clang.display()))?;
            if !result.success() {
                return Err(format!(
                    "{} could not compile {} for {target}",
                    clang.display(),
                    path.display()
                ));
            }
        }
    }
    Ok(())
}
