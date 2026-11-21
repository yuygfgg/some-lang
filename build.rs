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

fn main() -> Result<(), String> {
    println!("cargo:rerun-if-changed=build.rs");
    if env::var_os("CARGO_FEATURE_NATIVE").is_none() {
        return Ok(());
    }
    let config = env::var_os("DEP_LLVM_23_CONFIG_PATH")
        .ok_or("llvm-sys did not supply its llvm-config path")?;
    let clang = clang_for(Path::new(&config))?;
    println!(
        "cargo:rustc-env=SOME_LANG_BITCODE_CLANG={}",
        clang.display()
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let target = env::var_os("TARGET").unwrap();
    println!(
        "cargo:rustc-env=SOME_LANG_HOST_TARGET={}",
        target.to_string_lossy()
    );
    for var in ["PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET"] {
        println!("cargo:rerun-if-env-changed={var}");
    }
    for file in ["rt.h", "calls.h", "rt.c", "calls.c", "numeric.c", "io.c"] {
        let path = Path::new("src/native").join(file);
        println!("cargo:rerun-if-changed={}", path.display());
        if path.extension() == Some(OsStr::new("c")) {
            let result = Command::new(&clang)
                .args(["-target"])
                .arg(&target)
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
                    "{} could not compile {}",
                    clang.display(),
                    path.display()
                ));
            }
        }
    }
    Ok(())
}
