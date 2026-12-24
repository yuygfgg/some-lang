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

// Keep SDK paths relative so manifests, module imports and CMake use the same tree.
fn collect_files(dir: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if name.as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let kind = entry.file_type()?;
        if kind.is_dir() && name != OsStr::new("build") {
            collect_files(&entry.path(), files)?;
        } else if kind.is_file() {
            files.push(entry.path());
        }
    }
    Ok(())
}

// Cache by source content. Editing another SDK file must not recompress SQLite.
fn pack_asset(out: &Path, bytes: &[u8]) -> std::io::Result<PathBuf> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut digest = DefaultHasher::new();
    bytes.hash(&mut digest);
    let path = out.join(format!("sdk-{:016x}.deflate", digest.finish()));
    if !path.is_file() {
        let temp = path.with_extension("tmp");
        std::fs::write(&temp, miniz_oxide::deflate::compress_to_vec(bytes, 6))?;
        std::fs::rename(temp, &path)?;
    }
    Ok(path)
}

fn bundle_std() -> std::io::Result<()> {
    use std::fmt::Write;
    use std::hash::{DefaultHasher, Hash, Hasher};
    println!("cargo:rerun-if-changed=std");
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("std");
    let mut files = Vec::new();
    collect_files(&root, &mut files)?;
    files.sort();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut table = format!("{{\nstatic FILES: [(&str, Asset); {}] = [\n", files.len());
    let mut fingerprint = DefaultHasher::new();
    for file in files {
        let relative = file.strip_prefix(&root).unwrap();
        let bytes = std::fs::read(&file)?;
        relative.hash(&mut fingerprint);
        bytes.hash(&mut fingerprint);
        // Keep large sources compact in the CLI and test binaries.
        if bytes.len() >= 64 * 1024 {
            let path = pack_asset(&out, &bytes)?;
            writeln!(
                table,
                "({relative:?}, Asset::packed(include_bytes!({path:?}))),"
            )
            .unwrap();
        } else {
            writeln!(
                table,
                "({relative:?}, Asset::Plain(include_bytes!({file:?}))),"
            )
            .unwrap();
        }
    }
    println!(
        "cargo:rustc-env=SOME_LANG_SDK_ID={:016x}",
        fingerprint.finish()
    );
    table.push_str("];\n&FILES\n}\n");
    std::fs::write(out.join("std_files.rs"), table)
}

// Generated proof modules depend on the compiler that constructs their MIR,
// the Lean semantics, and the toolchain that reads their object files.
fn proof_compiler_id() -> std::io::Result<()> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    for (kind, dir, extra) in [
        (
            "LOGIC",
            "lean/SomeLang",
            &[
                "lean/lean-toolchain",
                "lean/lakefile.lean",
                "lean/crush-4.37.patch",
                "lean/SomeLang.lean",
                "lean/ffi/abi.c",
            ][..],
        ),
        ("COMPILER", "src", &["Cargo.lock", "build.rs"][..]),
    ] {
        let mut files: Vec<_> = extra.iter().map(PathBuf::from).collect();
        println!("cargo:rerun-if-changed={dir}");
        collect_files(Path::new(dir), &mut files)?;
        files.sort();
        let mut digest = DefaultHasher::new();
        for file in files {
            if file.extension() == Some(OsStr::new("md")) {
                continue;
            }
            file.hash(&mut digest);
            std::fs::read(file)?.hash(&mut digest);
        }
        println!(
            "cargo:rustc-env=SOME_PROOF_{kind}_ID={:016x}",
            digest.finish()
        );
    }
    Ok(())
}

fn build_lean() -> Result<(), String> {
    let project = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("lean");
    for file in [
        "lean-toolchain",
        "lakefile.lean",
        "lake-manifest.json",
        "crush-4.37.patch",
        "ffi/abi.c",
        "SomeLang.lean",
        "SomeLang",
    ] {
        println!("cargo:rerun-if-changed=lean/{file}");
    }
    println!("cargo:rerun-if-env-changed=LEAN_NUM_THREADS");
    let lean = Command::new("lean")
        .current_dir(&project)
        .arg("--print-prefix")
        .output()
        .map_err(|e| format!("cannot locate Lean: {e}"))?;
    if !lean.status.success() {
        return Err(String::from_utf8_lossy(&lean.stderr).into_owned());
    }
    let status = Command::new("lake")
        .current_dir(&project)
        .args(["build", "SomeLang:shared"])
        .status()
        .map_err(|e| format!("cannot build the Lean runtime: {e}"))?;
    if !status.success() {
        return Err(format!("building the Lean runtime failed with {status}"));
    }
    let lib = project.join(".lake/build/lib");
    // A separate `lake clean` can invalidate an otherwise fresh Cargo build.
    let runtime = format!(
        "{}someLang_SomeLang{}",
        env::consts::DLL_PREFIX,
        env::consts::DLL_SUFFIX
    );
    for file in [
        runtime.as_str(),
        "lean/SomeLang.olean",
        "lean/SomeLang/Host.olean",
    ] {
        println!("cargo:rerun-if-changed={}", lib.join(file).display());
    }
    println!(
        "cargo:rustc-env=SOME_LEAN_SHARED={}",
        lib.join(runtime).display()
    );
    println!("cargo::metadata=libdir={}", lib.display());
    println!(
        "cargo:rustc-env=SOME_LEAN_MODULES={}",
        lib.join("lean").display()
    );
    println!(
        "cargo:rustc-env=SOME_LEAN_SYSROOT={}",
        String::from_utf8_lossy(&lean.stdout).trim()
    );
    println!("cargo:rustc-link-search=native={}", lib.display());
    println!("cargo:rustc-link-lib=dylib=someLang_SomeLang");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib.display());
    Ok(())
}

fn main() -> Result<(), String> {
    println!("cargo:rerun-if-changed=build.rs");
    build_lean()?;
    proof_compiler_id().map_err(|e| e.to_string())?;
    bundle_std().map_err(|e| format!("cannot bundle standard library: {e}"))?;
    if env::var_os("CARGO_FEATURE_NATIVE").is_none() {
        return Ok(());
    }
    let target = env::var("TARGET").map_err(|e| e.to_string())?;
    if !matches!(
        target.as_str(),
        "aarch64-apple-darwin" | "x86_64-apple-darwin" | "x86_64-unknown-linux-gnu"
    ) {
        return Err(format!(
            "native compilation requires macOS arm64, macOS x86-64, or Linux x86-64, got {target}. Use --no-default-features for the interpreter."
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
    let targets: &[(&str, &str)] = if target == "x86_64-unknown-linux-gnu" {
        &[("x86_64-unknown-linux-gnu", "stack_linux_x86_64.S")]
    } else {
        &[
            ("aarch64-apple-darwin", "stack_darwin_arm64.S"),
            ("x86_64-apple-darwin", "stack_darwin_x86_64.S"),
        ]
    };
    for &(triple, entry) in targets {
        compile_runtime(&clang, triple, entry, &out.join(triple))?;
    }
    Ok(())
}

fn compile_runtime(clang: &Path, target: &str, entry: &str, out: &Path) -> Result<(), String> {
    let darwin = target.ends_with("-darwin");
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let mut objects = Vec::new();
    for file in [
        "stack_runtime.h",
        "scheduler.h",
        "process.h",
        "process.c",
        "foreign.h",
        "foreign.c",
        "events.h",
        "events.c",
        "some_event.h",
        "io.h",
        if darwin { "io_darwin.c" } else { "io_linux.c" },
        "io.c",
        "io_async.c",
        "abort.c",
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
            .arg(&object)
            .status()
            .map_err(|e| e.to_string())?;
        if !status.success() {
            return Err(format!("cannot compile {} for {target}", path.display()));
        }
        objects.push(object);
    }
    let archive = out.join("libsome_runtime.a");
    let mut ar = if darwin {
        let mut command = Command::new("xcrun");
        command.args(["libtool", "-static", "-o"]);
        command
    } else {
        let mut command = Command::new("ar");
        command.arg("crs");
        command
    };
    let status = ar
        .arg(&archive)
        .args(&objects)
        .status()
        .map_err(|e| format!("cannot archive runtime objects: {e}"))?;
    if !status.success() {
        return Err(format!("cannot create {} for {target}", archive.display()));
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
