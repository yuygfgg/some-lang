//! Compile host-process adapters with the same C prototypes as the native backend.
//! Only C is compiled here. Language functions and callbacks stay in MIR.
use crate::{
    driver::CheckedProgram,
    ids::BodyId,
    native::{
        ffi,
        package_link::{append_packages, path_arg, write_changed},
        LinkInputs, NativeTarget,
    },
    types::ffi::ForeignSignature,
};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    path::Path,
    process::Command,
};

pub(crate) struct Binding {
    pub signature: ForeignSignature,
    pub waiting: bool,
    pub pins_task: bool,
}

pub(crate) fn bindings(checked: &CheckedProgram) -> Result<BTreeMap<BodyId, Binding>, String> {
    let mut result = BTreeMap::new();
    let mut by_body = BTreeMap::<_, Vec<_>>::new();
    for (_, context) in checked.report.analysis.contexts.iter() {
        by_body.entry(context.key().body).or_default().push(context);
    }
    for (id, binding, def) in checked.program.foreign_functions() {
        let Some(contexts) = by_body.get(&id) else {
            continue;
        };
        checked.check_callback(id, &binding.symbol, contexts)?;
        result.insert(
            id,
            Binding {
                signature: ForeignSignature::from_value(
                    &checked.program.types,
                    &checked.program.definitions,
                    def,
                )?,
                // Clock queries use the normal lane. Only a private wait
                // needs a separate host thread to park the logical worker.
                waiting: binding.runtime && !binding.no_park,
                pins_task: binding.pins_task(),
            },
        );
    }
    Ok(result)
}

pub(crate) fn compile(
    checked: &CheckedProgram,
    inputs: &LinkInputs,
    bindings: &BTreeMap<BodyId, Binding>,
    root: &Path,
    deadline: Option<std::time::Instant>,
) -> Result<std::path::PathBuf, String> {
    let run_tool = |cmd: &mut Command, step: &str| super::process::run_tool(cmd, step, deadline);
    let mut adapters = ffi::generate(
        checked,
        |id| bindings.contains_key(&id),
        "host.h",
        |source, adapter, binding, sig| {
            super::adapter::generate(source, adapter, &binding.symbol, sig)
        },
    )?
    .expect("host has foreign bindings");
    adapters
        .source
        .push_str("void sl_host_invoke(uint64_t body, sl_host_arg *args, sl_host_arg *out) { switch(body) {\n");
    for &body in bindings.keys() {
        writeln!(
            adapters.source,
            "case {}: {}(args, out); return;",
            body.index(),
            ffi::adapter_name(body)
        )
        .unwrap();
    }
    adapters.source.push_str("default: abort(); } }\n");
    let target = NativeTarget::host()?;
    let reactor = if target.is_darwin() {
        include_str!("../../native/io_darwin.c")
    } else {
        include_str!("../../native/io_linux.c")
    };
    let write = |name: &str, contents: &str| write_changed(&root.join(name), contents.as_bytes());
    for (name, contents) in [
        ("adapters.c", adapters.source.as_str()),
        ("some_lang_ffi.h", adapters.header.as_str()),
        ("host.h", include_str!("host.h")),
        ("host.c", include_str!("host.c")),
        ("process.h", include_str!("../../native/process.h")),
        ("process.c", include_str!("../../native/process.c")),
        ("foreign.h", include_str!("../../native/foreign.h")),
        ("foreign.c", include_str!("../../native/foreign.c")),
        ("some_event.h", include_str!("../../native/some_event.h")),
        ("events.h", include_str!("../../native/events.h")),
        ("events.c", include_str!("../../native/events.c")),
        ("io_wait.c", include_str!("../../native/io_wait.c")),
        ("io.h", include_str!("../../native/io.h")),
        ("io.c", include_str!("../../native/io.c")),
        ("io_async.c", include_str!("../../native/io_async.c")),
        ("reactor.c", reactor),
    ] {
        write(name, contents)?;
    }
    let sources = [
        "adapters.c",
        "host.c",
        "process.c",
        "foreign.c",
        "events.c",
        "io_wait.c",
        "io.c",
        "io_async.c",
        "reactor.c",
    ];
    let compiler = std::env::var_os("SOME_LANG_CLANG").unwrap_or_else(|| "clang".into());
    let targets = checked.program.package_inputs.targets(target);
    let executable = root.join("host");
    let mut objects = Vec::new();
    for (index, file) in inputs.c_shims.iter().enumerate() {
        let object = root.join(format!("shim-{index}.o"));
        let mut cc = Command::new(&compiler);
        cc.args(["-target", target.triple(), "-x", "c", "-std=c11"])
            .arg("-pthread")
            .arg("-I")
            .arg(root)
            .arg("-include")
            .arg(root.join("some_lang_ffi.h"));
        for path in &inputs.include_dirs {
            cc.arg("-I").arg(path);
        }
        run_tool(
            cc.arg("-c")
                .arg(std::path::absolute(file).map_err(|e| e.to_string())?)
                .arg("-o")
                .arg(&object),
            "compile interpreter C shim",
        )?;
        objects.push(object);
    }
    if targets.is_empty() {
        let mut cmd = Command::new(&compiler);
        cmd.current_dir(root)
            .args([
                "-target",
                target.triple(),
                "-std=gnu11",
                "-DSL_INTERPRETER_HOST",
                "-pthread",
                "-I",
                ".",
            ])
            .args(sources)
            .args(&objects);
        for path in &inputs.library_dirs {
            cmd.arg("-L")
                .arg(std::path::absolute(path).map_err(|e| e.to_string())?);
        }
        for lib in &inputs.libraries {
            cmd.arg(format!("-l{lib}"));
        }
        run_tool(
            cmd.arg("-lm").arg("-o").arg(&executable),
            "link interpreter C host",
        )?;
        return Ok(executable);
    }
    write("CMakeLists.txt", include_str!("../../native/link.cmake"))?;
    let mut script = format!(
        "set(SOME_FFI_INCLUDE_DIR {})\ntarget_sources(some_program PRIVATE {})\n",
        path_arg(root)?,
        sources.join(" ")
    );
    script.push_str("target_compile_definitions(some_program PRIVATE SL_INTERPRETER_HOST)\ntarget_link_libraries(some_program PRIVATE -pthread -lm)\n");
    for object in objects {
        writeln!(
            script,
            "target_sources(some_program PRIVATE {})",
            path_arg(&object)?
        )
        .unwrap();
    }
    append_packages(&mut script, root, &targets, inputs)?;
    write("inputs.cmake", &script)?;
    // A check can reach different packages, signatures or dispatch tables.
    // Give each combination its own tree even on a coarse filesystem clock.
    let mut key = DefaultHasher::new();
    script.hash(&mut key);
    adapters.header.hash(&mut key);
    adapters.source.hash(&mut key);
    let build = root.join("build").join(format!("{:016x}", key.finish()));
    let output = build.join("out/Debug/some_program");
    let manifest = build.join("package-inputs");
    let previous = fs::read(&manifest).ok();
    let mut configure = Command::new("cmake");
    configure
        .arg("-S")
        .arg(root)
        .arg("-B")
        .arg(&build)
        .arg(format!("-DSOME_FINAL_OUTPUT={}", output.display()))
        .arg("-DCMAKE_BUILD_TYPE=Debug")
        .env("CC", compiler);
    if target.is_darwin() {
        configure.arg(format!("-DCMAKE_OSX_ARCHITECTURES={}", target.arch()));
    }
    run_tool(&mut configure, "configure interpreter packages")?;
    let mut compile = Command::new("cmake");
    compile.arg("--build").arg(&build);
    // Reconfigure on every call. A package can change its own sources
    // during a transformation, even within the same editor check.
    if let Some(previous) = previous {
        if fs::read(manifest).map_err(|e| e.to_string())? != previous {
            compile.arg("--clean-first");
        }
    }
    run_tool(
        compile.args(["--config", "Debug", "--target", "some_program"]),
        "link interpreter packages",
    )?;
    Ok(output)
}
