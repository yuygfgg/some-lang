use some_lang::driver::CheckedProgram;
use some_lang::native::{build, BuildOptions};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

pub fn run(program: &CheckedProgram, optimize: bool) -> Result<Output, String> {
    // Compile the same fixture against the production library for the native run.
    let production;
    let program = if program
        .program
        .definitions
        .intrinsics()
        .iter()
        .any(|i| i.name == "test_emit")
    {
        let entry = program.program.sources.file(program.program.file).unwrap();
        let compiled = some_lang::driver::compile_source(entry.name(), entry.text())
            .map_err(|errors| format!("native fixture compilation: {errors:?}"))?;
        production = some_lang::driver::check_main(compiled, &Default::default())
            .map_err(|errors| format!("native fixture analysis: {errors:?}"))?;
        &production
    } else {
        program
    };
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let binary = directory.path().join("program");
    build(
        program,
        &binary,
        BuildOptions {
            optimize,
            ..BuildOptions::default()
        },
    )?;
    run_binary(&binary)
}

pub fn run_binary(binary: &std::path::Path) -> Result<Output, String> {
    run_command(&mut Command::new(binary))
}

pub fn run_command(command: &mut Command) -> Result<Output, String> {
    let stdout = tempfile::tempfile().map_err(|error| error.to_string())?;
    let stderr = tempfile::tempfile().map_err(|error| error.to_string())?;
    let child = command
        .stdin(Stdio::null())
        .stdout(stdout.try_clone().map_err(|error| error.to_string())?)
        .stderr(stderr.try_clone().map_err(|error| error.to_string())?)
        .spawn()
        .map_err(|error| error.to_string())?;
    let status = finish(child).map_err(|error| format!("{command:?}: {error}"))?;
    fn read_output(mut file: std::fs::File) -> Result<Vec<u8>, String> {
        use std::io::{Read, Seek};
        file.rewind().map_err(|error| error.to_string())?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)
            .map_err(|error| error.to_string())?;
        Ok(bytes)
    }
    Ok(Output {
        status,
        stdout: read_output(stdout)?,
        stderr: read_output(stderr)?,
    })
}

pub fn finish(mut child: std::process::Child) -> Result<std::process::ExitStatus, String> {
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        if let Some(status) = child.try_wait().map_err(|error| error.to_string())? {
            return Ok(status);
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return Err("exceeded the 20-second execution limit".into());
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}
