#![allow(dead_code)]

use some_lang::driver::CheckedProgram;
use some_lang::native::{build, BuildOptions};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

/// Check the observable language result against the same oracle on every enabled backend.
pub fn expect(program: &CheckedProgram, profiles: &[bool], status: i32, stdout: &[u8]) {
    expect_with_inputs(program, &Default::default(), profiles, status, stdout);
}

pub fn expect_with_inputs(
    program: &CheckedProgram,
    inputs: &some_lang::native::LinkInputs,
    profiles: &[bool],
    status: i32,
    stdout: &[u8],
) {
    expect_with_limits(
        program,
        inputs,
        Default::default(),
        profiles,
        status,
        stdout,
    );
}

/// Bound interpreter work in tests that guard against runaway iteration.
pub fn expect_with_limits(
    program: &CheckedProgram,
    inputs: &some_lang::native::LinkInputs,
    limits: some_lang::runtime::ExecutionLimits,
    profiles: &[bool],
    status: i32,
    stdout: &[u8],
) {
    use some_lang::driver::{execute_checked_with_inputs, EXIT_SOURCE_ABORT, EXIT_SUCCESS};
    use some_lang::runtime::ExecutionOutcome;
    let outcome = execute_checked_with_inputs(program, limits, inputs);
    let (code, bytes) = match outcome {
        ExecutionOutcome::Returned { output, .. } => (EXIT_SUCCESS, output),
        ExecutionOutcome::Aborted { output, .. } => (EXIT_SOURCE_ABORT, output),
        other => panic!("unexpected interpreter outcome: {other:?}"),
    };
    assert_eq!((code, bytes.as_slice()), (status, stdout), "interpreter");
    if cfg!(feature = "native") {
        let directory = tempfile::tempdir().unwrap();
        let binary = directory.path().join("program");
        for &optimize in profiles {
            some_lang::native::build_with_inputs(
                program,
                &binary,
                BuildOptions {
                    optimize,
                    ..Default::default()
                },
                inputs,
            )
            .unwrap();
            let result = run_binary(&binary).unwrap();
            assert_eq!(
                (result.status.code(), result.stdout.as_slice()),
                (Some(status), stdout),
                "native optimize={optimize}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    Interpreter,
    Native,
}

/// Exercise a real CLI process so the fixture can provide its own file descriptors and environment.
pub fn for_each_command(source: &str, profiles: &[bool], mut test: impl FnMut(Backend, Command)) {
    let directory = tempfile::tempdir().unwrap();
    let entry = directory.path().join("main.lang");
    std::fs::write(&entry, source).unwrap();
    let cli = env!("CARGO_BIN_EXE_some-lang");
    let mut interpreted = Command::new(cli);
    interpreted.arg("run").arg(&entry);
    test(Backend::Interpreter, interpreted);
    if cfg!(feature = "native") {
        let binary = directory.path().join("program");
        for &optimize in profiles {
            let result = run_command(
                Command::new(cli)
                    .arg("build")
                    .arg(&entry)
                    .arg(if optimize { "-O2" } else { "-O0" })
                    .arg("-o")
                    .arg(&binary),
            )
            .unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            test(Backend::Native, Command::new(&binary));
        }
    }
}

pub fn run(program: &CheckedProgram, optimize: bool) -> Result<Output, String> {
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
    run_command_with_cli_timeout(command, Duration::from_secs(120))
}

/// Allow an expensive fixture to set its compiler budget. Keep the time
/// limit for the compiled program independent of compilation time.
pub fn run_command_with_cli_timeout(
    command: &mut Command,
    cli_timeout: Duration,
) -> Result<Output, String> {
    let stdout = tempfile::tempfile().map_err(|error| error.to_string())?;
    let stderr = tempfile::tempfile().map_err(|error| error.to_string())?;
    let child = command
        .stdin(Stdio::null())
        .stdout(stdout.try_clone().map_err(|error| error.to_string())?)
        .stderr(stderr.try_clone().map_err(|error| error.to_string())?)
        .spawn()
        .map_err(|error| error.to_string())?;
    // CLI commands also compile and analyze the fixture before executing it.
    let timeout = if command.get_program() == std::ffi::OsStr::new(env!("CARGO_BIN_EXE_some-lang"))
    {
        cli_timeout
    } else {
        Duration::from_secs(20)
    };
    let status =
        finish_with_timeout(child, timeout).map_err(|error| format!("{command:?}: {error}"))?;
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

pub fn finish(child: std::process::Child) -> Result<std::process::ExitStatus, String> {
    finish_with_timeout(child, Duration::from_secs(20))
}

fn finish_with_timeout(
    mut child: std::process::Child,
    timeout: Duration,
) -> Result<std::process::ExitStatus, String> {
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().map_err(|error| error.to_string())? {
            return Ok(status);
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "exceeded the {}-second execution limit",
                timeout.as_secs()
            ));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}
