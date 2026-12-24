//! A per-execution C process owns foreign pointers, threads and live C frames.
//! Terminating an execution can abandon a blocked shim or an active callback
//! without unwinding through C or leaving it running against a new machine.
mod adapter;
mod build;
mod process;
use crate::{
    driver::CheckedProgram,
    ids::{ActivationId, BodyId},
    native::LinkInputs,
};
pub(crate) use build::Binding;
use process::{CommandPipe, Process};
use std::{
    cell::OnceCell,
    collections::BTreeMap,
    fs::File,
    io::{self, BufReader, BufWriter, Read, Seek, Write},
    os::{fd::AsRawFd, unix::process::CommandExt},
    process::Command,
    sync::{mpsc, Arc},
    time::Instant,
};

pub(crate) enum Reply {
    Parked(ActivationId),
    Returned {
        call: ActivationId,
        result: Vec<u8>,
        writes: Vec<(usize, Vec<u8>)>,
    },
    Callback {
        call: ActivationId,
        parameter: usize,
        arguments: Vec<Vec<u8>>,
    },
}

fn word(input: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes)?;
    Ok(u64::from_ne_bytes(bytes))
}
fn read_bytes(input: &mut impl Read) -> io::Result<Vec<u8>> {
    let size = word(input)?;
    let mut bytes = Vec::new();
    input.take(size).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != size {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(bytes)
}

fn read_reply(input: &mut impl Read) -> io::Result<Reply> {
    let kind = word(input)?;
    let call = ActivationId::from_u64(word(input)?);
    match kind {
        4 => Ok(Reply::Parked(call)),
        1 => {
            let result = read_bytes(input)?;
            let mut writes = Vec::new();
            for _ in 0..word(input)? {
                let index = word(input)? as usize;
                writes.push((index, read_bytes(input)?));
            }
            Ok(Reply::Returned {
                call,
                result,
                writes,
            })
        }
        2 => {
            let parameter = word(input)? as usize;
            let mut arguments = Vec::new();
            for _ in 0..word(input)? {
                arguments.push(read_bytes(input)?);
            }
            Ok(Reply::Callback {
                call,
                parameter,
                arguments,
            })
        }
        _ => Err(io::Error::other("invalid reply from interpreter C host")),
    }
}

pub(crate) struct Host {
    pub bindings: BTreeMap<BodyId, Binding>,
    pub workers: usize,
    pub task_calls: crate::driver::TaskCalls,
    child: Option<Process>,
    commands: BufWriter<CommandPipe>,
    replies: mpsc::Receiver<io::Result<Reply>>,
    stdout: Option<File>,
    _build: Arc<tempfile::TempDir>,
}

/// One editor check owns one temporary build tree. Only build products
/// survive an invocation. Each interpreter starts a fresh host process.
#[derive(Default)]
pub(crate) struct Build {
    root: OnceCell<Result<Arc<tempfile::TempDir>, String>>,
}

/// An editor can omit the C process or detach it from protocol input.
#[derive(Clone, Copy)]
pub(crate) enum Access<'a> {
    Disabled,
    Detached(&'a Build),
    Inherit(&'a [std::ffi::OsString]),
}

impl Host {
    pub fn open_until(
        checked: &CheckedProgram,
        inputs: &LinkInputs,
        capture_output: bool,
        deadline: Option<Instant>,
        access: Access<'_>,
    ) -> Result<Option<Self>, String> {
        // Without a host, the interpreter stops only if it reaches a foreign
        // call. Do not compile C adapters or start package builds in this mode.
        if matches!(access, Access::Disabled) {
            return Ok(None);
        }
        let bindings = build::bindings(checked)?;
        if bindings.is_empty() {
            return Ok(None);
        }
        let workers = std::env::var("SOME_WORKERS")
            .map_or(Some(2), |v| v.parse().ok())
            .filter(|v| (1..=256).contains(v))
            .ok_or("SOME_WORKERS is outside the range 1..256")?;
        let create = || tempfile::tempdir().map(Arc::new).map_err(|e| e.to_string());
        let dir = match access {
            Access::Detached(build) => build.root.get_or_init(create).clone()?,
            _ => create()?,
        };
        let exe = build::compile(checked, inputs, &bindings, dir.path(), deadline)?;
        let spawn = || -> io::Result<Self> {
            let (input, commands) = io::pipe()?;
            let commands = BufWriter::new(CommandPipe::new(commands, deadline)?);
            let (replies, output) = io::pipe()?;
            let stdout = (capture_output && deadline.is_none())
                .then(tempfile::tempfile)
                .transpose()?;
            let mut cmd = Command::new(exe);
            if matches!(access, Access::Detached(_)) {
                cmd.stdin(std::process::Stdio::null());
            }
            let fds = [input.as_raw_fd(), output.as_raw_fd()];
            cmd.args(fds.map(|n| n.to_string()))
                .arg(workers.to_string());
            if let Access::Inherit(args) = access {
                cmd.args(args);
            }
            if let Some(stdout) = &stdout {
                cmd.stdout(stdout.try_clone()?);
            } else if capture_output {
                // Expansion results travel over the service channel. Never
                // buffer arbitrary build-time output into the compiler.
                cmd.stdout(std::process::Stdio::null());
            }
            // Pass just the two protocol pipes across exec. Standard input,
            // output and error are independently available to the shim.
            unsafe {
                cmd.pre_exec(move || {
                    for fd in fds {
                        if libc::fcntl(fd, libc::F_SETFD, 0) < 0 {
                            return Err(io::Error::last_os_error());
                        }
                    }
                    Ok(())
                });
            }
            let child = Process::spawn(&mut cmd, deadline)?;
            let (send, receiver) = mpsc::channel();
            std::thread::spawn(move || {
                let mut reader = BufReader::new(replies);
                loop {
                    let reply = read_reply(&mut reader);
                    let failed = reply.is_err();
                    if send.send(reply).is_err() || failed {
                        break;
                    }
                }
            });
            Ok(Self {
                bindings,
                workers,
                task_calls: checked.task_calls(),
                child: Some(child),
                commands,
                replies: receiver,
                stdout,
                _build: dir,
            })
        };
        spawn().map(Some).map_err(|e| e.to_string())
    }
    fn words(&mut self, words: &[u64]) -> io::Result<()> {
        for n in words {
            self.commands.write_all(&n.to_ne_bytes())?;
        }
        Ok(())
    }
    pub fn call(
        &mut self,
        lane: u64,
        call: ActivationId,
        body: BodyId,
        args: &[Vec<u8>],
    ) -> io::Result<()> {
        self.words(&[
            1,
            lane,
            call.raw_u64(),
            body.index() as u64,
            args.len() as u64,
        ])?;
        for arg in args {
            self.words(&[arg.len() as u64])?;
            self.commands.write_all(arg)?;
        }
        self.commands.flush()
    }
    pub fn resume(&mut self, lane: usize, result: &[u8]) -> io::Result<()> {
        self.words(&[2, lane as u64, result.len() as u64])?;
        self.commands.write_all(result)?;
        self.commands.flush()
    }
    pub fn poll(&self, block: bool) -> io::Result<Option<Reply>> {
        if block {
            if let Some(end) = self.commands.get_ref().deadline {
                return self
                    .replies
                    .recv_timeout(end.saturating_duration_since(Instant::now()))
                    .map_err(|e| match e {
                        mpsc::RecvTimeoutError::Timeout => process::expired(),
                        mpsc::RecvTimeoutError::Disconnected => io::ErrorKind::UnexpectedEof.into(),
                    })?
                    .map(Some);
            }
            self.replies
                .recv()
                .map_err(|_| io::ErrorKind::UnexpectedEof)?
                .map(Some)
        } else {
            match self.replies.try_recv() {
                Ok(reply) => reply.map(Some),
                Err(mpsc::TryRecvError::Empty) => Ok(None),
                Err(mpsc::TryRecvError::Disconnected) => Err(io::ErrorKind::UnexpectedEof.into()),
            }
        }
    }
    /// The host owns the only write end of the reply pipe. At EOF its
    /// exit status distinguishes an abort from an adapter/protocol failure.
    pub fn wait_for_exit(&mut self) -> io::Result<std::process::ExitStatus> {
        self.child
            .take()
            .ok_or(io::ErrorKind::BrokenPipe)?
            .wait(false)
    }
    pub fn finish(&mut self, normal: bool) -> io::Result<Vec<u8>> {
        if normal {
            self.words(&[3])?;
            self.commands.flush()?;
            let status = self.wait_for_exit()?;
            if !status.success() {
                return Err(io::Error::other(format!("C host exited with {status}")));
            }
        } else if let Some(child) = self.child.take() {
            let _ = child.wait(true);
        }
        let mut bytes = Vec::new();
        if let Some(stdout) = &mut self.stdout {
            stdout.rewind()?;
            stdout.read_to_end(&mut bytes)?;
        }
        Ok(bytes)
    }
}
impl Drop for Host {
    fn drop(&mut self) {
        if let Some(child) = self.child.take() {
            let _ = child.wait(true);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        analysis::limits::AnalysisLimits,
        driver::{build_runtime_program, check_main, compile_source},
        runtime::{ExecutionLimit, ExecutionLimits, ExecutionOutcome, Machine},
    };
    use std::time::Duration;

    #[test]
    fn command_write_times_out_even_if_an_inherited_reader_stays_open() {
        // Simulate a descendant retaining the read end after the host exits.
        // Release it on test failure so a blocking write cannot hang the suite.
        let (reader, writer) = io::pipe().unwrap();
        let (release, hold) = mpsc::channel::<()>();
        let holder = std::thread::spawn(move || {
            let _ = hold.recv_timeout(Duration::from_secs(5));
            drop(reader);
        });
        let end = Instant::now() + Duration::from_millis(100);
        let mut commands = BufWriter::new(CommandPipe::new(writer, Some(end)).unwrap());
        let result = commands.write_all(&vec![0; 2 << 20]);
        drop(release);
        holder.join().unwrap();
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::TimedOut);
        assert!(Instant::now() >= end);
    }

    #[test]
    fn blocked_foreign_call_respects_the_expansion_deadline() {
        let program = compile_source(
            "timeout.lang",
            r#"
            extern "C" fn block_forever() -> void model {}
            fn main() -> void { unsafe { block_forever(); } }
        "#,
        )
        .unwrap();
        let root = program.body_of[&program.entry_main().unwrap().def_id];
        let checked = check_main(program, &AnalysisLimits::default()).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let shim = dir.path().join("block.c");
        std::fs::write(
            &shim,
            "#include <unistd.h>\nvoid block_forever(void) { sleep(15); }\n",
        )
        .unwrap();
        let inputs = LinkInputs {
            c_shims: vec![shim],
            ..Default::default()
        };
        let runtime = build_runtime_program(&checked.program);
        let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
        // Allow time to compile the C shim. Once open, enforce the shorter
        // deadline while waiting for its reply, independently of MIR steps.
        let mut host = Host::open_until(
            &checked,
            &inputs,
            true,
            Some(Instant::now() + Duration::from_secs(10)),
            Access::Inherit(&[]),
        )
        .unwrap()
        .unwrap();
        let start = Instant::now();
        let end = start + Duration::from_millis(100);
        host.commands.get_mut().deadline = Some(end);
        machine.attach_host(host);
        machine.set_deadline(end);
        let outcome = machine.execute(root);
        machine.finish_host(false).unwrap();
        assert!(
            matches!(
                outcome,
                ExecutionOutcome::Incomplete {
                    limit: ExecutionLimit::Deadline,
                    ..
                }
            ),
            "{outcome:?}"
        );
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn build_tool_deadline_terminates_the_process_group() {
        let start = Instant::now();
        let result = process::run_tool(
            Command::new("sh").args(["-c", "sleep 15 & wait"]),
            "test tool",
            Some(start + Duration::from_millis(100)),
        );
        assert!(result.unwrap_err().contains("deadline"));
        assert!(start.elapsed() < Duration::from_secs(5));
    }
}
