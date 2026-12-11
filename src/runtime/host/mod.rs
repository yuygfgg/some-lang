//! A per-execution C process owns foreign pointers, threads and live C frames.
//! Terminating an execution can abandon a blocked shim or an active callback
//! without unwinding through C or leaving it running against a new machine.
mod build;
use crate::{
    driver::CheckedProgram,
    ids::{ActivationId, BodyId},
    native::LinkInputs,
};
pub(crate) use build::Binding;
use std::{
    collections::BTreeMap,
    fs::File,
    io::{self, BufReader, BufWriter, Read, Seek, Write},
    os::{fd::AsRawFd, unix::process::CommandExt},
    process::{Child, Command},
    sync::mpsc,
};

pub(crate) struct Argument {
    pub bits: u64,
    pub bytes: Vec<u8>,
}
pub(crate) enum Reply {
    Parked(ActivationId),
    Returned {
        call: ActivationId,
        bits: u64,
        writes: Vec<(usize, Vec<u8>)>,
    },
    Callback {
        call: ActivationId,
        parameter: usize,
        arguments: Vec<u64>,
    },
}

fn word(input: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes)?;
    Ok(u64::from_ne_bytes(bytes))
}
fn read_reply(input: &mut impl Read) -> io::Result<Reply> {
    let kind = word(input)?;
    let call = ActivationId::from_u64(word(input)?);
    match kind {
        4 => Ok(Reply::Parked(call)),
        1 => {
            let bits = word(input)?;
            let mut writes = Vec::new();
            for _ in 0..word(input)? {
                let index = word(input)? as usize;
                let size = word(input)?;
                let mut bytes = Vec::new();
                input.take(size).read_to_end(&mut bytes)?;
                if bytes.len() as u64 != size {
                    return Err(io::ErrorKind::UnexpectedEof.into());
                }
                writes.push((index, bytes));
            }
            Ok(Reply::Returned { call, bits, writes })
        }
        2 => {
            let parameter = word(input)? as usize;
            let mut arguments = Vec::new();
            for _ in 0..word(input)? {
                arguments.push(word(input)?);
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
    child: Child,
    commands: BufWriter<io::PipeWriter>,
    replies: mpsc::Receiver<io::Result<Reply>>,
    stdout: Option<File>,
    _build: tempfile::TempDir,
}
impl Host {
    pub fn open(
        checked: &CheckedProgram,
        inputs: &LinkInputs,
        capture_output: bool,
    ) -> Result<Option<Self>, String> {
        let bindings = build::bindings(checked)?;
        if bindings.is_empty() {
            return Ok(None);
        }
        let workers = std::env::var("SOME_WORKERS")
            .map_or(Some(2), |v| v.parse().ok())
            .filter(|v| (1..=256).contains(v))
            .ok_or("SOME_WORKERS is outside the range 1..256")?;
        let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
        let exe = build::compile(checked, inputs, &bindings, dir.path())?;
        let spawn = || -> io::Result<Self> {
            let (input, commands) = io::pipe()?;
            let (replies, output) = io::pipe()?;
            let stdout = capture_output.then(tempfile::tempfile).transpose()?;
            let mut cmd = Command::new(exe);
            let fds = [input.as_raw_fd(), output.as_raw_fd()];
            cmd.args(fds.map(|n| n.to_string()))
                .arg(workers.to_string());
            if let Some(stdout) = &stdout {
                cmd.stdout(stdout.try_clone()?);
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
            let child = cmd.spawn()?;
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
                child,
                commands: BufWriter::new(commands),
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
        args: &[Argument],
    ) -> io::Result<()> {
        self.words(&[
            1,
            lane,
            call.raw_u64(),
            body.index() as u64,
            args.len() as u64,
        ])?;
        for arg in args {
            self.words(&[arg.bits, arg.bytes.len() as u64])?;
            self.commands.write_all(&arg.bytes)?;
        }
        self.commands.flush()
    }
    pub fn resume(&mut self, lane: usize, bits: u64) -> io::Result<()> {
        self.words(&[2, lane as u64, bits])?;
        self.commands.flush()
    }
    pub fn poll(&self, block: bool) -> io::Result<Option<Reply>> {
        if block {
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
    pub fn emit(&mut self, bytes: &[u8]) -> io::Result<()> {
        match &mut self.stdout {
            Some(file) => file.write_all(bytes),
            None => std::io::stdout().lock().write_all(bytes),
        }
    }
    /// The host owns the only write end of the reply pipe. At EOF its
    /// exit status distinguishes an abort from an adapter/protocol failure.
    pub fn wait_for_exit(&mut self) -> io::Result<std::process::ExitStatus> {
        self.child.wait()
    }
    pub fn finish(&mut self, normal: bool) -> io::Result<Vec<u8>> {
        if normal {
            self.words(&[3])?;
            self.commands.flush()?;
        } else {
            let _ = self.child.kill();
        }
        let status = self.child.wait()?;
        if normal && !status.success() {
            return Err(io::Error::other(format!("C host exited with {status}")));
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
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
