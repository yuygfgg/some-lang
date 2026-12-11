//! Expansion deadlines cover tool invocations, protocol I/O and C cleanup.
//! A separate waiter owns the child until it is reaped. Protocol I/O has
//! its own timeout because descendants can keep the pipes open after exit.

use std::{
    io::{self, Read, Seek, Write},
    os::{fd::AsRawFd, unix::process::CommandExt},
    process::{Child, Command, ExitStatus, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

pub(super) enum Process {
    Ordinary(Child),
    Bounded(mpsc::Sender<()>, thread::JoinHandle<io::Result<ExitStatus>>),
}

pub(super) fn expired() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "expansion deadline reached")
}

pub(super) struct CommandPipe {
    pipe: io::PipeWriter,
    pub deadline: Option<Instant>,
}

impl CommandPipe {
    pub(super) fn new(pipe: io::PipeWriter, deadline: Option<Instant>) -> io::Result<Self> {
        if deadline.is_some() {
            // Even after POLLOUT, a blocking write larger than the available
            // space could wait indefinitely for the reader to drain the pipe.
            let fd = pipe.as_raw_fd();
            unsafe {
                let flags = libc::fcntl(fd, libc::F_GETFL);
                if flags < 0 || libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) < 0 {
                    return Err(io::Error::last_os_error());
                }
            }
        }
        Ok(Self { pipe, deadline })
    }
}

impl Write for CommandPipe {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let Some(end) = self.deadline else {
            return self.pipe.write(bytes);
        };
        let mut poll = libc::pollfd {
            fd: self.pipe.as_raw_fd(),
            events: libc::POLLOUT,
            revents: 0,
        };
        loop {
            if Instant::now() >= end {
                return Err(expired());
            }
            match self.pipe.write(bytes) {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                result => return result,
            }
            let remaining = end.saturating_duration_since(Instant::now());
            let millis = remaining.as_millis().clamp(1, i32::MAX as u128) as i32;
            if unsafe { libc::poll(&mut poll, 1, millis) } < 0 {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        self.pipe.flush()
    }
}

impl Process {
    pub(super) fn spawn(cmd: &mut Command, deadline: Option<Instant>) -> io::Result<Self> {
        let Some(end) = deadline else {
            return cmd.spawn().map(Self::Ordinary);
        };
        if Instant::now() >= end {
            return Err(expired());
        }
        let mut child = cmd.process_group(0).spawn()?;
        let (stop, cancel) = mpsc::channel();
        let monitor = thread::spawn(move || loop {
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
            let remaining = end.saturating_duration_since(Instant::now());
            if !remaining.is_zero()
                && matches!(
                    cancel.recv_timeout(remaining.min(Duration::from_millis(5))),
                    Err(mpsc::RecvTimeoutError::Timeout)
                )
            {
                continue;
            }
            // This child leads its own process group and has not been reaped,
            // so its id cannot be reused while sending the group signal.
            unsafe {
                libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
            }
            let _ = child.kill();
            let status = child.wait()?;
            return if remaining.is_zero() {
                Err(expired())
            } else {
                Ok(status)
            };
        });
        Ok(Self::Bounded(stop, monitor))
    }

    pub(super) fn wait(self, cancel: bool) -> io::Result<ExitStatus> {
        match self {
            Self::Ordinary(mut child) => {
                if cancel {
                    let _ = child.kill();
                }
                child.wait()
            }
            Self::Bounded(stop, waiter) => {
                if cancel {
                    let _ = stop.send(());
                }
                waiter
                    .join()
                    .map_err(|_| io::Error::other("C host monitor failed"))?
            }
        }
    }
}

pub(super) fn run_tool(
    command: &mut Command,
    step: &str,
    deadline: Option<Instant>,
) -> Result<(), String> {
    if deadline.is_none() {
        return crate::native::run_tool(command, step);
    }
    // Avoid waiting for inherited pipe handles from subprocesses.
    let mut run = || -> io::Result<_> {
        let mut log = tempfile::tempfile()?;
        command
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log.try_clone()?);
        let status = Process::spawn(command, deadline)?.wait(false)?;
        let mut bytes = Vec::new();
        if !status.success() {
            log.rewind()?;
            log.take(1 << 20).read_to_end(&mut bytes)?;
        }
        Ok((status, bytes))
    };
    let (status, output) = run().map_err(|e| format!("{step}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!(
            "{step} failed ({status}):\n{}",
            String::from_utf8_lossy(&output)
        ))
    }
}
