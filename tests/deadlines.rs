#[path = "support/native.rs"]
mod native;

#[test]
fn tcp_deadlines_cancel_only_the_pending_operation() {
    native::for_each_command(
        include_str!("fixtures/deadlines.lang"),
        &[true],
        |_, mut command| {
            for workers in ["1", "4"] {
                let output = native::run_command(command.env("SOME_WORKERS", workers)).unwrap();
                assert!(output.status.success(), "{output:?}");
                assert_eq!(output.stdout, b"ok\n");
            }
        },
    );
}

#[test]
fn a_full_socket_times_out_and_a_regular_file_rejects_deadlines() {
    use std::io::{ErrorKind, Write};
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;

    let source = format!(
        r#"
        import /io as io;
        import /unwrap;

        fn main() -> void {{
            let fd = io::with_deadline(io::stdout(), io::deadline_after_ms(50));
            match (io::write_all(fd, "x").unwrap_err()) {{
                io::IoError::TimedOut => {{}}, _ => abort(),
            }}
            let input = io::with_deadline(io::stdin(), io::deadline_after_ms(5000));
            let @one: [u8; 1] = [0];
            match (io::read(input, &mut one[..]).unwrap_err()) {{
                io::IoError::Os({unsupported}) => {{}}, _ => abort(),
            }}
            io::read_exact(io::stdin(), &mut one[..]).unwrap();
            if (one[0] != 42) {{ abort(); }}
        }}
        "#,
        unsupported = libc::ENOTSUP,
    );
    native::for_each_command(&source, &[true], |_, mut command| {
        // Fill the socket before launch. Keep the other end open and idle.
        let (mut writer, _reader) = UnixStream::pair().unwrap();
        writer.set_nonblocking(true).unwrap();
        loop {
            match writer.write(&[0; 4096]) {
                Ok(0) => panic!("socket made no progress"),
                Ok(_) => {}
                Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                Err(e) => panic!("{e}"),
            }
        }
        writer.set_nonblocking(false).unwrap();
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), [42]).unwrap();
        let child = command
            .env("SOME_WORKERS", "1")
            .stdin(file.reopen().unwrap())
            .stdout(OwnedFd::from(writer))
            .spawn()
            .unwrap();
        assert!(native::finish(child).unwrap().success());
    });
}

#[test]
fn a_deadline_view_keeps_the_stream_borrowed() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.lang");
    std::fs::write(
        &file,
        r#"
        import /io as io;
        import /net as net;
        import /unwrap;

        fn main() -> void {
            let addr = net::address("127.0.0.1", 1).unwrap();
            let stream = net::connect(&addr).unwrap();
            let fd = io::with_deadline(net::descriptor(&stream), io::deadline_after_ms(50));
            net::close(move stream).unwrap();
            io::write_all(fd, "x").unwrap();
        }
        "#,
    )
    .unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_some-lang"))
        .arg("check")
        .arg(file)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && errors.contains("conflicting borrow"),
        "{errors}"
    );
}
