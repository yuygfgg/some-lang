use std::fs;
use std::os::unix::fs::{symlink, FileTypeExt, PermissionsExt};
use std::os::unix::net::UnixListener;

#[path = "support/native.rs"]
mod native;

#[test]
fn files_directories_buffers_clocks_and_resolution() {
    native::for_each_command(
        include_str!("fixtures/system_io.lang"),
        &[false, true],
        |backend, mut command| {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            fs::write(root.join("original"), b"abcdefgh").unwrap();
            fs::hard_link(root.join("original"), root.join("alias")).unwrap();
            symlink("original", root.join("link")).unwrap();
            symlink("absent", root.join("dangling")).unwrap();
            let save = root.join("save");
            fs::create_dir_all(save.join("dir")).unwrap();
            fs::write(save.join("file"), b"a\0b").unwrap();
            fs::set_permissions(save.join("file"), fs::Permissions::from_mode(0o751)).unwrap();
            fs::hard_link(save.join("file"), save.join("alias")).unwrap();
            symlink("file", save.join("link")).unwrap();
            let socket = save.join("socket");
            let _listener = UnixListener::bind(&socket).unwrap();
            let output =
                native::run_command(command.current_dir(root).env("SOME_WORKERS", "1")).unwrap();
            assert!(output.status.success(), "{backend:?}: {output:?}");
            assert_eq!(output.stdout, b"ok\n");
            assert_eq!(fs::read(root.join("original")).unwrap(), b"abcdefgh");
            assert!(fs::read(root.join("alias")).unwrap().is_empty());
            assert_eq!(fs::read(root.join("edited")).unwrap(), b"abXY\0");
            assert!(!root.join("nested").exists());
            assert_eq!(
                fs::read_link(save.join("link")).unwrap(),
                std::path::Path::new("file")
            );
            assert_eq!(fs::read(save.join("alias")).unwrap(), b"a\0b");
            assert_eq!(fs::read(save.join("file")).unwrap(), b"c\0d");
            assert_eq!(fs::read(save.join("new")).unwrap(), b"\0");
            let mode = |name| fs::metadata(save.join(name)).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode("file"), 0o751);
            assert_eq!(mode("new"), 0o600);
            assert!(fs::symlink_metadata(socket)
                .unwrap()
                .file_type()
                .is_socket());
            assert!(save.join("dir").is_dir());
            assert_eq!(fs::read_dir(save).unwrap().count(), 6);
        },
    );
}

#[cfg(feature = "native")]
#[test]
fn a_failed_transfer_preserves_the_destination_and_removes_the_temporary_file() {
    use std::os::unix::process::CommandExt;

    let source = r#"
import /fmt/raw as out;
import /fs as fs;
import /io as io;
import /unwrap;

fn main() -> void {
    match (fs::write_atomic("note", "longer than the limit").unwrap_err()) {
        io::IoError::Os(code) => out::write_i64(code as i64),
        _ => abort(),
    }
}
"#;
    native::for_each_command(source, &[true], |backend, mut command| {
        // Limit only the compiled program. The interpreter builds a C shim first.
        if backend != native::Backend::Native {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let note = dir.path().join("note");
        fs::write(&note, b"old").unwrap();
        // Allow the first four bytes, then make write return EFBIG.
        unsafe {
            command.pre_exec(|| {
                let limit = libc::rlimit {
                    rlim_cur: 4,
                    rlim_max: 4,
                };
                if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR
                    || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
                {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        let output = native::run_command(command.current_dir(dir.path())).unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, libc::EFBIG.to_string().as_bytes());
        assert_eq!(fs::read(note).unwrap(), b"old");
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    });
}
