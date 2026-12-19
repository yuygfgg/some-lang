use std::fs;
use std::os::unix::fs::symlink;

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
            let output =
                native::run_command(command.current_dir(root).env("SOME_WORKERS", "1")).unwrap();
            assert!(output.status.success(), "{backend:?}: {output:?}");
            assert_eq!(output.stdout, b"ok\n");
            assert_eq!(fs::read(root.join("original")).unwrap(), b"abcdefgh");
            assert_eq!(fs::read(root.join("edited")).unwrap(), b"abXY\0");
            assert!(!root.join("nested").exists());
        },
    );
}
