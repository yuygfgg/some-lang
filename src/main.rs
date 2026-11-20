//! The `some-lang` command-line entry point.
//!
//! This is the only place that exits the process. The library returns
//! structured outcomes and never calls `std::process::exit`.

fn main() {
    let mut sources = some_lang::source::SourceMap::new();
    let outcome = some_lang::driver::run_cli_os(std::env::args_os().skip(1), &mut sources);
    let text = outcome.render(&sources);
    if !text.is_empty() {
        use std::io::Write as _;
        let mut stderr = std::io::stderr().lock();
        let _ = stderr.write_all(text.as_bytes());
        let _ = stderr.flush();
    }
    std::process::exit(outcome.code);
}
