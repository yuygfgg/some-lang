//! Parse command options once, before selecting a source or project entry.

use super::{DumpMode, DEFAULT_CLI_INSTRUCTION_LIMIT};
use crate::native::{BuildOptions, LinkInputs};
use crate::package::Selection;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

pub(super) fn proof_check<'a>(
    args: &[&'a str],
) -> Option<(crate::lean::Check<'a>, Option<&'a Path>)> {
    use crate::lean::Check;
    let (subject, root) = match args {
        ["check", subject] => (*subject, None),
        ["check", subject, "--std-root", root]
        | ["check", "--std-root", root, subject]
        | ["--std-root", root, "check", subject] => (*subject, Some(Path::new(*root))),
        _ => return None,
    };
    let check = match subject {
        "--std" => Check::StandardLibrary,
        "--proofs" => Check::Suite,
        path if path.ends_with(".lean") && !path.starts_with('-') => Check::File(Path::new(path)),
        _ => return None,
    };
    Some((check, root))
}

#[derive(Clone, Copy)]
pub(super) enum Interpreter {
    Rust,
    Lean,
}

#[derive(Clone, Copy)]
pub(super) enum Command {
    Check,
    Proof(crate::lean::ProofAction),
    Run,
    Build,
    Dump(DumpMode),
}

pub(super) struct Invocation {
    pub command: Command,
    pub selection: Selection,
    pub file: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub build: BuildOptions,
    pub link: LinkInputs,
    pub meta_checks: bool,
    pub run_checks: bool,
    pub interpreter: Interpreter,
    pub instruction_limit: u64,
}

impl Invocation {
    pub fn parse(args: &[&str]) -> Result<Option<Self>, String> {
        let mut command = None;
        let mut selection = Selection::default();
        let mut build = BuildOptions::default();
        let mut link = LinkInputs::default();
        let mut meta_checks = false;
        let mut run_checks = true;
        let mut interpreter = None;
        let mut instruction_limit = None;
        let mut file = None;
        let mut output = None;
        let mut args = args.iter().copied();
        while let Some(arg) = args.next() {
            if matches!(arg, "--help" | "-h") && command.is_none() && args.len() == 0 {
                return Ok(None);
            }
            let mut value = || {
                args.next()
                    .ok_or_else(|| format!("{arg} requires an argument"))
            };
            match arg {
                "--meta-checks" if !meta_checks => meta_checks = true,
                "--interpreter"
                    if matches!(command, Some(Command::Run)) && interpreter.is_none() =>
                {
                    interpreter = Some(match value()? {
                        "rust" => Interpreter::Rust,
                        "lean" => Interpreter::Lean,
                        name => {
                            return Err(format!(
                                "unknown interpreter '{name}', expected rust or lean"
                            ))
                        }
                    });
                }
                "--no-run-checks" if matches!(command, Some(Command::Run)) && run_checks => {
                    run_checks = false
                }
                "--instruction-limit"
                    if matches!(command, Some(Command::Run)) && instruction_limit.is_none() =>
                {
                    let limit = value()?.parse::<NonZeroU64>().map_err(|_| {
                        format!("{arg} requires a positive integer up to {}", u64::MAX)
                    })?;
                    instruction_limit = Some(limit.get());
                }
                "--std-root" if selection.std_root.is_none() => {
                    selection.std_root = Some(value()?.into())
                }
                "--manifest-path" if selection.manifest.is_none() => {
                    selection.manifest = Some(value()?.into())
                }
                "--package-root" => selection.libraries.push(value()?.into()),
                "--entry" if selection.entry.is_none() => selection.entry = Some(value()?.into()),
                "--target" if build.target.is_none() => {
                    build.target = Some(
                        args.next()
                            .ok_or("--target requires a target triple")?
                            .parse()?,
                    )
                }
                _ if command.is_none() => {
                    command = Some(match arg {
                        "check" => Command::Check,
                        "run" => Command::Run,
                        "build" => Command::Build,
                        "proof" => {
                            use crate::lean::ProofAction;
                            Command::Proof(match value()? {
                                "init" => ProofAction::Init,
                                "add" => ProofAction::Add,
                                "list" => ProofAction::List,
                                "show" => ProofAction::Show,
                                other => return Err(format!(
                                    "unknown proof action '{other}', expected init, add, list, or show"
                                )),
                            })
                        }
                        "dump" => {
                            let mode = value()?;
                            Command::Dump(DumpMode::parse(mode).ok_or_else(|| {
                                format!(
                                    "unknown dump mode '{mode}'; expected expanded, mir, schema, or analysis"
                                )
                            })?)
                        }
                        _ => return Err(format!("unknown subcommand '{arg}'")),
                    })
                }
                "--c-shim" if command.is_some() => link.c_shims.push(value()?.into()),
                flag if command.is_some()
                    && ["-I", "-L", "-l"]
                        .iter()
                        .any(|prefix| flag.starts_with(prefix)) =>
                {
                    let (option, attached) = flag.split_at(2);
                    let val = if attached.is_empty() {
                        value()?
                    } else {
                        attached
                    };
                    match option {
                        "-I" => link.include_dirs.push(val.into()),
                        "-L" => link.library_dirs.push(val.into()),
                        _ => link.libraries.push(val.into()),
                    }
                }
                _ if matches!(command, Some(Command::Build)) && arg.starts_with('-') => match arg {
                    "-g" => build.debug = true,
                    "-O0" => build.optimize = false,
                    "-O2" => build.optimize = true,
                    "--emit-llvm" => build.emit_llvm = true,
                    "-o" if output.is_none() => output = Some(value()?.into()),
                    _ => return Err(format!("unknown or repeated build option '{arg}'")),
                },
                _ if !arg.starts_with('-') && file.is_none() => file = Some(arg.into()),
                _ => return Err(format!("unexpected argument '{arg}'")),
            }
        }
        let command = command.ok_or("missing subcommand")?;
        Ok(Some(Self {
            command,
            selection,
            file,
            output,
            build,
            link,
            meta_checks,
            run_checks,
            interpreter: interpreter.unwrap_or(Interpreter::Rust),
            instruction_limit: instruction_limit.unwrap_or(DEFAULT_CLI_INSTRUCTION_LIMIT),
        }))
    }
}
