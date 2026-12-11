//! Parse command options once, before selecting a source or project entry.

use super::DumpMode;
use crate::native::{BuildOptions, LinkInputs};
use crate::package::Selection;
use std::path::PathBuf;

#[derive(Clone, Copy)]
pub(super) enum Command {
    Check,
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
    pub test_output: bool,
}

impl Invocation {
    pub fn parse(args: &[String]) -> Result<Option<Self>, String> {
        let mut command = None;
        let mut selection = Selection::default();
        let mut build = BuildOptions::default();
        let mut link = LinkInputs::default();
        let mut file = None;
        let mut output = None;
        let mut test_output = false;
        let mut args = args.iter().map(String::as_str);
        while let Some(arg) = args.next() {
            if matches!(arg, "--help" | "-h") && command.is_none() && args.len() == 0 {
                return Ok(None);
            }
            let mut value = || {
                args.next()
                    .ok_or_else(|| format!("{arg} requires an argument"))
            };
            match arg {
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
                        "dump" => {
                            let mode = value()?;
                            Command::Dump(DumpMode::parse(mode).ok_or_else(|| {
                                format!(
                                    "unknown dump mode '{mode}'; expected mir, schema, or analysis"
                                )
                            })?)
                        }
                        _ => return Err(format!("unknown subcommand '{arg}'")),
                    })
                }
                "--test-output" if matches!(command, Some(Command::Run)) => test_output = true,
                "--c-shim" if matches!(command, Some(Command::Build | Command::Run)) => {
                    link.c_shims.push(value()?.into())
                }
                flag if matches!(command, Some(Command::Build | Command::Run))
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
            test_output,
        }))
    }
}
