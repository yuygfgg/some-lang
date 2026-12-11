//! Native ELF and Mach-O targets supported by the runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeTarget {
    DarwinArm64,
    DarwinX86_64,
    LinuxX86_64,
}

impl NativeTarget {
    // Keep the names used by callers of the original DarwinTarget API.
    #[allow(non_upper_case_globals)]
    pub const Arm64: Self = Self::DarwinArm64;
    #[allow(non_upper_case_globals)]
    pub const X86_64: Self = Self::DarwinX86_64;

    pub fn arch(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "arm64",
            Self::DarwinX86_64 | Self::LinuxX86_64 => "x86_64",
        }
    }

    pub fn triple(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "aarch64-apple-darwin",
            Self::DarwinX86_64 => "x86_64-apple-darwin",
            Self::LinuxX86_64 => "x86_64-unknown-linux-gnu",
        }
    }

    pub fn os(self) -> &'static str {
        match self {
            Self::DarwinArm64 | Self::DarwinX86_64 => "macos",
            Self::LinuxX86_64 => "linux",
        }
    }

    pub fn is_darwin(self) -> bool {
        matches!(self, Self::DarwinArm64 | Self::DarwinX86_64)
    }

    /// Mach-O prefixes C symbols with an underscore; ELF does not.
    pub fn symbol(self, name: &str) -> String {
        if let Some(literal) = name.strip_prefix('\u{1}') {
            literal.to_owned()
        } else if self.is_darwin() {
            format!("_{name}")
        } else {
            name.to_owned()
        }
    }

    /// Assembly source for the stack switch, task entry, and call gate.
    pub fn stack_source(self) -> &'static str {
        match self {
            Self::DarwinArm64 => "stack_darwin_arm64.S",
            Self::DarwinX86_64 => "stack_darwin_x86_64.S",
            Self::LinuxX86_64 => "stack_linux_x86_64.S",
        }
    }

    /// The runtime bundle is built only for targets the host toolchain supports.
    pub fn supported_on_host(self) -> bool {
        match self {
            Self::DarwinArm64 | Self::DarwinX86_64 => cfg!(target_os = "macos"),
            Self::LinuxX86_64 => cfg!(all(target_os = "linux", target_arch = "x86_64")),
        }
    }

    pub(crate) fn host() -> Result<Self, String> {
        match (std::env::consts::OS, std::env::consts::ARCH) {
                ("macos", "aarch64") => Ok(Self::DarwinArm64),
                ("macos", "x86_64") => Ok(Self::DarwinX86_64),
                ("linux", "x86_64") => Ok(Self::LinuxX86_64),
                (os, arch) => Err(format!(
                    "native compilation is not supported on {os}/{arch}; use --no-default-features for the interpreter"
                )),
            }
    }

    /// Default output target for the CLI and library.
    pub fn from_env() -> Result<Self, String> {
        match std::env::var("SOME_LANG_TARGET") {
            Ok(s) => s.parse(),
            Err(std::env::VarError::NotPresent) => Self::host(),
            Err(e) => Err(format!("invalid SOME_LANG_TARGET: {e}")),
        }
    }
}

impl std::str::FromStr for NativeTarget {
    type Err = String;
    fn from_str(target: &str) -> Result<Self, String> {
        match target {
            "aarch64-apple-darwin" => Ok(Self::DarwinArm64),
            "x86_64-apple-darwin" => Ok(Self::DarwinX86_64),
            "x86_64-unknown-linux-gnu" => Ok(Self::LinuxX86_64),
            _ => Err(format!(
                "unsupported native target '{target}'; expected aarch64-apple-darwin, x86_64-apple-darwin, or x86_64-unknown-linux-gnu"
            )),
        }
    }
}

// Each bundle uses one triple for bitcode, data layout, and runtime objects.
#[cfg(all(feature = "native", target_os = "macos"))]
macro_rules! runtime_file {
    ($target:expr, $file:literal) => {
        match $target {
            $crate::native::NativeTarget::DarwinArm64 => {
                include_bytes!(concat!(env!("OUT_DIR"), "/aarch64-apple-darwin/", $file)).as_slice()
            }
            $crate::native::NativeTarget::DarwinX86_64 => {
                include_bytes!(concat!(env!("OUT_DIR"), "/x86_64-apple-darwin/", $file)).as_slice()
            }
            $crate::native::NativeTarget::LinuxX86_64 => {
                unreachable!("target support is checked before loading runtime files")
            }
        }
    };
}
#[cfg(all(feature = "native", target_os = "linux", target_arch = "x86_64"))]
macro_rules! runtime_file {
    ($target:expr, $file:literal) => {
        match $target {
            $crate::native::NativeTarget::LinuxX86_64 => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/x86_64-unknown-linux-gnu/",
                $file
            ))
            .as_slice(),
            _ => unreachable!("target support is checked before loading runtime files"),
        }
    };
}
#[cfg(feature = "native")]
pub(super) use runtime_file;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn linux_x86_64_uses_elf_symbols_and_the_linux_stack_entry() {
        let target: NativeTarget = "x86_64-unknown-linux-gnu".parse().unwrap();
        assert_eq!(target.triple(), "x86_64-unknown-linux-gnu");
        assert_eq!(target.os(), "linux");
        assert_eq!(target.symbol("sl_stack_gate"), "sl_stack_gate");
        assert_eq!(target.stack_source(), "stack_linux_x86_64.S");
    }

    #[test]
    fn darwin_targets_keep_mach_o_symbol_prefixes() {
        let target: NativeTarget = "x86_64-apple-darwin".parse().unwrap();
        assert_eq!(target.symbol("sl_stack_gate"), "_sl_stack_gate");
        assert_eq!(target.symbol("\u{1}_foo$UNIX2003"), "_foo$UNIX2003");
        assert_eq!(target.stack_source(), "stack_darwin_x86_64.S");
    }
}
