//! Mach-O targets supported by the native runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DarwinTarget {
    Arm64,
    X86_64,
}

impl DarwinTarget {
    pub fn arch(self) -> &'static str {
        match self {
            Self::Arm64 => "arm64",
            Self::X86_64 => "x86_64",
        }
    }

    pub fn triple(self) -> &'static str {
        match self {
            Self::Arm64 => "aarch64-apple-darwin",
            Self::X86_64 => "x86_64-apple-darwin",
        }
    }

    /// Flags required by the Darwin runtime in either final link driver.
    #[cfg(feature = "native")]
    pub(super) fn runtime_link_flags(self) -> &'static [&'static str] {
        &["-pthread", "-lm"]
    }

    /// Default output target for the CLI and library.
    pub fn from_env() -> Result<Self, String> {
        match std::env::var("SOME_LANG_TARGET") {
            Ok(s) => s.parse(),
            Err(std::env::VarError::NotPresent) if cfg!(target_arch = "x86_64") => Ok(Self::X86_64),
            Err(std::env::VarError::NotPresent) => Ok(Self::Arm64),
            Err(e) => Err(format!("invalid SOME_LANG_TARGET: {e}")),
        }
    }
}

impl std::str::FromStr for DarwinTarget {
    type Err = String;
    fn from_str(target: &str) -> Result<Self, String> {
        match target {
            "aarch64-apple-darwin" => Ok(Self::Arm64),
            "x86_64-apple-darwin" => Ok(Self::X86_64),
            _ => Err(format!("unsupported native target '{target}'; expected aarch64-apple-darwin or x86_64-apple-darwin")),
        }
    }
}

// Each bundle uses one triple for bitcode, data layout, and runtime objects.
#[cfg(feature = "native")]
macro_rules! runtime_file {
    ($target:expr, $file:literal) => {
        match $target {
            $crate::native::DarwinTarget::Arm64 => {
                include_bytes!(concat!(env!("OUT_DIR"), "/aarch64-apple-darwin/", $file)).as_slice()
            }
            $crate::native::DarwinTarget::X86_64 => {
                include_bytes!(concat!(env!("OUT_DIR"), "/x86_64-apple-darwin/", $file)).as_slice()
            }
        }
    };
}
#[cfg(feature = "native")]
pub(super) use runtime_file;
