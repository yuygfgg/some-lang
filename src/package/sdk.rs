//! The SDK tree embedded in a standalone compiler.

use std::io;
use std::path::{Path, PathBuf};

pub(crate) const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/std");
pub(crate) static FILES: &[(&str, &[u8])] = include!(concat!(env!("OUT_DIR"), "/std_files.rs"));

fn contents(path: &Path) -> Option<&'static [u8]> {
    let relative = path.strip_prefix(ROOT).ok()?;
    let i = FILES
        .binary_search_by(|(name, _)| Path::new(name).cmp(relative))
        .ok()?;
    Some(FILES[i].1)
}

pub(crate) fn text(path: &Path) -> Option<&'static str> {
    std::str::from_utf8(contents(path)?).ok()
}

/// Embedded modules have canonical names even when the SDK has no files on disk.
pub(crate) fn module_path(path: &Path, use_bundle: bool) -> io::Result<PathBuf> {
    let root = Path::new(ROOT);
    match path.strip_prefix(root) {
        Ok(relative) if use_bundle => {
            let canonical = super::member(root, relative).map_err(io::Error::other)?;
            contents(&canonical)
                .map(|_| canonical)
                .ok_or_else(|| io::ErrorKind::NotFound.into())
        }
        _ => path.canonicalize(),
    }
}

#[cfg(feature = "native")]
pub(crate) fn contains(path: &Path) -> bool {
    contents(path).is_some()
}
