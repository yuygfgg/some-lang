//! Optional symbol index for the some-lang editor. The proof host never
//! consumes it. Reopen only current sources selected by the active project.

use super::{cache, Builder, Export, LawLoader, Source};
use crate::driver::editor::LawExport;
use crate::ids::{FileId, Span};
use crate::package::Packages;
use crate::source::SourceMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

#[derive(Serialize, Deserialize)]
struct Index {
    version: u64,
    bundled: bool,
    inputs: BTreeMap<String, (u64, u64)>,
    exports: Vec<Export>,
}

fn version() -> u64 {
    cache::hash((env!("SOME_PROOF_LOGIC_ID"), env!("SOME_PROOF_COMPILER_ID")))
}

fn index_path(builder: &Builder, name: &str) -> PathBuf {
    builder
        .local_objects
        .join("laws")
        .join(format!("{:016x}.json", cache::hash(name)))
}

fn fingerprint(object: &Path) -> Option<u64> {
    let stat = object.metadata().ok()?;
    let stamp = fs::read(object.with_extension("proof")).ok()?;
    Some(cache::hash((stamp, stat.len(), stat.modified().ok()?)))
}

fn write(loader: &LawLoader, module: &str, exports: Vec<Export>) -> Option<()> {
    let builder = &loader.builder;
    let inputs = builder.law_inputs.as_ref()?;
    let mut index = Index {
        version: version(),
        bundled: builder.sdk.explicit_root().is_none(),
        inputs: BTreeMap::new(),
        exports,
    };
    let mut pending = vec![module];
    while let Some(name) = pending.pop() {
        if index.inputs.contains_key(name) {
            continue;
        }
        let checked = builder.built.get(name)?;
        checked.import_id()?;
        let (source, deps) = inputs.get(name)?;
        index
            .inputs
            .insert(name.to_owned(), (*source, fingerprint(checked.path())?));
        pending.extend(deps.iter().map(String::as_str));
    }
    let bytes = serde_json::to_vec(&index).ok()?;
    let path = index_path(builder, module);
    if fs::read(&path).ok().as_ref() == Some(&bytes) {
        return Some(());
    }
    // Keep even a package or SDK index in the caller's build directory.
    let dir = path.parent()?;
    fs::create_dir_all(dir).ok()?;
    let mut temp = tempfile::NamedTempFile::new_in(dir).ok()?;
    temp.write_all(&bytes).ok()?;
    temp.persist(path).ok()?;
    Some(())
}

pub(super) fn publish(loader: &LawLoader, exports: &[Export]) {
    let mut modules = BTreeMap::<String, Vec<Export>>::new();
    for export in exports {
        modules
            .entry(export.module.clone())
            .or_default()
            .push(export.clone());
    }
    for (name, laws) in modules {
        if loader.direct.contains_key(&name) {
            let _ = write(loader, &name, laws);
        }
    }
}

fn item(export: Export) -> Option<(Export, Vec<String>)> {
    let parameters = export.parameters().ok()?;
    let params = parameters
        .iter()
        .map(|param| {
            Some(
                export
                    .params
                    .get(param.span.start as usize..param.span.end as usize)?
                    .to_owned(),
            )
        })
        .collect::<Option<Vec<_>>>()?;
    Some((export, params))
}

fn selection(law: &Export, file: FileId, sources: &SourceMap) -> Option<Span> {
    // Lean positions use one-based lines and zero-based Unicode columns.
    let (line, column) = law.selection?;
    let source = sources.file(file)?;
    let line = line.checked_sub(1)?;
    let text = source.line_text(line)?;
    let end = text
        .char_indices()
        .map(|(offset, _)| offset)
        .chain(std::iter::once(text.len()))
        .nth(column as usize)?;
    let start = end.checked_sub(law.name.len())?;
    if text.get(start..end)? != law.name {
        return None;
    }
    let base = source.line_start(line)?;
    Some(Span::new(file, base + start as u32, base + end as u32))
}

fn read(
    builder: &Builder,
    module: &str,
    direct: &Source,
    buffers: &BTreeMap<PathBuf, String>,
    sources: &mut SourceMap,
    watched: &mut BTreeSet<PathBuf>,
) -> Option<Vec<LawExport>> {
    let location = index_path(builder, module);
    watched.insert(location.clone());
    watched.insert(direct.path.clone());
    let index: Index = serde_json::from_slice(&fs::read(location).ok()?).ok()?;
    if index.version != version() || !index.inputs.contains_key(module) {
        return None;
    }
    let original = direct.text(builder.sdk, module).ok()?;
    for (name, (expected, object)) in &index.inputs {
        // Never follow a path from the index. Resolve logical module names
        // through the active SDK and the current dependency export table.
        if name.contains(['/', '\\']) || name.split('.').any(str::is_empty) {
            return None;
        }
        let imported;
        let input;
        let (path, text) = if name == module {
            (&direct.path, &original)
        } else {
            imported = Source::for_module(builder, name).ok()??;
            watched.insert(imported.path.clone());
            input = imported.text(builder.sdk, name).ok()?;
            (&imported.path, &input)
        };
        if cache::hash((path, text)) != *expected || buffers.get(path).is_some_and(|b| b != text) {
            return None;
        }
        let root = if name.starts_with("SomeLang.Packages.") || name.starts_with("SomeLang.Local.")
        {
            &builder.local_objects
        } else if index.bundled {
            Path::new(super::super::OBJECTS)
        } else {
            &builder.objects
        };
        if fingerprint(&cache::object(root, name))? != *object {
            return None;
        }
    }
    let mut names = BTreeSet::new();
    let entries = index
        .exports
        .into_iter()
        .map(|law| {
            if law.module != module || !names.insert(law.name.clone()) {
                return None;
            }
            item(law)
        })
        .collect::<Option<Vec<_>>>()?;
    let file = sources
        .add_file(direct.path.to_string_lossy(), original)
        .ok()?;
    Some(
        entries
            .into_iter()
            .map(|(law, params)| {
                let span = selection(&law, file, sources).unwrap_or_else(|| Span::empty(file, 0));
                LawExport {
                    name: law.name,
                    full_name: law.full_name,
                    params,
                    span,
                }
            })
            .collect(),
    )
}

/// Resolve imports even in a partial source snapshot. Only the proof command
/// can populate the optional symbol list. This reader never initializes Lean.
pub(crate) fn editor_laws(
    entry: &Path,
    packages: &Packages,
    owner: &Path,
    path: &str,
    buffers: &BTreeMap<PathBuf, String>,
    sources: &mut SourceMap,
    watched: &mut BTreeSet<PathBuf>,
) -> Option<(PathBuf, Vec<LawExport>)> {
    let mut builder = Builder::new(&packages.sdk);
    builder.set_libraries(entry, &packages.library_exports());
    let loader = LawLoader {
        builder,
        direct: BTreeMap::new(),
    };
    if path.starts_with("./") || path.starts_with("../") {
        watched.insert(crate::driver::editor::normalize_path(
            &owner.with_file_name(path).with_extension("lean"),
        ));
    }
    let (name, source) = loader.resolve(owner, path).ok()?;
    let symbols =
        read(&loader.builder, &name, &source, buffers, sources, watched).unwrap_or_default();
    Some((source.path, symbols))
}
