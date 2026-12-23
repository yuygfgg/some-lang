//! The declaration supplies the ABI. A neighboring .ffi.lean file can
//! select a shadow for that ABI independently of the ownership model.

use super::abi::{self, list, string, Owned};
use super::modules;
use super::proof::{templates::ProofAction, Elaboration};
use crate::driver::CompiledProgram;
use crate::ids::FileId;
use crate::types::ffi::{ForeignParam, ForeignSignature, ForeignValue};
use crate::types::RefMode;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;

fn scalar(value: Option<ForeignValue>) -> Owned<abi::FfiScalar> {
    match value {
        None => abi::ffi_unit(),
        Some(ForeignValue::Bool) => abi::ffi_bool(),
        Some(ForeignValue::Integer(t)) => abi::ffi_int(t.into()),
        Some(ForeignValue::Float(t)) => abi::ffi_float(t.into()),
        Some(ForeignValue::Handle) => abi::ffi_handle(),
    }
}

pub(super) fn signature(sig: &ForeignSignature) -> Owned<abi::FfiSignature> {
    let params = sig.parameters.iter().map(|p| match p {
        ForeignParam::Value(value) => abi::ffi_value(scalar(Some(*value))),
        ForeignParam::Bytes(mode) => abi::ffi_bytes((*mode == RefMode::Exclusive).into()),
        ForeignParam::Callback { parameters, result } => abi::ffi_callback(
            list(parameters.iter().map(|v| scalar(Some(*v)))),
            scalar(*result),
        ),
    });
    abi::ffi_signature(list(params), scalar(sig.result))
}

pub(super) struct Declarations {
    pub(super) entry: bool,
    pub(super) fingerprint: u64,
    entries: abi::List<abi::External>,
}

pub(super) fn declarations(
    program: &CompiledProgram,
    file: FileId,
) -> Result<Declarations, String> {
    let mut entries = Vec::new();
    let mut hash = DefaultHasher::new();
    // The selected executable can override a dependency without editing
    // it. A library can publish defaults only for its own declarations.
    let entry = file == program.file && program.entry_main().is_some();
    for (id, binding, def) in program.foreign_functions() {
        let declared = def.span.file == file;
        if !declared && !entry {
            continue;
        }
        let sig = ForeignSignature::from_value(&program.types, &program.definitions, def)?;
        let name = program
            .function_name(id)
            .map(super::capture::display_name)
            .unwrap_or_else(|| binding.symbol.clone());
        (&binding.symbol, &name, &sig, declared).hash(&mut hash);
        entries.push(abi::ffi_decl(
            string(&binding.symbol),
            string(&name),
            signature(&sig),
            declared.into(),
        ));
    }
    Ok(Declarations {
        entry,
        fingerprint: hash.finish(),
        entries: list(entries.into_iter()),
    })
}

fn start(
    path: &Path,
    text: &str,
    name: &str,
    imports: modules::Imports<'_>,
) -> Result<Owned<abi::Session>, String> {
    let session = abi::start_file(
        string(&path.to_string_lossy()),
        string(text),
        string(name),
        list(std::iter::empty()),
        list(imports.paths.into_iter()),
        string(""),
        abi::failure_site().result()?,
    )
    .result()?;
    if !abi::request_selector(session.share()).text().is_empty() {
        return Err(
            "put function proofs in the source's .lean file, outside the FFI module".into(),
        );
    }
    Ok(session)
}

pub(super) fn compile(
    path: &Path,
    text: &str,
    name: &str,
    decls: Declarations,
    imports: modules::Imports<'_>,
    output: &Path,
) -> Result<Elaboration, String> {
    let session = start(path, text, name, imports)?;
    // Validate the entire file against its owner, even for symbols the
    // current caller does not use. Only audited modules reach the cache.
    abi::ffi_templates(session.share(), decls.entries, true.into()).result()?;
    let messages = abi::finish_file(session, string(&output.to_string_lossy()), string(""))
        .result()?
        .text();
    Ok(Elaboration {
        messages,
        requested_mir: false,
        inputs: modules::Inputs::default(),
    })
}

pub(super) fn render(
    program: &CompiledProgram,
    source: &Path,
    text: &str,
    action: ProofAction,
) -> Result<(String, String), String> {
    const HEADER: &str = "import SomeLang.FFI.Refine\n";
    let fresh = text.trim().is_empty();
    let text = if fresh { HEADER } else { text };
    let imports = modules::require_imports(program, text)?;
    let path = source.with_extension("ffi.lean");
    let session = start(&path, text, "SomeLangShadow", imports)?;
    let (file, _) = program
        .source_modules()
        .find(|(_, p)| *p == source)
        .ok_or("missing foreign source")?;
    let listing = action == ProofAction::List;
    let mut out = abi::ffi_templates(
        session.share(),
        declarations(program, file)?.entries,
        listing.into(),
    )
    .result()?
    .text();
    abi::finish_file(session, string(""), string("")).result()?;
    if !listing && fresh && !out.is_empty() {
        out.insert_str(0, HEADER);
    }
    Ok((out, String::new()))
}
