//! C prototypes are shared by both backends. Native adapters marshal typed
//! storage directly. The interpreter supplies its own wire-format adapters.

use crate::driver::CheckedProgram;
use crate::frontend::ast::ForeignBinding;
use crate::ids::BodyId;
use crate::types::ffi::{CRecord, CScalar, CType, ForeignParam, ForeignSignature};
use crate::types::{FloatType, IntType, RefMode};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(crate) struct AdapterSource {
    pub(crate) header: String,
    pub(crate) source: String,
}

pub(crate) fn adapter_name(body: BodyId) -> String {
    format!("sl_ffi_adapter_{}", body.index())
}

pub(crate) fn generate(
    checked: &CheckedProgram,
    reachable: impl Fn(BodyId) -> bool,
    private_header: &str,
    adapter: impl Fn(&mut String, &str, &ForeignBinding, &ForeignSignature),
) -> Result<Option<AdapterSource>, String> {
    let program = &checked.program;
    let mut header = String::from(
        "#pragma once\n#include <stdint.h>\n#include <stddef.h>\n\
         #ifndef __cplusplus\n",
    );
    let mut cpp = BTreeMap::<usize, Header>::new();
    let mut c = Header::default();
    for (&id, record) in &program.definitions.c_records {
        c.record(record, false);
        let file = program.definitions.type_def(id).unwrap().span.file;
        if let Some(&package) = program.package_inputs.ffi_packages.get(&file) {
            cpp.entry(package).or_default().record(record, true);
        }
    }
    let mut source = format!("#include \"some_lang_ffi.h\"\n#include \"{private_header}\"\n");
    let mut empty = c.text.is_empty();
    for (body, binding, def) in program.foreign_functions() {
        let sig = ForeignSignature::from_value(&program.types, &program.definitions, def)?;
        let enabled = reachable(body);
        if !binding.runtime {
            // Check unreachable bindings too. C adapters need all public
            // declarations. Other packages can use C names reserved by C++.
            prototype(&mut c.text, &binding.symbol, &sig, false);
            if let Some(&package) = program.package_inputs.ffi_packages.get(&def.span.file) {
                let h = cpp.entry(package).or_default();
                for param in &sig.parameters {
                    match param {
                        ForeignParam::Value(ty) | ForeignParam::Borrow { element: ty, .. } => {
                            h.include(ty, true)
                        }
                        ForeignParam::Callback { parameters, result } => {
                            for ty in parameters.iter().chain(result) {
                                h.include(ty, true);
                            }
                        }
                    }
                }
                if let Some(ty) = &sig.result {
                    h.include(ty, true);
                }
                prototype(&mut h.text, &binding.symbol, &sig, true);
            }
        } else if enabled {
            prototype(&mut source, &binding.symbol, &sig, false);
        }
        if enabled {
            adapter(&mut source, &adapter_name(body), binding, &sig);
        }
        empty = false;
    }
    header.push_str(&c.text);
    header.push_str("#else\nextern \"C\" {\n");
    for (package, declarations) in cpp {
        writeln!(header, "#ifdef SOME_LANG_FFI_PACKAGE_{package}").unwrap();
        writeln!(header, "#undef SOME_LANG_FFI_PACKAGE_{package}").unwrap();
        header.push_str(&declarations.text);
        header.push_str("#endif\n");
    }
    header.push_str("}\n#endif\n");
    Ok((!empty).then_some(AdapterSource { header, source }))
}

pub(crate) fn base(ty: &CType, cpp: bool) -> &str {
    let scalar = match ty {
        CType::Record(r) => return &r.name,
        CType::Array { element, .. } => return base(element, cpp),
        CType::Scalar(scalar) => scalar,
    };
    match scalar {
        CScalar::Bool if cpp => "bool",
        CScalar::Bool => "_Bool",
        CScalar::Handle => "void *",
        CScalar::Float(FloatType::F32) => "float",
        CScalar::Float(FloatType::F64) => "double",
        CScalar::Integer(i) => match i {
            IntType::I8 => "int8_t",
            IntType::I16 => "int16_t",
            IntType::I32 => "int32_t",
            IntType::I64 => "int64_t",
            IntType::U8 => "uint8_t",
            IntType::U16 => "uint16_t",
            IntType::U32 => "uint32_t",
            IntType::U64 => "uint64_t",
            IntType::Usize => "size_t",
        },
    }
}

// In C the array dimensions follow the name, including in a pointer to an array.
fn declaration(mut ty: &CType, name: &str, cpp: bool) -> String {
    let mut result = format!("{} {name}", base(ty, cpp));
    while let CType::Array { count, element, .. } = ty {
        write!(result, "[{count}]").unwrap();
        ty = element;
    }
    result
}

#[derive(Default)]
struct Header {
    text: String,
    emitted: BTreeSet<String>,
}

impl Header {
    fn include(&mut self, ty: &CType, cpp: bool) {
        match ty {
            CType::Record(r) => self.record(r, cpp),
            CType::Array { element, .. } => self.include(element, cpp),
            CType::Scalar(_) => {}
        }
    }

    fn record(&mut self, r: &CRecord, cpp: bool) {
        if !self.emitted.insert(r.name.clone()) {
            return;
        }
        for f in &r.fields {
            self.include(&f.ty, cpp);
        }
        let name = &r.name;
        let out = &mut self.text;
        writeln!(out, "typedef struct {name} {{").unwrap();
        for f in &r.fields {
            writeln!(out, "    {};", declaration(&f.ty, &f.name, cpp)).unwrap();
        }
        writeln!(out, "}} {name};").unwrap();
        let (check, align) = if cpp {
            ("static_assert", "alignof")
        } else {
            ("_Static_assert", "_Alignof")
        };
        writeln!(
            out,
            "{check}(sizeof({name}) == {}, \"{name} size\");",
            r.layout.size()
        )
        .unwrap();
        writeln!(
            out,
            "{check}({align}({name}) == {}, \"{name} alignment\");",
            r.layout.align()
        )
        .unwrap();
        for f in &r.fields {
            writeln!(
                out,
                "{check}(offsetof({name}, {}) == {}, \"{name}.{} offset\");",
                f.name, f.offset, f.name
            )
            .unwrap();
        }
    }
}

fn prototype(out: &mut String, symbol: &str, sig: &ForeignSignature, cpp: bool) {
    let mut declarations = Vec::new();
    for param in &sig.parameters {
        match param {
            ForeignParam::Value(t) => declarations.push(base(t, cpp).to_string()),
            ForeignParam::Borrow {
                mode,
                element,
                slice,
            } => {
                let pointer = match (mode, element) {
                    (RefMode::Shared, CType::Array { .. }) => "const (*)",
                    (RefMode::Shared, _) => "const *",
                    (_, CType::Array { .. }) => "(*)",
                    _ => "*",
                };
                declarations.push(declaration(element, pointer, cpp));
                if *slice {
                    declarations.push("size_t".into());
                }
            }
            ForeignParam::Callback { parameters, result } => {
                let mut params = vec!["void *"];
                params.extend(parameters.iter().map(|t| base(t, cpp)));
                declarations.push(format!(
                    "{} (*)({})",
                    result.as_ref().map_or("void", |ty| base(ty, cpp)),
                    params.join(", ")
                ));
                declarations.push("void *".into());
            }
        }
    }
    if declarations.is_empty() {
        declarations.push("void".into());
    }
    let result = sig.result.as_ref().map_or("void", |ty| base(ty, cpp));
    writeln!(out, "{result} {symbol}({});", declarations.join(", ")).unwrap();
}

pub(crate) fn callback_signature(
    name: &str,
    parameters: &[CType],
    result: Option<&CType>,
) -> String {
    let mut args = vec!["void *sl_context".to_string()];
    for (i, param) in parameters.iter().enumerate() {
        args.push(format!("{} v{i}", base(param, false)));
    }
    format!(
        "static {} {name}({})",
        result.map_or("void", |ty| base(ty, false)),
        args.join(", ")
    )
}

#[cfg(feature = "native")]
pub(crate) fn adapters_for(
    checked: &CheckedProgram,
    target: super::NativeTarget,
) -> Result<Option<AdapterSource>, String> {
    let adapter =
        |source: &mut String, name: &str, binding: &ForeignBinding, sig: &ForeignSignature| {
            if target != super::NativeTarget::DarwinArm64 || binding.runtime {
                return native_adapter(source, name, binding, sig);
            }
            // Keep the call and the signal stack check on the OS stack.
            // Private runtime bindings can suspend and must retain their own gates.
            native_adapter(source, &format!("{name}_call"), binding, sig);
            writeln!(source, "void {name}(void *out, void *env, void **args) {{").unwrap();
            writeln!(source, "    sl_call_foreign(out, env, args, {name}_call);").unwrap();
            source.push_str("}\n");
        };
    generate(checked, |_| true, "rt.h", adapter)
}

#[cfg(feature = "native")]
fn trampoline(source: &mut String, name: &str, parameters: &[CType], result: Option<&CType>) {
    writeln!(
        source,
        "{} {{",
        callback_signature(name, parameters, result)
    )
    .unwrap();
    source.push_str("    sl_check_signal_stack();\n");
    let args = if parameters.is_empty() {
        "NULL"
    } else {
        let addresses = (0..parameters.len())
            .map(|i| format!("&v{i}"))
            .collect::<Vec<_>>();
        writeln!(
            source,
            "    void *sl_args[] = {{ {} }};",
            addresses.join(", ")
        )
        .unwrap();
        "sl_args"
    };
    // The synchronous trampoline owns the arguments until the callback returns.
    let storage = result.map_or("uint8_t", |ty| base(ty, false));
    writeln!(source, "    {storage} sl_result = {{0}};").unwrap();
    writeln!(source, "    sl_call(&sl_result, sl_context, {args});").unwrap();
    if result.is_some() {
        source.push_str("    return sl_result;\n");
    }
    source.push_str("}\n");
}

#[cfg(feature = "native")]
fn native_adapter(
    source: &mut String,
    adapter: &str,
    binding: &ForeignBinding,
    sig: &ForeignSignature,
) {
    let symbol = &binding.symbol;
    let mut arguments = Vec::new();
    let mut prepare = String::new();
    for (i, param) in sig.parameters.iter().enumerate() {
        match param {
            ForeignParam::Value(t) => {
                // The language storage can be byte-aligned and may have a
                // different effective type. Use fixed-size bit copies so Clang
                // can load the declared C object and apply the target ABI.
                writeln!(prepare, "    {} sl_arg{i};", base(t, false)).unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_arg{i}, sl_args[{i}], sizeof sl_arg{i});"
                )
                .unwrap();
                arguments.push(format!("sl_arg{i}"));
            }
            ForeignParam::Borrow { slice: false, .. } => {
                writeln!(prepare, "    sl_ref sl_ref{i};").unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_ref{i}, sl_args[{i}], sizeof sl_ref{i});"
                )
                .unwrap();
                arguments.push(format!("sl_ref{i}.data"));
            }
            ForeignParam::Borrow { slice: true, .. } => {
                // Borrow the contiguous data for the duration of the call.
                // Supply a valid, distinct address even for empty arrays.
                writeln!(prepare, "    sl_slice sl_view{i};").unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_view{i}, sl_args[{i}], sizeof sl_view{i});"
                )
                .unwrap();
                writeln!(
                    prepare,
                    "    _Alignas(max_align_t) unsigned char sl_empty{i};"
                )
                .unwrap();
                arguments.extend([
                    format!("sl_view{i}.len ? sl_view{i}.data : &sl_empty{i}"),
                    format!("sl_view{i}.len"),
                ]);
            }
            ForeignParam::Callback { parameters, result } => {
                let name = format!("{adapter}_callback_{i}");
                trampoline(source, &name, parameters, result.as_ref());
                arguments.extend([name, format!("sl_args[{i}]")]);
            }
        }
    }
    writeln!(
        source,
        "void {adapter}(void *sl_out, void *sl_env, void **sl_args) {{"
    )
    .unwrap();
    if binding.pins_task() {
        source.push_str("    sl_scheduler_pin();\n");
    }
    source.push_str(&prepare);
    let call = format!("{symbol}({})", arguments.join(", "));
    if let Some(ret) = &sig.result {
        writeln!(source, "    {} sl_result = {call};", base(ret, false)).unwrap();
        source.push_str("    __builtin_memcpy(sl_out, &sl_result, sizeof sl_result);\n");
    } else {
        writeln!(source, "    {call};").unwrap();
        source.push_str("    *(uint8_t *)sl_out = 0;\n");
    }
    source.push_str("}\n");
}
