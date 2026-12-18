//! C prototypes are shared by both backends. Native adapters marshal typed
//! storage directly. The interpreter supplies its own wire-format adapters.

use crate::driver::CheckedProgram;
use crate::frontend::ast::ForeignBinding;
use crate::ids::BodyId;
use crate::types::ffi::{ForeignParam, ForeignSignature, ForeignValue};
use crate::types::{FloatType, IntType, RefMode};
use std::collections::BTreeMap;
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
    let mut cpp = BTreeMap::<usize, String>::new();
    let mut source = format!("#include \"some_lang_ffi.h\"\n#include \"{private_header}\"\n");
    let mut empty = true;
    for (body, binding, def) in program.foreign_functions() {
        let sig = ForeignSignature::from_value(&program.types, &program.definitions, def)?;
        let enabled = reachable(body);
        if !binding.runtime {
            // Check unreachable bindings too. C adapters need all public
            // declarations. Other packages can use C names reserved by C++.
            prototype(&mut header, &binding.symbol, &sig, c_type);
            if let Some(&package) = program.package_inputs.ffi_packages.get(&def.span.file) {
                prototype(
                    cpp.entry(package).or_default(),
                    &binding.symbol,
                    &sig,
                    cpp_type,
                );
            }
        } else if enabled {
            prototype(&mut source, &binding.symbol, &sig, c_type);
        }
        if enabled {
            adapter(&mut source, &adapter_name(body), binding, &sig);
        }
        empty = false;
    }
    header.push_str("#else\nextern \"C\" {\n");
    for (package, declarations) in cpp {
        writeln!(header, "#ifdef SOME_LANG_FFI_PACKAGE_{package}").unwrap();
        writeln!(header, "#undef SOME_LANG_FFI_PACKAGE_{package}").unwrap();
        header.push_str(&declarations);
        header.push_str("#endif\n");
    }
    header.push_str("}\n#endif\n");
    Ok((!empty).then_some(AdapterSource { header, source }))
}

pub(crate) fn c_type(value: Option<ForeignValue>) -> &'static str {
    match value {
        None => "void",
        Some(ForeignValue::Bool) => "_Bool",
        Some(ForeignValue::Handle) => "void *",
        Some(ForeignValue::Float(FloatType::F32)) => "float",
        Some(ForeignValue::Float(FloatType::F64)) => "double",
        Some(ForeignValue::Integer(i)) => match i {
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

fn cpp_type(value: Option<ForeignValue>) -> &'static str {
    match value {
        Some(ForeignValue::Bool) => "bool",
        _ => c_type(value),
    }
}

fn prototype(
    out: &mut String,
    symbol: &str,
    sig: &ForeignSignature,
    type_name: fn(Option<ForeignValue>) -> &'static str,
) {
    let mut declarations = Vec::new();
    for param in &sig.parameters {
        match param {
            ForeignParam::Value(t) => declarations.push(type_name(Some(*t)).to_string()),
            ForeignParam::Bytes(mode) => {
                let pointer = if *mode == RefMode::Exclusive {
                    "uint8_t *"
                } else {
                    "const uint8_t *"
                };
                declarations.extend([pointer.to_string(), "size_t".into()]);
            }
            ForeignParam::Callback { parameters, result } => {
                let mut params = vec!["void *"];
                params.extend(parameters.iter().map(|&t| type_name(Some(t))));
                declarations.push(format!("{} (*)({})", type_name(*result), params.join(", ")));
                declarations.push("void *".into());
            }
        }
    }
    if declarations.is_empty() {
        declarations.push("void".into());
    }
    writeln!(
        out,
        "{} {symbol}({});",
        type_name(sig.result),
        declarations.join(", ")
    )
    .unwrap();
}

pub(crate) fn callback_signature(
    name: &str,
    parameters: &[ForeignValue],
    result: Option<ForeignValue>,
) -> String {
    let mut args = vec!["void *sl_context".to_string()];
    for (i, &param) in parameters.iter().enumerate() {
        args.push(format!("{} v{i}", c_type(Some(param))));
    }
    format!("static {} {name}({})", c_type(result), args.join(", "))
}

#[cfg(feature = "native")]
pub(crate) fn adapters_for(
    checked: &CheckedProgram,
    reachable: impl Fn(BodyId) -> bool,
) -> Result<Option<AdapterSource>, String> {
    generate(checked, reachable, "rt.h", native_adapter)
}

#[cfg(feature = "native")]
fn trampoline(
    source: &mut String,
    name: &str,
    parameters: &[ForeignValue],
    result: Option<ForeignValue>,
) {
    writeln!(
        source,
        "{} {{",
        callback_signature(name, parameters, result)
    )
    .unwrap();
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
    let storage = if result.is_some() {
        c_type(result)
    } else {
        "uint8_t"
    };
    writeln!(source, "    {storage} sl_result = 0;").unwrap();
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
                // can generate the exact scalar load and apply the C ABI.
                writeln!(prepare, "    {} sl_arg{i};", c_type(Some(*t))).unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_arg{i}, sl_args[{i}], sizeof sl_arg{i});"
                )
                .unwrap();
                arguments.push(format!("sl_arg{i}"));
            }
            ForeignParam::Bytes(_) => {
                // Borrow the contiguous data for the duration of the call.
                // Supply a valid, distinct address even for empty arrays.
                writeln!(prepare, "    sl_slice sl_view{i};").unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_view{i}, sl_args[{i}], sizeof sl_view{i});"
                )
                .unwrap();
                writeln!(prepare, "    uint8_t sl_empty{i} = 0;").unwrap();
                arguments.extend([
                    format!("sl_view{i}.len ? sl_view{i}.data : &sl_empty{i}"),
                    format!("sl_view{i}.len"),
                ]);
            }
            ForeignParam::Callback { parameters, result } => {
                let name = format!("{adapter}_callback_{i}");
                trampoline(source, &name, parameters, *result);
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
    if let Some(ret) = sig.result {
        writeln!(source, "    {} sl_result = {call};", c_type(Some(ret))).unwrap();
        source.push_str("    __builtin_memcpy(sl_out, &sl_result, sizeof sl_result);\n");
    } else {
        writeln!(source, "    {call};").unwrap();
        source.push_str("    *(uint8_t *)sl_out = 0;\n");
    }
    source.push_str("}\n");
}
