//! Generate adapters between the native cell ABI and the C binding ABI.

use crate::driver::CheckedProgram;
use crate::frontend::ast::ForeignBinding;
use crate::ids::BodyId;
use crate::types::ffi::{ForeignParam, ForeignSignature, ForeignValue};
use crate::types::{FloatType, IntType, IntTypeExt, RefMode};
use std::fmt::Write;

pub(crate) struct AdapterSource {
    pub(crate) header: String,
    pub(crate) source: String,
}

pub(crate) fn adapter_name(body: BodyId) -> String {
    format!("sl_ffi_adapter_{}", body.index())
}

pub(crate) fn adapters_for(
    checked: &CheckedProgram,
    reachable: impl Fn(BodyId) -> bool,
) -> Result<Option<AdapterSource>, String> {
    let program = &checked.program;
    let mut header = String::from("#pragma once\n#include <stdint.h>\n#include <stddef.h>\n");
    let mut source =
        String::from("#include \"some_lang_ffi.h\"\n#include \"rt.h\"\n#include <stdlib.h>\n");
    let mut empty = true;
    for (body, binding, def) in program.foreign_functions() {
        let sig = ForeignSignature::from_value(&program.types, &program.definitions, def)?;
        let mut discarded = String::new();
        let output = if reachable(body) {
            &mut source
        } else {
            &mut discarded
        };
        generate(&mut header, output, &adapter_name(body), binding, &sig);
        empty = false;
    }
    Ok((!empty).then_some(AdapterSource { header, source }))
}

fn c_type(value: Option<ForeignValue>) -> &'static str {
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

// Native cells retain the low N bits of each integer and the IEEE bits of floats.
fn pack(value: ForeignValue, expression: &str) -> String {
    match value {
        ForeignValue::Float(FloatType::F32) => {
            format!("__builtin_bit_cast(uint32_t, {expression})")
        }
        ForeignValue::Float(FloatType::F64) => {
            format!("__builtin_bit_cast(uint64_t, {expression})")
        }
        ForeignValue::Handle => format!("(uintptr_t)({expression})"),
        ForeignValue::Integer(i) => format!("(uint{}_t)({expression})", i.width()),
        ForeignValue::Bool => format!("(uint64_t)({expression})"),
    }
}

fn unpack(value: ForeignValue, expression: &str) -> String {
    match value {
        ForeignValue::Float(FloatType::F32) => {
            format!("__builtin_bit_cast(float, (uint32_t)({expression}))")
        }
        ForeignValue::Float(FloatType::F64) => {
            format!("__builtin_bit_cast(double, (uint64_t)({expression}))")
        }
        ForeignValue::Handle => format!("(void *)(uintptr_t)({expression})"),
        _ => format!("({})({expression})", c_type(Some(value))),
    }
}

fn trampoline(
    source: &mut String,
    name: &str,
    parameters: &[ForeignValue],
    result: Option<ForeignValue>,
) {
    let mut args = vec!["void *sl_context".to_string()];
    let mut bits = Vec::new();
    for (i, &param) in parameters.iter().enumerate() {
        args.push(format!("{} v{i}", c_type(Some(param))));
        bits.push(pack(param, &format!("v{i}")));
    }
    writeln!(
        source,
        "static {} {name}({}) {{",
        c_type(result),
        args.join(", ")
    )
    .unwrap();
    let data = if bits.is_empty() {
        "NULL"
    } else {
        writeln!(
            source,
            "    const uint64_t sl_bits[] = {{ {} }};",
            bits.join(", ")
        )
        .unwrap();
        "sl_bits"
    };
    let call = format!(
        "rt_ffi_callback(sl_context, {}, {data}, {})",
        parameters.len(),
        u8::from(result.is_some())
    );
    if let Some(ret) = result {
        writeln!(source, "    return {};", unpack(ret, &call)).unwrap();
    } else {
        writeln!(source, "    {call};").unwrap();
    }
    source.push_str("}\n");
}

fn generate(
    header: &mut String,
    source: &mut String,
    adapter: &str,
    binding: &ForeignBinding,
    sig: &ForeignSignature,
) {
    let mut declarations = Vec::new();
    let mut arguments = Vec::new();
    let mut prepare = String::new();
    let mut release = String::new();
    for (i, param) in sig.parameters.iter().enumerate() {
        let cell = format!("sl_args[{i}]");
        match *param {
            ForeignParam::Value(t) => {
                declarations.push(c_type(Some(t)).to_string());
                arguments.push(unpack(t, &format!("rt_bits({cell})")));
            }
            ForeignParam::Bytes(mode) => {
                let pointer = if mode == RefMode::Exclusive {
                    "uint8_t *"
                } else {
                    "const uint8_t *"
                };
                declarations.extend([pointer.to_string(), "size_t".into()]);
                writeln!(prepare, "    size_t sl_len{i};\n    uint8_t *sl_bytes{i} = rt_ffi_read_bytes({cell}, &sl_len{i});").unwrap();
                arguments.extend([format!("sl_bytes{i}"), format!("sl_len{i}")]);
                if mode == RefMode::Exclusive {
                    writeln!(release, "    rt_ffi_write_bytes({cell}, sl_bytes{i});").unwrap();
                }
                writeln!(release, "    free(sl_bytes{i});").unwrap();
            }
            ForeignParam::Callback {
                ref parameters,
                result,
            } => {
                let name = format!("{adapter}_callback_{i}");
                trampoline(source, &name, parameters, result);
                let mut params = vec!["void *"];
                params.extend(parameters.iter().map(|&t| c_type(Some(t))));
                declarations.push(format!("{} (*)({})", c_type(result), params.join(", ")));
                declarations.push("void *".into());
                arguments.extend([name, cell]);
            }
        }
    }
    if declarations.is_empty() {
        declarations.push("void".into());
    }
    let symbol = &binding.symbol;
    let prototypes = if binding.runtime {
        &mut *source
    } else {
        header
    };
    writeln!(
        prototypes,
        "{} {symbol}({});",
        c_type(sig.result),
        declarations.join(", ")
    )
    .unwrap();
    writeln!(
        source,
        "void {adapter}(rt_cell *sl_out, rt_cell *sl_env, rt_cell **sl_args) {{"
    )
    .unwrap();
    source.push_str(&prepare);
    let call = format!("{symbol}({})", arguments.join(", "));
    let result = if let Some(ret) = sig.result {
        writeln!(source, "    {} sl_returned = {call};", c_type(Some(ret))).unwrap();
        pack(ret, "sl_returned")
    } else {
        writeln!(source, "    {call};").unwrap();
        "0".into()
    };
    source.push_str(&release);
    if !sig.parameters.is_empty() {
        writeln!(source, "    rt_cleanup({}, sl_args);", sig.parameters.len()).unwrap();
    }
    writeln!(source, "    rt_scalar(sl_out, {result});\n}}").unwrap();
}
