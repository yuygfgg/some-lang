//! Marshal the interpreter's word-and-byte protocol at the C host boundary.
//! The user-visible function and callback signatures also serve native builds.

use crate::native::ffi::{c_type, callback_signature};
use crate::types::ffi::{ForeignParam, ForeignSignature, ForeignValue};
use crate::types::{FloatType, IntTypeExt, RefMode};
use std::fmt::Write;

// The wire format carries low integer bits and exact IEEE float payloads.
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
    writeln!(
        source,
        "{} {{",
        callback_signature(name, parameters, result)
    )
    .unwrap();
    let data = if parameters.is_empty() {
        "NULL"
    } else {
        let bits = parameters
            .iter()
            .enumerate()
            .map(|(i, &param)| pack(param, &format!("v{i}")))
            .collect::<Vec<_>>();
        writeln!(
            source,
            "    const uint64_t sl_bits[] = {{ {} }};",
            bits.join(", ")
        )
        .unwrap();
        "sl_bits"
    };
    let call = format!("sl_host_callback(sl_context, {}, {data})", parameters.len());
    if let Some(ret) = result {
        writeln!(source, "    return {};", unpack(ret, &call)).unwrap();
    } else {
        writeln!(source, "    {call};").unwrap();
    }
    source.push_str("}\n");
}

pub(super) fn generate(source: &mut String, adapter: &str, symbol: &str, sig: &ForeignSignature) {
    let mut arguments = Vec::new();
    let mut prepare = String::new();
    for (i, param) in sig.parameters.iter().enumerate() {
        let arg = format!("sl_args[{i}]");
        match *param {
            ForeignParam::Value(t) => arguments.push(unpack(t, &format!("{arg}.bits"))),
            ForeignParam::Bytes(mode) => {
                // The transport already owns a contiguous copy of this view.
                arguments.extend([format!("{arg}.bytes"), format!("{arg}.size")]);
                if mode == RefMode::Exclusive {
                    writeln!(prepare, "    {arg}.written = 1;").unwrap();
                }
            }
            ForeignParam::Callback {
                ref parameters,
                result,
            } => {
                let name = format!("{adapter}_callback_{i}");
                trampoline(source, &name, parameters, result);
                arguments.extend([name, format!("&{arg}")]);
            }
        }
    }
    writeln!(source, "static uint64_t {adapter}(sl_host_arg *sl_args) {{").unwrap();
    source.push_str(&prepare);
    let call = format!("{symbol}({})", arguments.join(", "));
    if let Some(ret) = sig.result {
        writeln!(source, "    {} sl_result = {call};", c_type(Some(ret))).unwrap();
        writeln!(source, "    return {};", pack(ret, "sl_result")).unwrap();
    } else {
        writeln!(source, "    {call};\n    return 0;").unwrap();
    }
    source.push_str("}\n");
}
