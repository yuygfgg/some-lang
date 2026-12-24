//! Translate between object representations on the host pipe and typed C
//! calls. Clang lowers both the calls and the callback entry points.

use crate::native::ffi::{base, callback_signature};
use crate::types::ffi::{CType, ForeignParam, ForeignSignature};
use crate::types::RefMode;
use std::fmt::Write;

fn trampoline(source: &mut String, name: &str, parameters: &[CType], result: Option<&CType>) {
    writeln!(
        source,
        "{} {{",
        callback_signature(name, parameters, result)
    )
    .unwrap();
    let data = if parameters.is_empty() {
        "NULL"
    } else {
        source.push_str("    const sl_host_arg sl_values[] = {\n");
        for i in 0..parameters.len() {
            writeln!(source, "        {{ .bytes = &v{i}, .size = sizeof v{i} }},").unwrap();
        }
        source.push_str("    };\n");
        "sl_values"
    };
    let call = format!("sl_host_callback(sl_context, {}, {data}", parameters.len());
    if let Some(ret) = result {
        writeln!(source, "    {} sl_result;", base(ret, false)).unwrap();
        writeln!(source, "    {call}, &sl_result, sizeof sl_result);").unwrap();
        source.push_str("    return sl_result;\n");
    } else {
        writeln!(source, "    {call}, NULL, 0);").unwrap();
    }
    source.push_str("}\n");
}

pub(super) fn generate(source: &mut String, adapter: &str, symbol: &str, sig: &ForeignSignature) {
    let mut arguments = Vec::new();
    let mut prepare = String::new();
    for (i, param) in sig.parameters.iter().enumerate() {
        let arg = format!("sl_args[{i}]");
        match param {
            ForeignParam::Value(t) => {
                writeln!(prepare, "    {} sl_arg{i};", base(t, false)).unwrap();
                writeln!(
                    prepare,
                    "    __builtin_memcpy(&sl_arg{i}, {arg}.bytes, sizeof sl_arg{i});"
                )
                .unwrap();
                arguments.push(format!("sl_arg{i}"));
            }
            ForeignParam::Borrow {
                mode,
                element,
                slice,
            } => {
                arguments.push(format!("{arg}.bytes"));
                if *slice {
                    arguments.push(format!("{arg}.size / {}", element.layout().size()));
                }
                if *mode == RefMode::Exclusive {
                    writeln!(prepare, "    {arg}.written = 1;").unwrap();
                }
            }
            ForeignParam::Callback { parameters, result } => {
                let name = format!("{adapter}_callback_{i}");
                trampoline(source, &name, parameters, result.as_ref());
                arguments.extend([name, format!("&{arg}")]);
            }
        }
    }
    writeln!(
        source,
        "static void {adapter}(sl_host_arg *sl_args, sl_host_arg *out) {{"
    )
    .unwrap();
    source.push_str(&prepare);
    let call = format!("{symbol}({})", arguments.join(", "));
    if let Some(ret) = &sig.result {
        writeln!(source, "    {} sl_result = {call};", base(ret, false)).unwrap();
        source.push_str("    sl_host_result(out, &sl_result, sizeof sl_result);\n");
    } else {
        writeln!(source, "    {call};").unwrap();
    }
    source.push_str("}\n");
}
