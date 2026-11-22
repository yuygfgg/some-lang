//! Darwin stack gates use the frame report from the same llc invocation that
//! writes the object. References to code (including pointers in C vtables)
//! name a gate. Only its assembly veneer can name the implementation.
use super::{run_tool, target::runtime_file, BuildOptions, DarwinTarget};
use llvm_sys::{
    bit_writer::LLVMWriteBitcodeToFile, core::*, prelude::*, LLVMLinkage, LLVMVisibility,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::CString;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Gate {
    symbol: String,
    target: String,
    // Present for definitions in this module. Include the original name in
    // diagnostics even after giving the implementation its private symbol.
    definition: Option<String>,
    worker: bool,
}

unsafe fn name(value: LLVMValueRef) -> Result<String, String> {
    let mut len = 0;
    let raw = LLVMGetValueName2(value, &mut len);
    std::str::from_utf8(std::slice::from_raw_parts(raw.cast(), len))
        .map(str::to_owned)
        .map_err(|e| e.to_string())
}

fn macho(name: &str) -> Result<String, String> {
    let symbol = name
        .strip_prefix('\u{1}')
        .map(str::to_owned)
        .unwrap_or_else(|| format!("_{name}"));
    if symbol.is_empty()
        || !symbol
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.$".contains(&b))
    {
        return Err(format!("unsupported Darwin symbol '{symbol}'"));
    }
    Ok(symbol)
}

unsafe fn split_entries(module: LLVMModuleRef) -> Result<Vec<Gate>, String> {
    let mut functions = Vec::new();
    let mut f = LLVMGetFirstFunction(module);
    while !f.is_null() {
        if LLVMGetIntrinsicID(f) == 0 && !LLVMGetFirstUse(f).is_null() {
            functions.push(f);
        }
        f = LLVMGetNextFunction(f);
    }
    let mut gates = Vec::new();
    for f in functions {
        let original = name(f)?;
        if matches!(
            original.as_str(),
            "sl_on_worker_stack" | "sl_call_on_stacklet" | "sl_stack_suspend" | "sl_run_root"
        ) {
            continue;
        }
        let index = gates.len();
        let symbol = format!("sl_gate_{index}");
        let defined = LLVMIsDeclaration(f) == 0;
        let target = if defined {
            let implementation = format!("sl_impl_{index}");
            LLVMSetValueName2(f, implementation.as_ptr().cast(), implementation.len());
            LLVMSetLinkage(f, LLVMLinkage::LLVMExternalLinkage);
            LLVMSetVisibility(f, LLVMVisibility::LLVMHiddenVisibility);
            macho(&name(f)?)?
        } else {
            macho(&original)?
        };
        let gate = LLVMAddFunction(
            module,
            CString::new(symbol).unwrap().as_ptr(),
            LLVMGlobalGetValueType(f),
        );
        LLVMReplaceAllUsesWith(f, gate);
        // The ABI pass gives calls with stack arguments a register-only host
        // thunk. Scalar bodies have a closed synchronous call graph.
        gates.push(Gate {
            symbol: macho(&name(gate)?)?,
            target,
            worker: !defined || super::stack_abi::host_only(&original),
            definition: defined.then_some(original),
        });
    }
    Ok(gates)
}

fn frame_sizes(report: &str) -> Result<BTreeMap<String, (usize, &str)>, String> {
    let mut frames = BTreeMap::new();
    for line in report.lines() {
        let mut fields = line.rsplitn(3, '\t');
        let (Some(kind), Some(size), Some(loc)) = (fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid LLVM stack usage record '{line}'"));
        };
        let symbol = loc.rsplit(':').next().unwrap();
        let size = size
            .parse()
            .map_err(|_| format!("invalid frame size for '{symbol}'"))?;
        if frames.insert(macho(symbol)?, (size, kind)).is_some() {
            return Err(format!("ambiguous LLVM frame for '{symbol}'"));
        }
    }
    Ok(frames)
}

// Instruction selection can lower LLVM intrinsics to calls to libc, even
// after every call in the IR has been routed through a gate. Inspect the
// relocatable object before linking. Reject unknown machine runtime calls.
unsafe fn machine_imports(
    module: LLVMModuleRef,
    object: &Path,
    gates: &mut Vec<Gate>,
) -> Result<(), String> {
    let bin = Path::new(env!("SOME_LANG_LLC")).parent().unwrap();
    let symbols = Command::new(bin.join("llvm-nm"))
        .args(["-ju"])
        .arg(object)
        .output()
        .map_err(|e| e.to_string())?;
    if !symbols.status.success() {
        return Err(String::from_utf8_lossy(&symbols.stderr).into());
    }
    let mut known: BTreeSet<String> = gates.iter().map(|g| g.symbol.clone()).collect();
    known.extend(
        [
            "_sl_on_worker_stack",
            "_sl_call_on_stacklet",
            "_sl_stack_suspend",
            "_sl_run_root",
            "___stack_chk_guard",
        ]
        .map(str::to_owned),
    );
    let mut data = LLVMGetFirstGlobal(module);
    while !data.is_null() {
        if LLVMIsDeclaration(data) != 0 {
            known.insert(macho(&name(data)?)?);
        }
        data = LLVMGetNextGlobal(data);
    }
    let mut rename = Command::new(bin.join("llvm-objcopy"));
    let mut changed = false;
    for symbol in String::from_utf8_lossy(&symbols.stdout).lines() {
        if known.contains(symbol) {
            continue;
        }
        match symbol {
            "_memcpy" | "_bzero" | "_memset" | "_memmove" | "_memcmp" | "___fixsfti"
            | "___fixdfti" | "___floattidf" | "___floattisf" | "___divti3" | "___udivti3"
            | "___modti3" | "___umodti3" | "___stack_chk_fail" => {}
            _ => {
                return Err(format!(
                    "unverified machine runtime call '{symbol}' on a task stack"
                ))
            }
        }
        let gate = format!("_sl_libcall{}", gates.len());
        rename.arg("--redefine-sym").arg(format!("{symbol}={gate}"));
        gates.push(Gate {
            symbol: gate,
            target: symbol.into(),
            definition: None,
            worker: true,
        });
        changed = true;
    }
    if changed {
        run_tool(rename.arg(object), "protect machine runtime calls")?;
    }
    Ok(())
}

pub(super) unsafe fn write(
    module: LLVMModuleRef,
    target: DarwinTarget,
    options: BuildOptions,
    output: &Path,
) -> Result<Vec<PathBuf>, String> {
    let mut gates = split_entries(module)?;
    let input = output.with_extension("bc");
    let path = CString::new(input.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    if LLVMWriteBitcodeToFile(module, path.as_ptr()) != 0 {
        return Err("cannot write stacklet bitcode".into());
    }
    let usage = output.with_extension("su");
    let mut report_flag = std::ffi::OsString::from("-stack-usage-file=");
    report_flag.push(&usage);
    run_tool(
        Command::new(env!("SOME_LANG_LLC"))
            .args([
                if options.optimize { "-O2" } else { "-O0" },
                "-filetype=obj",
                "-relocation-model=pic",
                "-enable-machine-outliner=never",
                "-disable-tail-calls",
            ])
            .arg(report_flag)
            .arg(input)
            .arg("-o")
            .arg(output),
        "emit Darwin machine frames",
    )?;
    let report = fs::read_to_string(usage).map_err(|e| e.to_string())?;
    let mut frames = frame_sizes(&report)?;
    frames.remove("_main");
    machine_imports(module, output, &mut gates)?;
    let mut asm = String::from(".text\n.p2align 2\n");
    for gate in gates {
        let frame = if let Some(name) = gate.definition.as_ref() {
            Some(
                frames
                    .remove(&gate.target)
                    .ok_or_else(|| format!("missing LLVM stack usage for '{name}'"))?,
            )
        } else {
            None
        };
        let size = match frame.filter(|_| !gate.worker) {
            Some((size, "static")) => size as u64,
            Some((_, kind)) => {
                return Err(format!(
                    "unsupported {kind} task stack frame in '{}'",
                    gate.definition.unwrap()
                ))
            }
            None => u64::MAX,
        };
        writeln!(asm, ".private_extern {0}\n{0}:", gate.symbol).unwrap();
        match target {
            DarwinTarget::X86_64 => writeln!(
                asm,
                " movq {}@GOTPCREL(%rip), %r11\n movabsq ${size}, %r10\n jmp _sl_stack_gate",
                gate.target
            )
            .unwrap(),
            DarwinTarget::Arm64 => {
                writeln!(
                    asm,
                    " adrp x16, {0}@GOTPAGE\n ldr x16, [x16, {0}@GOTPAGEOFF]",
                    gate.target
                )
                .unwrap();
                if size == u64::MAX {
                    asm.push_str(" mov x17, #-1\n");
                } else {
                    writeln!(asm, " movz x17, #{}", size & 65535).unwrap();
                    for shift in [16, 32, 48] {
                        let part = (size >> shift) & 65535;
                        if part != 0 {
                            writeln!(asm, " movk x17, #{part}, lsl #{shift}").unwrap();
                        }
                    }
                }
                asm.push_str(" b _sl_stack_gate\n");
            }
        }
    }
    if let Some(extra) = frames.keys().next() {
        return Err(format!(
            "machine function '{extra}' has no verified stack entry"
        ));
    }
    let source = output.with_extension("gates.s");
    let gates_object = output.with_extension("gates.o");
    fs::write(&source, asm).map_err(|e| e.to_string())?;
    run_tool(
        Command::new(env!("SOME_LANG_BITCODE_CLANG"))
            .args(["-target", target.triple(), "-c"])
            .arg(source)
            .arg("-o")
            .arg(&gates_object),
        "assemble Darwin frame gates",
    )?;
    let mut objects = vec![gates_object];
    for (name, bytes) in [
        ("scheduler.o", runtime_file!(target, "scheduler.o")),
        ("io.o", runtime_file!(target, "io.o")),
        ("io_darwin.o", runtime_file!(target, "io_darwin.o")),
        ("stacklet.o", runtime_file!(target, "stacklet.o")),
        ("stack_entry.o", runtime_file!(target, "stack_entry.o")),
    ] {
        let object = output.with_file_name(name);
        fs::write(&object, bytes).map_err(|e| e.to_string())?;
        objects.push(object);
    }
    Ok(objects)
}
