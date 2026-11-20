use std::ffi::{CStr, CString};
use std::path::Path;
use std::ptr::null_mut;
use std::sync::OnceLock;

use llvm_sys::analysis::{LLVMVerifierFailureAction, LLVMVerifyModule};
use llvm_sys::core::*;
use llvm_sys::error::*;
use llvm_sys::prelude::*;
use llvm_sys::target::*;
use llvm_sys::target_machine::*;
use llvm_sys::transforms::pass_builder::*;

use super::{debug::DebugInfo, emit, BuildOptions};
use crate::driver::CheckedProgram;

struct Module {
    context: LLVMContextRef,
    module: LLVMModuleRef,
    target: LLVMTargetMachineRef,
}

impl Drop for Module {
    fn drop(&mut self) {
        unsafe {
            LLVMDisposeModule(self.module);
            LLVMContextDispose(self.context);
            LLVMDisposeTargetMachine(self.target);
        }
    }
}

unsafe fn message(raw: *mut std::ffi::c_char) -> String {
    if raw.is_null() {
        return "LLVM provided no diagnostic".into();
    }
    let text = CStr::from_ptr(raw).to_string_lossy().into_owned();
    LLVMDisposeMessage(raw);
    text
}

impl Module {
    unsafe fn new(optimized: bool) -> Result<Self, String> {
        static INITIALIZED: OnceLock<bool> = OnceLock::new();
        if !*INITIALIZED.get_or_init(|| {
            LLVM_InitializeNativeTarget() == 0 && LLVM_InitializeNativeAsmPrinter() == 0
        }) {
            return Err("LLVM cannot initialize the host target".into());
        }
        let triple = LLVMGetDefaultTargetTriple();
        let mut target = null_mut();
        let mut err = null_mut();
        if LLVMGetTargetFromTriple(triple, &mut target, &mut err) != 0 {
            LLVMDisposeMessage(triple);
            return Err(message(err));
        }
        let level = if optimized {
            LLVMCodeGenOptLevel::LLVMCodeGenLevelDefault
        } else {
            LLVMCodeGenOptLevel::LLVMCodeGenLevelNone
        };
        let machine = LLVMCreateTargetMachine(
            target,
            triple,
            c"generic".as_ptr(),
            c"".as_ptr(),
            level,
            LLVMRelocMode::LLVMRelocPIC,
            LLVMCodeModel::LLVMCodeModelDefault,
        );
        if machine.is_null() {
            LLVMDisposeMessage(triple);
            return Err("LLVM cannot create a host target machine".into());
        }
        let context = LLVMContextCreate();
        let module = LLVMModuleCreateWithNameInContext(c"some-lang".as_ptr(), context);
        LLVMSetTarget(module, triple);
        LLVMDisposeMessage(triple);
        let layout = LLVMCreateTargetDataLayout(machine);
        LLVMSetModuleDataLayout(module, layout);
        LLVMDisposeTargetData(layout);
        Ok(Self {
            context,
            module,
            target: machine,
        })
    }

    unsafe fn verify(&self) -> Result<(), String> {
        let mut err = null_mut();
        if LLVMVerifyModule(
            self.module,
            LLVMVerifierFailureAction::LLVMReturnStatusAction,
            &mut err,
        ) != 0
        {
            return Err(format!("LLVM verification failed: {}", message(err)));
        }
        LLVMDisposeMessage(err);
        Ok(())
    }
}

pub(super) fn write(
    checked: &CheckedProgram,
    options: BuildOptions,
    output: &Path,
) -> Result<(), String> {
    let filename =
        CString::new(output.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    unsafe {
        let m = Module::new(options.optimize)?;
        let mut debug = DebugInfo::new(m.module, checked, options.debug, options.optimize);
        emit::emit(checked, m.module, &mut debug)?;
        drop(debug);
        m.verify()?;
        if options.optimize {
            let passes = LLVMCreatePassBuilderOptions();
            let err = LLVMRunPasses(m.module, c"default<O2>".as_ptr(), m.target, passes);
            LLVMDisposePassBuilderOptions(passes);
            if !err.is_null() {
                let raw = LLVMGetErrorMessage(err);
                let text = CStr::from_ptr(raw).to_string_lossy().into_owned();
                LLVMDisposeErrorMessage(raw);
                return Err(text);
            }
            m.verify()?;
        }
        let mut err = null_mut();
        let failed = if options.emit_llvm {
            LLVMPrintModuleToFile(m.module, filename.as_ptr(), &mut err)
        } else {
            LLVMTargetMachineEmitToFile(
                m.target,
                m.module,
                filename.as_ptr(),
                LLVMCodeGenFileType::LLVMObjectFile,
                &mut err,
            )
        };
        if failed != 0 {
            return Err(message(err));
        }
        Ok(())
    }
}
