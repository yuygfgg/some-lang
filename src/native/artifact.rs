use std::ffi::{CStr, CString};
use std::path::{Path, PathBuf};
use std::ptr::null_mut;
use std::sync::OnceLock;

use llvm_sys::analysis::{LLVMVerifierFailureAction, LLVMVerifyModule};
use llvm_sys::bit_reader::LLVMParseBitcodeInContext2;
use llvm_sys::core::*;
use llvm_sys::debuginfo::LLVMGetSubprogram;
use llvm_sys::error::*;
use llvm_sys::linker::LLVMLinkModules2;
use llvm_sys::prelude::*;
use llvm_sys::target::*;
use llvm_sys::target_machine::*;
use llvm_sys::transforms::pass_builder::*;
use llvm_sys::LLVMLinkage;

use super::{debug::DebugInfo, emit, target::runtime_file, BuildOptions, NativeTarget};
use crate::driver::{AssertionSites, CheckedProgram};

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
            if !self.target.is_null() {
                LLVMDisposeTargetMachine(self.target);
            }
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
    unsafe fn link_runtime(
        &self,
        target: NativeTarget,
        adapters: Option<&[u8]>,
    ) -> Result<(), String> {
        let runtime: &[(&CStr, &[u8])] = &[
            (c"rt", runtime_file!(target, "rt.bc")),
            (c"io_wait", runtime_file!(target, "io_wait.bc")),
            (c"calls", runtime_file!(target, "calls.bc")),
            (c"numeric", runtime_file!(target, "numeric.bc")),
        ];
        let modules = runtime
            .iter()
            .copied()
            .chain(adapters.map(|bytes| (c"ffi", bytes)));
        for (index, (name, bytes)) in modules.enumerate() {
            let buffer = LLVMCreateMemoryBufferWithMemoryRange(
                bytes.as_ptr().cast(),
                bytes.len(),
                name.as_ptr(),
                0,
            );
            let mut lib = null_mut();
            let failed = LLVMParseBitcodeInContext2(self.context, buffer, &mut lib);
            LLVMDisposeMemoryBuffer(buffer);
            if failed != 0 {
                return Err(format!("cannot read {:?} runtime bitcode", name));
            }
            // Clang's target triple includes the deployment version and its
            // data layout is the ABI of the C values in the generated module.
            if index == 0 {
                LLVMSetTarget(self.module, LLVMGetTarget(lib));
                LLVMSetDataLayout(self.module, LLVMGetDataLayoutStr(lib));
            }
            if LLVMLinkModules2(self.module, lib) != 0 {
                return Err(format!("cannot link {:?} runtime bitcode", name));
            }
        }
        let mut function = LLVMGetFirstFunction(self.module);
        while !function.is_null() {
            if LLVMIsDeclaration(function) == 0 {
                LLVMSetLinkage(function, LLVMLinkage::LLVMInternalLinkage);
            }
            function = LLVMGetNextFunction(function);
        }
        Ok(())
    }

    unsafe fn run_passes(&self, pipeline: &CStr) -> Result<(), String> {
        let passes = LLVMCreatePassBuilderOptions();
        let err = LLVMRunPasses(self.module, pipeline.as_ptr(), self.target, passes);
        LLVMDisposePassBuilderOptions(passes);
        if !err.is_null() {
            let raw = LLVMGetErrorMessage(err);
            let text = CStr::from_ptr(raw).to_string_lossy().into_owned();
            LLVMDisposeErrorMessage(raw);
            return Err(text);
        }
        Ok(())
    }

    unsafe fn new(
        target: NativeTarget,
        optimized: bool,
        adapters: Option<&[u8]>,
    ) -> Result<Self, String> {
        static INITIALIZED: OnceLock<()> = OnceLock::new();
        INITIALIZED.get_or_init(|| {
            #[cfg(target_os = "macos")]
            {
                LLVMInitializeAArch64TargetInfo();
                LLVMInitializeAArch64Target();
                LLVMInitializeAArch64TargetMC();
                LLVMInitializeAArch64AsmPrinter();
            }
            LLVMInitializeX86TargetInfo();
            LLVMInitializeX86Target();
            LLVMInitializeX86TargetMC();
            LLVMInitializeX86AsmPrinter();
        });
        let context = LLVMContextCreate();
        let mut result = Self {
            context,
            module: LLVMModuleCreateWithNameInContext(c"some-lang".as_ptr(), context),
            target: null_mut(),
        };
        result.link_runtime(target, adapters)?;
        let triple = LLVMGetTarget(result.module);
        let mut backend = null_mut();
        let mut err = null_mut();
        if LLVMGetTargetFromTriple(triple, &mut backend, &mut err) != 0 {
            return Err(message(err));
        }
        let level = if optimized {
            LLVMCodeGenOptLevel::LLVMCodeGenLevelDefault
        } else {
            LLVMCodeGenOptLevel::LLVMCodeGenLevelNone
        };
        result.target = LLVMCreateTargetMachine(
            backend,
            triple,
            c"generic".as_ptr(),
            c"".as_ptr(),
            level,
            LLVMRelocMode::LLVMRelocPIC,
            LLVMCodeModel::LLVMCodeModelDefault,
        );
        if result.target.is_null() {
            return Err(format!(
                "LLVM cannot create a target machine for {}",
                target.triple()
            ));
        }
        Ok(result)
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

    unsafe fn prepare_backtrace(&self, target: NativeTarget) {
        let key = c"uwtable";
        let kind = LLVMGetEnumAttributeKindForName(key.as_ptr(), key.to_bytes().len());
        let sync = LLVMCreateEnumAttribute(self.context, kind, 1);
        let index = llvm_sys::LLVMAttributeFunctionIndex;
        let mut f = LLVMGetFirstFunction(self.module);
        while !f.is_null() {
            if LLVMIsDeclaration(f) == 0 {
                // Demand a frame rule at each call, including calls in generated ABI thunks.
                if LLVMGetEnumAttributeAtIndex(f, index, kind).is_null() {
                    LLVMAddAttributeAtIndex(f, index, sync);
                }
                // ELF relocatable sections each start at zero. Keep source frames
                // in the single .text address space consumed by the trace builder,
                // even when LLVM would place a cold function in .text.unlikely.
                if target == NativeTarget::LinuxX86_64 && !LLVMGetSubprogram(f).is_null() {
                    LLVMSetSection(f, c".text".as_ptr());
                }
            }
            f = LLVMGetNextFunction(f);
        }
    }
}

pub(super) fn write(
    checked: &CheckedProgram,
    target: NativeTarget,
    options: BuildOptions,
    output: &Path,
    adapters: Option<&[u8]>,
) -> Result<Option<PathBuf>, String> {
    let filename =
        CString::new(output.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    unsafe {
        let m = Module::new(target, options.optimize, adapters)?;
        let mut debug = DebugInfo::new(
            m.module,
            checked,
            options.debug || !options.emit_llvm,
            options.optimize,
        );
        // Executables also need line tables for backtraces without -g.
        // Only an explicit debug build keeps all proof checks.
        let assumptions = if options.debug {
            &AssertionSites::new()
        } else {
            &checked.proved_assertions
        };
        emit::emit(checked, m.module, &mut debug, assumptions)?;
        drop(debug);
        m.verify()?;
        m.run_passes(if options.optimize {
            c"globaldce,default<O2>"
        } else {
            c"globaldce"
        })?;
        let task_stacks = !options.emit_llvm
            && !LLVMGetNamedFunction(m.module, c"sl_run_root".as_ptr()).is_null();
        if task_stacks {
            m.verify()?;
            super::stack_abi::prepare(m.module, target)?;
        }
        m.prepare_backtrace(target);
        m.verify()?;
        if task_stacks {
            return super::stack_codegen::write(m.module, target, options, output).map(Some);
        }
        // The trace table refers to the machine function after final link layout.
        // Stack gates already give their implementations hidden external symbols.
        if !options.emit_llvm {
            let mut f = LLVMGetFirstFunction(m.module);
            while !f.is_null() {
                if !LLVMGetSubprogram(f).is_null()
                    && LLVMGetLinkage(f) == LLVMLinkage::LLVMInternalLinkage
                {
                    LLVMSetLinkage(f, LLVMLinkage::LLVMExternalLinkage);
                    LLVMSetVisibility(f, llvm_sys::LLVMVisibility::LLVMHiddenVisibility);
                }
                f = LLVMGetNextFunction(f);
            }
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
        Ok(None)
    }
}
