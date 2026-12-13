//! Source metadata for native functions and instructions.
use std::collections::BTreeMap;
use std::path::Path;
use std::ptr::null_mut;

use crate::driver::CheckedProgram;
use crate::ids::{BodyId, FileId, Span};
use llvm_sys::core::*;
use llvm_sys::debuginfo::*;
use llvm_sys::prelude::*;
use llvm_sys::LLVMModuleFlagBehavior;

pub(super) struct DebugInfo {
    context: LLVMContextRef,
    builder: LLVMDIBuilderRef,
    files: BTreeMap<FileId, LLVMMetadataRef>,
    scope: LLVMMetadataRef,
    optimized: bool,
}

impl DebugInfo {
    pub(super) unsafe fn new(
        module: LLVMModuleRef,
        checked: &CheckedProgram,
        enabled: bool,
        optimized: bool,
    ) -> Self {
        let context = LLVMGetModuleContext(module);
        let mut info = Self {
            context,
            builder: null_mut(),
            files: BTreeMap::new(),
            scope: null_mut(),
            optimized,
        };
        if !enabled {
            return info;
        }
        info.builder = LLVMCreateDIBuilder(module);
        for (id, source) in checked.program.sources.iter_files() {
            let path = Path::new(source.name());
            let path = path.canonicalize().unwrap_or_else(|_| path.into());
            let dir = path.parent().unwrap_or(Path::new(".")).to_string_lossy();
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            let file = LLVMDIBuilderCreateFile(
                info.builder,
                name.as_ptr().cast(),
                name.len(),
                dir.as_ptr().cast(),
                dir.len(),
            );
            info.files.insert(id, file);
        }
        let empty = c"".as_ptr();
        LLVMDIBuilderCreateCompileUnit(
            info.builder,
            LLVMDWARFSourceLanguage::LLVMDWARFSourceLanguageC,
            info.files[&checked.program.file],
            c"some-lang".as_ptr(),
            9,
            optimized.into(),
            empty,
            0,
            0,
            empty,
            0,
            LLVMDWARFEmissionKind::LLVMDWARFEmissionKindFull,
            0,
            0,
            0,
            empty,
            0,
            empty,
            0,
        );
        for (name, val) in [
            ("Dwarf Version", 4),
            ("Debug Info Version", LLVMDebugMetadataVersion()),
        ] {
            let int = LLVMConstInt(LLVMInt32TypeInContext(context), val as u64, 0);
            LLVMAddModuleFlag(
                module,
                LLVMModuleFlagBehavior::LLVMModuleFlagBehaviorWarning,
                name.as_ptr().cast(),
                name.len(),
                LLVMValueAsMetadata(int),
            );
        }
        info
    }

    pub(super) fn function(
        &mut self,
        function: LLVMValueRef,
        id: BodyId,
        checked: &CheckedProgram,
    ) {
        self.subprogram(function, id, checked, false);
    }

    fn subprogram(
        &mut self,
        function: LLVMValueRef,
        id: BodyId,
        checked: &CheckedProgram,
        wrapper: bool,
    ) {
        if self.builder.is_null() {
            return;
        }
        let p = &checked.program;
        let def = p.body_of.iter().find_map(|(d, b)| (*b == id).then_some(d));
        let name = def
            .and_then(|d| p.def_name.get(d))
            .cloned()
            .unwrap_or_else(|| format!("closure_{}", id.index()));
        let span = def
            .and_then(|d| {
                p.definitions
                    .values()
                    .find(|v| v.def_id == *d)
                    .map(|v| v.span)
            })
            .or_else(|| {
                p.bodies
                    .iter()
                    .find(|b| b.id == id)?
                    .iter_locals()
                    .map(|(_, l)| l.source.primary)
                    .find(|s| !s.is_synthetic())
            })
            .unwrap_or_else(|| Span::empty(p.file, 0));
        let span = p.sources.original_span(span);
        let file = self.files[&span.file];
        // Gate adapters have no source frame of their own. Line zero keeps
        // real inlined locations while excluding the adapter from traces.
        let line = if wrapper {
            0
        } else {
            p.sources
                .line_col(span.file, span.start)
                .map_or(1, |p| p.display_line())
        };
        unsafe {
            let ty = LLVMDIBuilderCreateSubroutineType(self.builder, file, null_mut(), 0, 0);
            self.scope = LLVMDIBuilderCreateFunction(
                self.builder,
                file,
                name.as_ptr().cast(),
                name.len(),
                c"".as_ptr(),
                0,
                file,
                line,
                ty,
                1,
                1,
                line,
                0,
                self.optimized.into(),
            );
            LLVMSetSubprogram(function, self.scope);
        }
    }

    /// Keep the source locations of code inlined into a compiler-generated entry.
    pub(super) fn wrapper(
        &mut self,
        builder: LLVMBuilderRef,
        function: LLVMValueRef,
        id: BodyId,
        checked: &CheckedProgram,
    ) {
        self.subprogram(function, id, checked, true);
        if !self.scope.is_null() {
            unsafe {
                let loc =
                    LLVMDIBuilderCreateDebugLocation(self.context, 0, 0, self.scope, null_mut());
                LLVMSetCurrentDebugLocation2(builder, loc);
            }
        }
    }

    pub(super) fn location(&self, builder: LLVMBuilderRef, span: Span, checked: &CheckedProgram) {
        if self.builder.is_null() || self.scope.is_null() {
            return;
        }
        let sources = &checked.program.sources;
        let span = sources.original_span(span);
        unsafe {
            let pos = sources.line_col(span.file, span.start);
            let loc = pos.map_or(null_mut(), |pos| {
                LLVMDIBuilderCreateDebugLocation(
                    self.context,
                    pos.display_line(),
                    pos.display_column(),
                    self.scope,
                    null_mut(),
                )
            });
            LLVMSetCurrentDebugLocation2(builder, loc);
        }
    }
    pub(super) fn clear(&mut self, builder: LLVMBuilderRef) {
        self.scope = null_mut();
        unsafe {
            LLVMSetCurrentDebugLocation2(builder, null_mut());
        }
    }
}

impl Drop for DebugInfo {
    fn drop(&mut self) {
        if !self.builder.is_null() {
            unsafe {
                LLVMDIBuilderFinalize(self.builder);
                LLVMDisposeDIBuilder(self.builder);
            }
        }
    }
}
