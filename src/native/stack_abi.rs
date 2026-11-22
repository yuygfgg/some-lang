//! Make stack switches preserve the Darwin argument ABI after LLVM optimization.
//! Wide host calls rebuild their outgoing argument area on the worker stack.

use llvm_sys::core::*;
use llvm_sys::prelude::*;
use llvm_sys::target::{LLVMABIAlignmentOfType, LLVMGetModuleDataLayout};
use llvm_sys::{LLVMCallConv, LLVMLinkage, LLVMOpcode, LLVMTailCallKind, LLVMTypeKind};
use std::ffi::{CStr, CString};
use std::ptr::null_mut;

unsafe fn name(value: LLVMValueRef) -> String {
    let mut len = 0;
    let bytes = LLVMGetValueName2(value, &mut len);
    String::from_utf8_lossy(std::slice::from_raw_parts(bytes.cast(), len)).into_owned()
}

pub(super) fn host_only(symbol: &str) -> bool {
    symbol.starts_with("sl_scalar_") || symbol.starts_with("sl_host_")
}

unsafe fn attribute(call: LLVMValueRef, index: u32, key: &CStr) -> bool {
    let id = LLVMGetEnumAttributeKindForName(key.as_ptr(), key.to_bytes().len());
    !LLVMGetCallSiteEnumAttribute(call, index, id).is_null()
}

/// Account for the two independent register banks. Aggregate arguments and
/// unusual integer widths go through a record or produce a diagnostic.
unsafe fn register_call(call: LLVMValueRef) -> bool {
    if LLVMIsFunctionVarArg(LLVMGetCalledFunctionType(call)) != 0 {
        return false;
    }
    let (mut integer, mut vector) = (0, 0);
    for i in 0..LLVMGetNumArgOperands(call) {
        if [
            c"byval",
            c"inalloca",
            c"preallocated",
            c"swiftself",
            c"swifterror",
            c"nest",
            c"byref",
            c"inreg",
        ]
        .iter()
        .any(|key| attribute(call, i + 1, key))
        {
            return false;
        }
        if attribute(call, i + 1, c"sret") {
            continue; // x8
        }
        let ty = LLVMTypeOf(LLVMGetOperand(call, i));
        match LLVMGetTypeKind(ty) {
            LLVMTypeKind::LLVMPointerTypeKind => integer += 1,
            LLVMTypeKind::LLVMIntegerTypeKind if LLVMGetIntTypeWidth(ty) <= 64 => integer += 1,
            // Apple permits a 16-byte integer in an odd/even register pair.
            LLVMTypeKind::LLVMIntegerTypeKind if LLVMGetIntTypeWidth(ty) == 128 => integer += 2,
            LLVMTypeKind::LLVMHalfTypeKind
            | LLVMTypeKind::LLVMFloatTypeKind
            | LLVMTypeKind::LLVMDoubleTypeKind => vector += 1,
            _ => return false,
        }
    }
    integer <= 8 && vector <= 8
}

unsafe fn record_call(
    module: LLVMModuleRef,
    builder: LLVMBuilderRef,
    call: LLVMValueRef,
    id: usize,
) -> Result<(), String> {
    if LLVMGetNumOperandBundles(call) != 0 {
        return Err("cannot move a call with LLVM operand bundles to a worker stack".into());
    }
    let ctx = LLVMGetModuleContext(module);
    let target = LLVMGetCalledValue(call);
    let ty = LLVMGetCalledFunctionType(call);
    let caller = LLVMGetBasicBlockParent(LLVMGetInstructionParent(call));
    let count = LLVMGetNumArgOperands(call);
    let args: Vec<_> = (0..count).map(|i| LLVMGetOperand(call, i)).collect();
    let mut fields: Vec<_> = args.iter().map(|v| LLVMTypeOf(*v)).collect();
    let result = LLVMGetReturnType(ty);
    let has_result = LLVMGetTypeKind(result) != LLVMTypeKind::LLVMVoidTypeKind;
    if has_result {
        fields.push(result);
    }
    let record = LLVMStructTypeInContext(ctx, fields.as_mut_ptr(), fields.len() as u32, 0);
    if LLVMABIAlignmentOfType(LLVMGetModuleDataLayout(module), record) > 16 {
        return Err(format!(
            "over-aligned native call record in '{}'",
            name(caller)
        ));
    }
    let mut ptr = LLVMPointerTypeInContext(ctx, 0);
    let thunk_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx), &mut ptr, 1, 0);
    let symbol = CString::new(format!("sl_host_call_{id}")).unwrap();
    let thunk = LLVMAddFunction(module, symbol.as_ptr(), thunk_ty);
    LLVMSetLinkage(thunk, LLVMLinkage::LLVMInternalLinkage);
    let gep =
        |record_ptr, index| LLVMBuildStructGEP2(builder, record, record_ptr, index, c"".as_ptr());

    // One record per static call site, including calls inside loops.
    let first = LLVMGetFirstInstruction(LLVMGetEntryBasicBlock(caller));
    LLVMPositionBuilderBefore(builder, first);
    let slot = LLVMBuildAlloca(builder, record, c"host.args".as_ptr());
    LLVMPositionBuilderBefore(builder, call);
    for (i, &arg) in args.iter().enumerate() {
        LLVMBuildStore(builder, arg, gep(slot, i as u32));
    }
    LLVMBuildCall2(
        builder,
        thunk_ty,
        thunk,
        [slot].as_mut_ptr(),
        1,
        c"".as_ptr(),
    );
    if has_result {
        let loaded = LLVMBuildLoad2(builder, result, gep(slot, count), c"".as_ptr());
        LLVMReplaceAllUsesWith(call, loaded);
    }

    let block = LLVMAppendBasicBlockInContext(ctx, thunk, c"entry".as_ptr());
    LLVMPositionBuilderAtEnd(builder, block);
    let param = LLVMGetParam(thunk, 0);
    let mut forwarded: Vec<_> = (0..count)
        .map(|i| LLVMBuildLoad2(builder, fields[i as usize], gep(param, i), c"".as_ptr()))
        .collect();
    let inner = LLVMBuildCall2(
        builder,
        ty,
        target,
        forwarded.as_mut_ptr(),
        count,
        c"".as_ptr(),
    );
    // Preserve signext, zeroext, sret, byval and the rest of the real call's
    // ABI. Rebuilding the call also drops any original tail-call marker.
    for index in (0..=count).chain([llvm_sys::LLVMAttributeFunctionIndex]) {
        let mut attrs = vec![null_mut(); LLVMGetCallSiteAttributeCount(call, index) as usize];
        LLVMGetCallSiteAttributes(call, index, attrs.as_mut_ptr());
        for attr in attrs {
            LLVMAddCallSiteAttribute(inner, index, attr);
        }
    }
    if has_result {
        LLVMBuildStore(builder, inner, gep(param, count));
    }
    LLVMBuildRetVoid(builder);
    LLVMInstructionEraseFromParent(call);
    Ok(())
}

pub(super) unsafe fn prepare(module: LLVMModuleRef) -> Result<(), String> {
    let mut calls = Vec::new();
    let layout = LLVMGetModuleDataLayout(module);
    let mut function = LLVMGetFirstFunction(module);
    while !function.is_null() {
        let convention = LLVMGetFunctionCallConv(function);
        if convention == LLVMCallConv::LLVMFastCallConv as u32 && LLVMIsDeclaration(function) == 0 {
            LLVMSetFunctionCallConv(function, LLVMCallConv::LLVMCCallConv as u32);
        } else if convention != LLVMCallConv::LLVMCCallConv as u32 {
            return Err(format!(
                "unsupported stacklet calling convention for '{}'",
                name(function)
            ));
        }
        let mut block = LLVMGetFirstBasicBlock(function);
        let task_frame = !host_only(&name(function));
        while !block.is_null() {
            let mut inst = LLVMGetFirstInstruction(block);
            while !inst.is_null() {
                match LLVMGetInstructionOpcode(inst) {
                    LLVMOpcode::LLVMAlloca if task_frame => {
                        let count = LLVMGetOperand(inst, 0);
                        if LLVMIsAConstantInt(count).is_null()
                            || block != LLVMGetEntryBasicBlock(function)
                            || LLVMGetAlignment(inst) > 16
                            || LLVMABIAlignmentOfType(layout, LLVMGetAllocatedType(inst)) > 16
                        {
                            return Err(format!(
                                "unsupported dynamic or over-aligned task stack allocation in '{}'",
                                name(function)
                            ));
                        }
                    }
                    LLVMOpcode::LLVMCall => {
                        let target = LLVMGetCalledValue(inst);
                        if task_frame
                            && !LLVMIsAFunction(target).is_null()
                            && LLVMGetIntrinsicID(target) != 0
                            && name(target).starts_with("llvm.stackrestore")
                        {
                            return Err(format!(
                                "unsupported task stack restore in '{}'",
                                name(function)
                            ));
                        }
                        calls.push((function, inst));
                    }
                    LLVMOpcode::LLVMInvoke | LLVMOpcode::LLVMCallBr => {
                        return Err(format!(
                            "unsupported stacklet control transfer in '{}'",
                            name(function)
                        ))
                    }
                    _ => {}
                }
                inst = LLVMGetNextInstruction(inst);
            }
            block = LLVMGetNextBasicBlock(block);
        }
        function = LLVMGetNextFunction(function);
    }

    let mut wide = Vec::new();
    for (caller, call) in calls {
        let target = LLVMGetCalledValue(call);
        let direct = !LLVMIsAFunction(target).is_null();
        if direct && LLVMGetIntrinsicID(target) != 0 {
            continue;
        }
        let convention = LLVMGetInstructionCallConv(call);
        if convention == LLVMCallConv::LLVMFastCallConv as u32
            && direct
            && LLVMIsDeclaration(target) == 0
        {
            LLVMSetInstructionCallConv(call, LLVMCallConv::LLVMCCallConv as u32);
        } else if convention != LLVMCallConv::LLVMCCallConv as u32 {
            return Err(format!("unsupported call convention in '{}'", name(caller)));
        }
        // A tail call can forward the original caller's stack argument area.
        // Keep task-stack transfers at ordinary call boundaries.
        LLVMSetTailCallKind(call, LLVMTailCallKind::LLVMTailCallKindNoTail);
        if host_only(&name(caller)) || register_call(call) {
            continue;
        }
        if direct && (LLVMIsDeclaration(target) != 0 || host_only(&name(target))) {
            wide.push(call);
        } else {
            return Err(format!(
                "stacklet call from '{}' to '{}' requires unsupported stack arguments",
                name(caller),
                if direct {
                    name(target)
                } else {
                    "<indirect>".into()
                }
            ));
        }
    }
    let builder = LLVMCreateBuilderInContext(LLVMGetModuleContext(module));
    let result = wide
        .into_iter()
        .enumerate()
        .try_for_each(|(id, call)| record_call(module, builder, call, id));
    LLVMDisposeBuilder(builder);
    result
}
