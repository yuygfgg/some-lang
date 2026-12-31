//! One module's LLVM builder and external declarations.
use llvm_sys::{core::*, prelude::*, LLVMIntPredicate, LLVMLinkage};
use std::{collections::BTreeMap, ffi::CString};
pub(super) type Value = LLVMValueRef;
pub(super) type Block = LLVMBasicBlockRef;
#[derive(Copy, Clone)]
pub(super) enum Abi {
    Void,
    I32,
    I64,
    Int(u32),
    Float,
    Double,
    Ptr,
    Product(LLVMTypeRef),
}

pub(super) struct Ir {
    pub builder: LLVMBuilderRef,
    ctx: LLVMContextRef,
    module: LLVMModuleRef,
    externs: BTreeMap<&'static str, Value>,
    bytes: BTreeMap<Vec<u8>, Value>,
}
impl Drop for Ir {
    fn drop(&mut self) {
        unsafe { LLVMDisposeBuilder(self.builder) }
    }
}
impl Ir {
    pub fn new(module: LLVMModuleRef) -> Self {
        unsafe {
            let ctx = LLVMGetModuleContext(module);
            Self {
                builder: LLVMCreateBuilderInContext(ctx),
                ctx,
                module,
                externs: BTreeMap::new(),
                bytes: BTreeMap::new(),
            }
        }
    }
    // Keep fixed slots above any calls that LLVM can inline and split into
    // multiple blocks. Initialization still runs at the original point.
    unsafe fn fixed_slot(&self, ty: LLVMTypeRef, count: Value, name: &std::ffi::CStr) -> Value {
        let block =
            LLVMGetEntryBasicBlock(LLVMGetBasicBlockParent(LLVMGetInsertBlock(self.builder)));
        let entry = LLVMCreateBuilderInContext(self.ctx);
        let first = LLVMGetFirstInstruction(block);
        if first.is_null() {
            LLVMPositionBuilderAtEnd(entry, block);
        } else {
            LLVMPositionBuilderBefore(entry, first);
        }
        let slot = LLVMBuildArrayAlloca(entry, ty, count, name.as_ptr());
        LLVMDisposeBuilder(entry);
        slot
    }
    pub fn slot(&self, abi: Abi, size: u64) -> Value {
        unsafe {
            let slot = self.fixed_slot(self.ty(abi), self.i64(size), c"local");
            LLVMSetAlignment(slot, 8);
            slot
        }
    }
    pub fn load(&self, abi: Abi, addr: Value) -> Value {
        unsafe {
            if matches!(abi, Abi::Int(1)) {
                let byte = LLVMBuildLoad2(self.builder, self.ty(Abi::Int(8)), addr, c"".as_ptr());
                LLVMBuildTrunc(self.builder, byte, self.ty(abi), c"".as_ptr())
            } else {
                LLVMBuildLoad2(self.builder, self.ty(abi), addr, c"".as_ptr())
            }
        }
    }
    pub fn store(&self, addr: Value, value: Value) {
        unsafe {
            // C _Bool and byte-wide element storage require canonical 0/1.
            let value = if LLVMTypeOf(value) == self.ty(Abi::Int(1)) {
                LLVMBuildZExt(self.builder, value, self.ty(Abi::Int(8)), c"".as_ptr())
            } else {
                value
            };
            LLVMBuildStore(self.builder, value, addr);
        }
    }
    pub fn zero(&self, dst: Value, size: u64) {
        self.fill(dst, 0, size);
    }
    pub fn fill(&self, dst: Value, byte: u8, size: u64) {
        unsafe {
            LLVMBuildMemSet(self.builder, dst, self.byte(byte), self.i64(size), 1);
        }
    }
    pub fn copy(&self, dst: Value, src: Value, size: u64) {
        unsafe {
            LLVMBuildMemCpy(self.builder, dst, 1, src, 1, self.i64(size));
        }
    }
    pub fn byte(&self, v: u8) -> Value {
        unsafe { LLVMConstInt(self.ty(Abi::Int(8)), u64::from(v), 0) }
    }
    pub fn offset(&self, addr: Value, bytes: u64) -> Value {
        if bytes == 0 {
            addr
        } else {
            self.at(addr, self.i64(bytes), 1)
        }
    }
    pub fn at(&self, addr: Value, index: Value, stride: u64) -> Value {
        unsafe {
            let mut offset = LLVMBuildMul(self.builder, index, self.i64(stride), c"".as_ptr());
            LLVMBuildGEP2(
                self.builder,
                self.ty(Abi::Int(8)),
                addr,
                &mut offset,
                1,
                c"".as_ptr(),
            )
        }
    }
    pub fn sub(&self, a: Value, b: Value) -> Value {
        unsafe { LLVMBuildSub(self.builder, a, b, c"".as_ptr()) }
    }
    pub fn cmp(&self, op: LLVMIntPredicate, a: Value, b: Value) -> Value {
        unsafe { LLVMBuildICmp(self.builder, op, a, b, c"".as_ptr()) }
    }
    pub fn select(&self, cond: Value, yes: Value, no: Value) -> Value {
        unsafe { LLVMBuildSelect(self.builder, cond, yes, no, c"".as_ptr()) }
    }
    pub fn origin(&self, data: Value, owner: Value) -> Value {
        let empty = self.cmp(LLVMIntPredicate::LLVMIntEQ, data, self.null());
        self.select(empty, owner, data)
    }
    pub fn branch(&self, cond: Value, yes: Block, no: Block) {
        unsafe {
            LLVMBuildCondBr(self.builder, cond, yes, no);
        }
    }
    pub fn constant_struct(&self, fields: &mut [Value]) -> Value {
        unsafe { LLVMConstStructInContext(self.ctx, fields.as_mut_ptr(), fields.len() as u32, 0) }
    }
    pub fn private_global(&self, initial: Value, name: &std::ffi::CStr) -> Value {
        unsafe {
            let global = LLVMAddGlobal(self.module, LLVMTypeOf(initial), name.as_ptr());
            LLVMSetInitializer(global, initial);
            LLVMSetGlobalConstant(global, 1);
            LLVMSetLinkage(global, LLVMLinkage::LLVMPrivateLinkage);
            global
        }
    }
    pub fn constant_table(&self, fields: &mut [Value]) -> Value {
        if fields.is_empty() {
            return self.null();
        }
        unsafe {
            let array = LLVMConstArray2(
                LLVMTypeOf(fields[0]),
                fields.as_mut_ptr(),
                fields.len() as u64,
            );
            self.private_global(array, c"sl_table")
        }
    }
    pub(super) fn ty(&self, k: Abi) -> LLVMTypeRef {
        unsafe {
            match k {
                Abi::Void => LLVMVoidTypeInContext(self.ctx),
                Abi::I32 => LLVMInt32TypeInContext(self.ctx),
                Abi::I64 => LLVMInt64TypeInContext(self.ctx),
                Abi::Int(width) => LLVMIntTypeInContext(self.ctx, width),
                Abi::Float => LLVMFloatTypeInContext(self.ctx),
                Abi::Double => LLVMDoubleTypeInContext(self.ctx),
                Abi::Ptr => LLVMPointerTypeInContext(self.ctx, 0),
                Abi::Product(ty) => ty,
            }
        }
    }
    pub fn product_type(&self, fields: impl Iterator<Item = Abi>) -> Abi {
        let mut types = fields.map(|f| self.ty(f)).collect::<Vec<_>>();
        unsafe {
            Abi::Product(LLVMStructTypeInContext(
                self.ctx,
                types.as_mut_ptr(),
                types.len() as u32,
                0,
            ))
        }
    }
    pub fn product(&self, ty: Abi, fields: impl Iterator<Item = Value>) -> Value {
        unsafe {
            let mut v = LLVMGetPoison(self.ty(ty));
            for (i, field) in fields.enumerate() {
                v = LLVMBuildInsertValue(self.builder, v, field, i as u32, c"".as_ptr());
            }
            v
        }
    }
    pub fn extract(&self, value: Value, index: usize) -> Value {
        unsafe { LLVMBuildExtractValue(self.builder, value, index as u32, c"".as_ptr()) }
    }
    pub fn function(&self, name: &str, ret: Abi, args: &[Abi], internal: bool) -> Value {
        let mut args: Vec<_> = args.iter().map(|a| self.ty(*a)).collect();
        unsafe {
            let ty = LLVMFunctionType(self.ty(ret), args.as_mut_ptr(), args.len() as u32, 0);
            let f = LLVMAddFunction(self.module, CString::new(name).unwrap().as_ptr(), ty);
            // The scalar runtime is inlined into these bodies. Keep the target
            // attributes consistent with the Clang bitcode used in this module.
            let runtime = LLVMGetNamedFunction(self.module, c"rt_drop".as_ptr());
            for key in [c"target-cpu", c"target-features", c"tune-cpu"] {
                let attr = LLVMGetStringAttributeAtIndex(
                    runtime,
                    llvm_sys::LLVMAttributeFunctionIndex,
                    key.as_ptr(),
                    key.to_bytes().len() as u32,
                );
                if !attr.is_null() {
                    LLVMAddAttributeAtIndex(f, llvm_sys::LLVMAttributeFunctionIndex, attr);
                }
            }
            if internal {
                LLVMSetLinkage(f, LLVMLinkage::LLVMInternalLinkage);
            }
            f
        }
    }
    pub fn i32(&self, v: usize) -> Value {
        unsafe { LLVMConstInt(self.ty(Abi::I32), v as u64, 0) }
    }
    pub fn i64(&self, v: u64) -> Value {
        unsafe { LLVMConstInt(self.ty(Abi::I64), v, 0) }
    }
    pub fn null(&self) -> Value {
        unsafe { LLVMConstNull(self.ty(Abi::Ptr)) }
    }
    pub fn param(&self, f: Value, n: u32) -> Value {
        unsafe { LLVMGetParam(f, n) }
    }
    pub fn block(&self, f: Value, name: &str) -> Block {
        unsafe { LLVMAppendBasicBlockInContext(self.ctx, f, CString::new(name).unwrap().as_ptr()) }
    }
    pub fn position(&self, b: Block) {
        unsafe { LLVMPositionBuilderAtEnd(self.builder, b) }
    }
    pub fn invoke(&self, f: Value, args: &[Value]) -> Value {
        unsafe {
            LLVMBuildCall2(
                self.builder,
                LLVMGlobalGetValueType(f),
                f,
                args.as_ptr().cast_mut(),
                args.len() as u32,
                c"".as_ptr(),
            )
        }
    }
    pub fn defined_function(&self, name: &str) -> Result<Value, String> {
        let symbol = CString::new(name).map_err(|_| "invalid runtime symbol")?;
        unsafe {
            let f = LLVMGetNamedFunction(self.module, symbol.as_ptr());
            if f.is_null() || LLVMIsDeclaration(f) != 0 {
                return Err(format!("runtime bitcode does not define '{name}'"));
            }
            Ok(f)
        }
    }
    pub fn runtime_call(&self, name: &str, args: &[Value]) -> Result<Value, String> {
        let f = self.defined_function(name)?;
        unsafe {
            if LLVMCountParams(f) as usize != args.len()
                || args
                    .iter()
                    .enumerate()
                    .any(|(i, arg)| LLVMTypeOf(*arg) != LLVMTypeOf(LLVMGetParam(f, i as u32)))
            {
                return Err(format!(
                    "runtime function '{name}' has incompatible parameters"
                ));
            }
            Ok(self.invoke(f, args))
        }
    }
    pub fn call(&mut self, name: &'static str, ret: Abi, args: &[Value]) -> Value {
        let f = if let Some(&f) = self.externs.get(name) {
            f
        } else {
            let name_c = CString::new(name).unwrap();
            let mut f = unsafe { LLVMGetNamedFunction(self.module, name_c.as_ptr()) };
            if f.is_null() {
                let mut args: Vec<_> = args.iter().map(|&v| unsafe { LLVMTypeOf(v) }).collect();
                f = unsafe {
                    let ty =
                        LLVMFunctionType(self.ty(ret), args.as_mut_ptr(), args.len() as u32, 0);
                    LLVMAddFunction(self.module, name_c.as_ptr(), ty)
                };
            }
            self.externs.insert(name, f);
            f
        };
        self.invoke(f, args)
    }
    pub fn bytes(&mut self, bytes: &[u8]) -> Value {
        if let Some(&v) = self.bytes.get(bytes) {
            return v;
        }
        unsafe {
            let initial =
                LLVMConstStringInContext2(self.ctx, bytes.as_ptr().cast(), bytes.len(), 0);
            let v = LLVMAddGlobal(
                self.module,
                LLVMTypeOf(initial),
                CString::new(format!("sl_bytes_{}", self.bytes.len()))
                    .unwrap()
                    .as_ptr(),
            );
            LLVMSetInitializer(v, initial);
            LLVMSetGlobalConstant(v, 1);
            LLVMSetLinkage(v, LLVMLinkage::LLVMPrivateLinkage);
            self.bytes.insert(bytes.to_vec(), v);
            v
        }
    }
    pub fn array_slot(&self, n: usize) -> Value {
        if n == 0 {
            return self.null();
        }
        unsafe { self.fixed_slot(self.ty(Abi::Ptr), self.i64(n as u64), c"argv") }
    }
    fn ptr_at(&self, p: Value, n: usize) -> Value {
        unsafe {
            let mut index = self.i64(n as u64);
            LLVMBuildGEP2(
                self.builder,
                self.ty(Abi::Ptr),
                p,
                &mut index,
                1,
                c"".as_ptr(),
            )
        }
    }
    pub fn array_get(&self, p: Value, n: usize) -> Value {
        unsafe {
            LLVMBuildLoad2(
                self.builder,
                self.ty(Abi::Ptr),
                self.ptr_at(p, n),
                c"".as_ptr(),
            )
        }
    }
    pub fn store_array(&self, p: Value, values: &[Value]) {
        for (i, &v) in values.iter().enumerate() {
            unsafe {
                LLVMBuildStore(self.builder, v, self.ptr_at(p, i));
            }
        }
    }
    pub fn ret(&self, v: Option<Value>) {
        unsafe {
            match v {
                Some(v) => LLVMBuildRet(self.builder, v),
                None => LLVMBuildRetVoid(self.builder),
            };
        }
    }
    pub fn br(&self, b: Block) {
        unsafe {
            LLVMBuildBr(self.builder, b);
        }
    }
    pub fn cond(&self, v: Value, t: Block, f: Block) {
        unsafe {
            let b = LLVMBuildICmp(
                self.builder,
                LLVMIntPredicate::LLVMIntNE,
                v,
                self.i64(0),
                c"".as_ptr(),
            );
            LLVMBuildCondBr(self.builder, b, t, f);
        }
    }
    pub fn switch(&self, v: Value, fallback: Block, cases: &[(usize, Block)]) {
        unsafe {
            let sw = LLVMBuildSwitch(self.builder, v, fallback, cases.len() as u32);
            for &(tag, block) in cases {
                LLVMAddCase(sw, self.i32(tag), block);
            }
        }
    }
    pub fn unreachable(&self) {
        unsafe {
            LLVMBuildUnreachable(self.builder);
        }
    }
    pub fn extend32(&self, v: Value) -> Value {
        unsafe { LLVMBuildZExt(self.builder, v, self.ty(Abi::I64), c"".as_ptr()) }
    }
    pub fn sign_extend_bits(&self, v: Value, width: u32) -> Value {
        unsafe {
            let narrow = LLVMBuildTrunc(
                self.builder,
                v,
                LLVMIntTypeInContext(self.ctx, width),
                c"".as_ptr(),
            );
            LLVMBuildSExt(self.builder, narrow, self.ty(Abi::I64), c"".as_ptr())
        }
    }
}
