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
    cell: LLVMTypeRef,
    externs: BTreeMap<&'static str, Value>,
    bytes: BTreeMap<Vec<u8>, Value>,
}
impl Drop for Ir {
    fn drop(&mut self) {
        unsafe { LLVMDisposeBuilder(self.builder) }
    }
}
impl Ir {
    pub fn new(module: LLVMModuleRef) -> Result<Self, String> {
        unsafe {
            let ctx = LLVMGetModuleContext(module);
            let cell = LLVMGetTypeByName2(ctx, c"struct.rt_cell".as_ptr());
            if cell.is_null() || LLVMTypeIsSized(cell) == 0 {
                return Err("runtime bitcode does not define the layout of struct rt_cell".into());
            }
            Ok(Self {
                builder: LLVMCreateBuilderInContext(ctx),
                ctx,
                module,
                cell,
                externs: BTreeMap::new(),
                bytes: BTreeMap::new(),
            })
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
    pub fn bits_slot(&self) -> Value {
        unsafe { self.fixed_slot(self.ty(Abi::I64), self.i64(1), c"bits") }
    }
    pub fn load_bits(&self, slot: Value) -> Value {
        unsafe { LLVMBuildLoad2(self.builder, self.ty(Abi::I64), slot, c"".as_ptr()) }
    }
    pub fn store_bits(&self, slot: Value, bits: Value) {
        unsafe {
            LLVMBuildStore(self.builder, bits, slot);
        }
    }
    pub fn init_bits(&self, data: Value, index: usize, bits: Value) {
        unsafe {
            let mut offset = self.i64(index as u64);
            let slot = LLVMBuildGEP2(
                self.builder,
                self.ty(Abi::I64),
                data,
                &mut offset,
                1,
                c"".as_ptr(),
            );
            self.store_bits(slot, bits);
        }
    }
    pub fn projection_slot(&self) -> Value {
        unsafe { self.fixed_slot(self.cell, self.i64(1), c"projection") }
    }
    pub fn copy_plain(&self, dst: Value, src: Value) {
        // A moved-from plain local cannot be read again until reinitialized.
        unsafe {
            let v = LLVMBuildLoad2(self.builder, self.cell, src, c"".as_ptr());
            LLVMBuildStore(self.builder, v, dst);
        }
    }
    pub fn cell_slot(&self) -> Value {
        unsafe {
            let slot = self.fixed_slot(self.cell, self.i64(1), c"cell");
            LLVMBuildStore(self.builder, LLVMConstNull(self.cell), slot);
            slot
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
            let runtime = LLVMGetNamedFunction(self.module, c"rt_bits".as_ptr());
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
    /// Insert compiler-generated setup without attributing it to the MIR instruction.
    pub fn setup_in<T>(&mut self, block: Block, emit: impl FnOnce(&mut Self) -> T) -> T {
        unsafe {
            let saved = LLVMGetInsertBlock(self.builder);
            let location = LLVMGetCurrentDebugLocation2(self.builder);
            LLVMSetCurrentDebugLocation2(self.builder, std::ptr::null_mut());
            self.position(block);
            let result = emit(self);
            self.position(saved);
            LLVMSetCurrentDebugLocation2(self.builder, location);
            result
        }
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
