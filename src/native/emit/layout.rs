//! Concrete value layout for the 64-bit native targets. Descriptors are
//! immutable globals. Only erased operations (drop, clone, frames, intrinsics)
//! need them. Ordinary projections use constant offsets and typed loads.
use super::{
    llvm::{Abi, Value},
    Module, Result,
};
use crate::ids::{BodyId, TypeId};
use crate::mir::{BodyKind, OperationKind, Projection, TypedBody};
use crate::types::{
    BuiltinType, FloatType, IntTypeExt, InternalType, TypeDefKind, TypeInterner, TypeKind,
    TypeSubstitution,
};
use llvm_sys::LLVMIntPredicate::LLVMIntEQ;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

// Bound the size of each unoptimized move, including frames inside other frames.
const MAX_INLINE_FRAME_BYTES: u64 = 2 * 1024;

// Keep the discriminants synchronized with sl_kind in rt.h.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Kind {
    Scalar,
    Ref,
    Slice,
    Record,
    Enum,
    Inline,
    Array,
    Box,
    Closure,
    Generator,
    Task,
    Atomic,
    Shared,
    Claim,
    Matrix,
    Rows,
    InlineFrame,
}

#[derive(Clone, Copy)]
pub(super) struct Field {
    pub ty: TypeId,
    pub offset: u64,
    pub tag: u32,
    pub flag: u32,
    pub first_leaf: u64,
}

impl Field {
    fn element(ty: TypeId) -> Self {
        Self {
            ty,
            offset: 0,
            tag: 0,
            flag: 0,
            first_leaf: 0,
        }
    }
}

pub(super) struct Layout {
    pub kind: Kind,
    pub size: u64,
    pub align: u64,
    pub fields: Vec<Field>,
    pub count: u32,
    pub hook: Option<Value>,
    pub managed: bool,
    pub independent: bool,
    // A wrapper without a hook can delegate cleanup to its only managed field.
    sole_drop: Option<Field>,
    // A reference still participates in dependency ordering even when
    // the program needs no dynamic loan accounting.
    trivial: bool,
    pub leaves: u64,
}

impl Layout {
    fn new(kind: Kind, size: u64, align: u64, managed: bool) -> Self {
        Self {
            kind,
            size,
            align,
            fields: vec![],
            count: 0,
            hook: None,
            managed,
            independent: false,
            sole_drop: None,
            trivial: !managed && !matches!(kind, Kind::Ref | Kind::Slice),
            leaves: 1,
        }
    }
    fn scalar(size: u64) -> Self {
        Self::new(Kind::Scalar, size, size, false)
    }
    fn handle(kind: Kind) -> Self {
        Self::new(kind, 8, 8, true)
    }
    fn elements(mut self, ty: TypeId, count: u32) -> Self {
        self.fields.push(Field::element(ty));
        self.count = count;
        self
    }
    pub fn field(&self, tag: u32, index: usize) -> Result<Field> {
        self.fields
            .iter()
            .filter(|f| f.tag == tag)
            .nth(index)
            .copied()
            .ok_or_else(|| {
                format!(
                    "invalid native field {index} on {:?} (tag {tag})",
                    self.kind
                )
            })
    }
}

// Taking the address of a frame local can pin it across a suspension.
// Reborrowing through an incoming reference keeps the target outside the frame.
fn borrows_local(body: &TypedBody) -> bool {
    body.iter_blocks()
        .flat_map(|(_, block)| &block.operations)
        .any(|op| match op.kind {
            OperationKind::Borrow { source, .. } => !matches!(
                body.places[source].projections.first(),
                Some(Projection::Dereference)
            ),
            _ => false,
        })
}

// Start with scalar and borrowed fields. A nested frame qualifies only once
// its own body qualifies. Recursive frames therefore keep the handle ABI.
pub(super) fn movable_frames(
    types: &TypeInterner,
    bodies: &BTreeMap<BodyId, &TypedBody>,
) -> BTreeSet<BodyId> {
    fn movable(types: &TypeInterner, ty: TypeId, known: &BTreeSet<BodyId>) -> bool {
        match types.resolve(ty) {
            TypeKind::Bool
            | TypeKind::Integer(_)
            | TypeKind::Float(_)
            | TypeKind::Void
            | TypeKind::Never
            | TypeKind::Reference { .. } => true,
            TypeKind::Tuple(fields) => fields.iter().all(|&ty| movable(types, ty, known)),
            TypeKind::GeneratorFrame { body, .. } => known.contains(body),
            _ => false,
        }
    }
    let mut pending: Vec<_> = bodies
        .values()
        .copied()
        .filter(|b| b.kind == BodyKind::Generator && !borrows_local(b))
        .collect();
    let mut known = BTreeSet::new();
    loop {
        let old = known.len();
        pending.retain(|b| {
            if b.iter_locals().all(|(_, l)| movable(types, l.ty, &known)) {
                known.insert(b.id);
                false
            } else {
                true
            }
        });
        if known.len() == old {
            return known;
        }
    }
}

impl Module<'_> {
    pub(super) fn frame_locals(
        &mut self,
        body: BodyId,
        arguments: &[TypeId],
    ) -> Result<Vec<TypeId>> {
        let generator = self.bodies[&body];
        let sig = self
            .checked
            .program
            .signatures
            .get(generator.signature)
            .ok_or("missing generator signature")?;
        let subst = TypeSubstitution::from_pairs(
            sig.generic_params
                .iter()
                .copied()
                .zip(arguments.iter().copied()),
        );
        Ok(generator
            .iter_locals()
            .map(|(_, l)| self.types.substitute(l.ty, &subst))
            .collect())
    }

    fn frame_layout(&mut self, body: BodyId, arguments: &[TypeId]) -> Result<Layout> {
        if self.movable_frames.contains(&body) {
            // State is field zero. All other fields use the generator's local order.
            let mut fields = vec![self.types.i32()];
            fields.extend(self.frame_locals(body, arguments)?);
            let mut frame = self.record(fields, None)?;
            // Dynamic slice loans and nested heap frames need runtime cleanup.
            if !frame.managed && frame.size <= MAX_INLINE_FRAME_BYTES {
                // A frame is one initialized value even before its first resume.
                // Keep its fields visible for dependency discovery only.
                frame.kind = Kind::InlineFrame;
                frame.leaves = 1;
                return Ok(frame);
            }
        }
        Ok(Layout::handle(Kind::Generator))
    }

    pub(super) fn layout(&mut self, ty: TypeId) -> Result<Rc<Layout>> {
        if let Some(found) = self.layouts.get(&ty) {
            return Ok(found.clone());
        }
        let mut layout = match self.types.resolve(ty).clone() {
            TypeKind::Integer(t) => Layout::scalar((t.width() / 8).into()),
            TypeKind::Float(FloatType::F32) => Layout::scalar(4),
            TypeKind::Float(FloatType::F64) => Layout::scalar(8),
            TypeKind::Bool | TypeKind::Void | TypeKind::Never => Layout::scalar(1),
            TypeKind::Function(_) | TypeKind::Closure { .. } => Layout::handle(Kind::Closure),
            TypeKind::GeneratorFrame { body, arguments } => self.frame_layout(body, &arguments)?,
            TypeKind::Slice { element } => {
                Layout::new(Kind::Slice, 32, 8, self.track_loans).elements(element, 1)
            }
            TypeKind::Reference { target, .. }
                if matches!(self.types.resolve(target), TypeKind::Slice { .. }) =>
            {
                return self.layout(target);
            }
            TypeKind::Reference { .. } | TypeKind::Internal(InternalType::CallableEnvironment) => {
                Layout::new(Kind::Ref, 16, 8, self.track_loans)
            }
            TypeKind::Internal(_) => Layout::scalar(8),
            TypeKind::InlineArray { element, length } => {
                let count = u32::try_from(length).map_err(|_| "inline array layout too large")?;
                if count == 0 {
                    // Zero-length arrays break by-value type recursion.
                    Layout::new(Kind::Inline, 1, 1, false)
                } else {
                    let child = self.layout(element)?;
                    let size = child
                        .size
                        .checked_mul(length)
                        .ok_or("inline array size overflow")?;
                    let mut layout = Layout::new(Kind::Inline, size, child.align, child.managed)
                        .elements(element, count);
                    layout.trivial = child.trivial;
                    layout.leaves = child
                        .leaves
                        .checked_mul(length)
                        .ok_or("inline flag overflow")?;
                    layout
                }
            }
            TypeKind::Tuple(items) => self.record(items, None)?,
            TypeKind::Nominal {
                definition,
                arguments,
            } => {
                let def = self
                    .checked
                    .program
                    .definitions
                    .type_def(definition)
                    .ok_or("missing native type")?;
                let subst = TypeSubstitution::from_pairs(
                    def.generics
                        .iter()
                        .map(|g| g.id)
                        .zip(arguments.iter().copied()),
                );
                let hook = if self
                    .checked
                    .program
                    .definitions
                    .destructor(definition)
                    .is_some()
                {
                    Some(self.hook(definition, arguments.clone())?)
                } else {
                    None
                };
                match &def.kind {
                    TypeDefKind::ForeignHandle => Layout::scalar(8),
                    TypeDefKind::Struct { fields } => {
                        let items = fields
                            .iter()
                            .map(|f| self.types.substitute(f.ty, &subst))
                            .collect();
                        let layout = self.record(items, hook)?;
                        if let Some(c) = self.checked.program.definitions.c_records.get(&definition)
                        {
                            // The same layout drives header assertions and interpreter I/O.
                            if layout.size != c.layout.size() as u64
                                || layout.align != c.layout.align() as u64
                                || layout
                                    .fields
                                    .iter()
                                    .map(|f| f.offset)
                                    .ne(c.fields.iter().map(|f| f.offset as u64))
                            {
                                return Err(format!(
                                    "native layout disagrees with C struct `{}`",
                                    c.name
                                ));
                            }
                        }
                        layout
                    }
                    TypeDefKind::Enum { variants } => {
                        // Discriminant zero denotes vacant storage. Variant payloads
                        // overlap and use their own natural field alignments.
                        let mut layout = Layout::new(Kind::Enum, 4, 4, hook.is_some());
                        layout.hook = hook;
                        for variant in variants {
                            let items = variant
                                .payload
                                .iter()
                                .map(|&t| self.types.substitute(t, &subst))
                                .collect();
                            self.append_fields(
                                &mut layout,
                                items,
                                4,
                                variant.id.index() as u32 + 1,
                            )?;
                        }
                        layout.size = align(layout.size, layout.align)?;
                        layout
                    }
                    TypeDefKind::Builtin(b) => match b {
                        BuiltinType::Array => {
                            Layout::new(Kind::Array, 24, 8, true).elements(arguments[0], 1)
                        }
                        BuiltinType::Box => Layout::handle(Kind::Box),
                        BuiltinType::Atomic => Layout::handle(Kind::Atomic),
                        BuiltinType::Shared => Layout::handle(Kind::Shared),
                        BuiltinType::Claim => Layout::handle(Kind::Claim),
                        // Both handles move once and forbid implicit destruction.
                        BuiltinType::Task | BuiltinType::TaskGroup => Layout::handle(Kind::Task),
                        BuiltinType::Matrix => {
                            Layout::handle(Kind::Matrix).elements(arguments[0], 1)
                        }
                        BuiltinType::RowView => {
                            Layout::handle(Kind::Rows).elements(arguments[0], 1)
                        }
                        BuiltinType::Frame => Layout::handle(Kind::Generator),
                        BuiltinType::Range => self.record(vec![arguments[0]; 2], None)?,
                    },
                }
            }
            TypeKind::Parameter(id) => {
                return Err(format!("unresolved native type parameter {id}"))
            }
        };
        layout.independent = crate::types::markers::independent_cleanup(
            &self.checked.program.definitions,
            &self.types,
            ty,
        );
        let layout = Rc::new(layout);
        self.layouts.insert(ty, layout.clone());
        Ok(layout)
    }

    fn record(&mut self, fields: Vec<TypeId>, hook: Option<Value>) -> Result<Layout> {
        // Only custom destructors need to distinguish a complete value
        // from partial initialization, even when all its fields are zero.
        let mut leaves = 0u64;
        for &ty in &fields {
            leaves = leaves
                .checked_add(self.layout(ty)?.leaves)
                .ok_or("record flag overflow")?;
        }
        let header = if hook.is_some() {
            leaves.checked_add(1).ok_or("record header overflow")?
        } else {
            0
        };
        let mut layout = Layout::new(Kind::Record, header.max(1), 1, hook.is_some());
        layout.hook = hook;
        if hook.is_none() {
            layout.leaves = leaves.max(1);
        }
        self.append_fields(&mut layout, fields, header, 0)?;
        layout.size = align(layout.size, layout.align)?;
        Ok(layout)
    }

    fn append_fields(
        &mut self,
        layout: &mut Layout,
        fields: Vec<TypeId>,
        mut offset: u64,
        tag: u32,
    ) -> Result<()> {
        let mut first_leaf = 0u64;
        for ty in fields {
            let child = self.layout(ty)?;
            layout.trivial &= child.trivial;
            layout.align = layout.align.max(child.align);
            offset = align(offset, child.align)?;
            let flag = if tag == 0 && layout.hook.is_some() {
                u32::try_from(first_leaf + 1).map_err(|_| "too many field flags")?
            } else {
                0
            };
            let field = Field {
                ty,
                offset,
                tag,
                flag,
                first_leaf,
            };
            if child.managed {
                layout.sole_drop = (!layout.managed).then_some(field);
                layout.managed = true;
            }
            layout.fields.push(field);
            first_leaf = first_leaf
                .checked_add(child.leaves)
                .ok_or("record flag overflow")?;
            offset = offset
                .checked_add(child.size)
                .ok_or("native layout size overflow")?;
        }
        layout.count = u32::try_from(layout.fields.len()).map_err(|_| "too many native fields")?;
        layout.size = layout.size.max(offset);
        Ok(())
    }

    pub(super) fn descriptor(&mut self, ty: TypeId) -> Result<Value> {
        if let Some(&global) = self.descriptors.get(&ty) {
            return Ok(global);
        }
        let layout = self.layout(ty)?;
        // Only inline children belong in the descriptor. The actual buffer
        // carries its element layout, including when a matrix owns it.
        let inline = matches!(
            layout.kind,
            Kind::Inline | Kind::Enum | Kind::Record | Kind::InlineFrame
        );
        let count = if inline { layout.count } else { 0 };
        let mut fields = Vec::new();
        if inline {
            for field in &layout.fields {
                let child = self.descriptor(field.ty)?;
                let ir = &self.ir;
                fields.push(ir.constant_struct(&mut [
                    child,
                    ir.i64(field.offset),
                    ir.i32(field.tag as usize),
                    ir.i32(field.flag as usize),
                ]));
            }
        }
        let ir = &self.ir;
        let table = ir.constant_table(&mut fields);
        let value = ir.constant_struct(&mut [
            ir.i64(layout.size),
            ir.byte(layout.kind as u8),
            ir.byte(u8::from(layout.trivial)),
            ir.byte(u8::from(layout.independent)),
            ir.i32(count as usize),
            table,
            layout.hook.unwrap_or_else(|| ir.null()),
        ]);
        let global = ir.private_global(value, c"sl_layout");
        self.descriptors.insert(ty, global);
        Ok(global)
    }

    // A frame/capture record is private to an instance and uses its concrete
    // local order, including the hidden slots of suspended generators.
    pub(super) fn record_descriptor(&mut self, fields: Vec<TypeId>) -> Result<Value> {
        let ty = self.types.tuple(fields);
        self.descriptor(ty)
    }

    pub(super) fn storage(&mut self, ty: TypeId) -> Result<Value> {
        let layout = self.layout(ty)?;
        if layout.size > i32::MAX as u64 {
            return Err("native stack slot too large".into());
        }
        let slot = match layout.kind {
            Kind::Scalar => self.ir.slot(Abi::Int((layout.size * 8) as u32), 1),
            _ if layout.size == 8 => self.ir.slot(Abi::Ptr, 1),
            _ => self.ir.slot(Abi::Int(8), layout.size),
        };
        self.ir.zero(slot, layout.size);
        Ok(slot)
    }

    pub(super) fn drop_at(&mut self, function: Value, addr: Value, ty: TypeId) -> Result<()> {
        let layout = self.layout(ty)?;
        if !layout.managed {
            return Ok(());
        }
        // Expose the vacancy checks of wrapped handles to LLVM. Variant
        // payloads overlap, so only the active variant can own the field.
        if let Some(field) = layout.sole_drop {
            let child = self.ir.offset(addr, field.offset);
            if field.tag == 0 {
                self.drop_at(function, child, field.ty)?;
            } else {
                let tag = self.ir.load(Abi::I32, addr);
                let active = self.ir.cmp(LLVMIntEQ, tag, self.ir.i32(field.tag as usize));
                let drop = self.ir.block(function, "payload.drop");
                let done = self.ir.block(function, "payload.done");
                self.ir.branch(active, drop, done);
                self.ir.position(drop);
                self.drop_at(function, child, field.ty)?;
                self.ir.br(done);
                self.ir.position(done);
            }
            self.ir.zero(addr, layout.size);
        } else if layout.kind == Kind::Record && layout.independent && layout.leaves <= 4 {
            // Bound code growth when expanding small products in field order.
            for field in &layout.fields {
                self.drop_at(function, self.ir.offset(addr, field.offset), field.ty)?;
            }
            self.ir.zero(addr, layout.size);
        } else if layout.kind == Kind::Array && !self.layout(layout.fields[0].ty)?.managed {
            // No element needs cleanup. Exposing the detached data pointer
            // lets LLVM eliminate vacant releases and promote the header.
            let ir = &mut self.ir;
            let data = ir.load(Abi::Ptr, addr);
            ir.zero(addr, layout.size);
            ir.call("rt_free_buffer", Abi::Void, &[data]);
        } else {
            let desc = self.descriptor(ty)?;
            self.ir.call("rt_drop", Abi::Void, &[addr, desc]);
        }
        Ok(())
    }
}

fn align(n: u64, alignment: u64) -> Result<u64> {
    n.checked_next_multiple_of(alignment)
        .ok_or_else(|| "native layout alignment overflow".into())
}
