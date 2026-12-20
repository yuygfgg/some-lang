//! Entry arguments live in the same storage and loan tables as MIR values.
//! Each borrowed input owns a separate root outside the activation stack.

use super::*;
use crate::ids::VariantId;

/// An initialized argument. Component order follows the declared layout.
/// The parameter type determines whether to borrow and which mode to use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntryValue {
    Unit,
    Bool(bool),
    Integer(IntegerValue),
    Float(FloatValue),
    Boxed(Box<EntryValue>),
    /// A slice, an inline array or an owned array without spare capacity.
    Sequence(Vec<EntryValue>),
    /// A growable array with a specified capacity in elements.
    Array {
        capacity: u64,
        elements: Vec<EntryValue>,
    },
    /// A tuple or record in declaration order.
    Aggregate(Vec<EntryValue>),
    /// The active tag and its payload in declaration order.
    Variant(VariantId, Vec<EntryValue>),
}

impl EntryValue {
    fn scalar(&self, ty: Option<&TypeKind>) -> ExecResult<RuntimeValue> {
        match (self, ty) {
            (Self::Unit, Some(TypeKind::Void)) => Ok(RuntimeValue::Unit),
            (Self::Bool(b), Some(TypeKind::Bool)) => Ok(RuntimeValue::Bool(*b)),
            (Self::Integer(i), Some(TypeKind::Integer(expected))) if i.ty() == *expected => {
                Ok(RuntimeValue::Integer(*i))
            }
            (Self::Float(f), Some(TypeKind::Float(expected))) if f.ty() == *expected => {
                Ok(RuntimeValue::Float(*f))
            }
            _ => Err(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "entry value does not match the declared scalar type",
            )
            .into()),
        }
    }
}

impl<'a> Machine<'a> {
    /// Install inputs in parameter order before the first instruction.
    ///
    /// Each borrowed input has independent storage. The hook can record
    /// referent cell identities on the first step and inspect their final
    /// values through `storage()` until the next execution.
    pub fn execute_with_inputs(
        &mut self,
        entry: BodyId,
        inputs: &[EntryValue],
        mut boundary: impl FnMut(&Machine<'a>),
    ) -> ExecutionOutcome {
        self.execute_internal(entry, Some(inputs), true, &mut |machine| {
            boundary(machine);
            None
        })
    }

    pub(super) fn install_inputs(
        &mut self,
        activation: &Activation,
        inputs: &[EntryValue],
    ) -> ExecResult<()> {
        let body = self.program.body(activation.body).ok_or_else(|| {
            RuntimeError::new(RuntimeErrorKind::UnknownBody, "missing entry body")
        })?;
        let parameters = || {
            body.iter_locals()
                .filter(|(_, decl)| decl.role == crate::mir::LocalRole::Parameter)
        };
        let arity = parameters().count();
        if inputs.len() != arity {
            return Err(RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                format!("entry expects {arity} argument(s), got {}", inputs.len()),
            )
            .into());
        }
        for ((local, _), input) in parameters().zip(inputs) {
            let cell = activation.locals[local.index()];
            self.storage.mark_live(cell)?;
            self.trace.push(TraceEvent::StorageLive { cell });
            let dest = self.root_place(cell)?;
            match self.types.get(dest.ty) {
                Some(TypeKind::Reference { mode, target }) => {
                    let mode = *mode;
                    let source = self.entry_referent(*target, input)?;
                    self.borrow_place(&source, mode, &dest, Span::synthetic())?;
                }
                _ => self.install_input(&dest, input)?,
            }
        }
        Ok(())
    }

    fn input_root(&mut self, ty: TypeId) -> ExecResult<PlaceRef> {
        let cell = self.storage.allocate_root(ty)?;
        self.storage.mark_live(cell)?;
        let root = self.root_place(cell)?;
        self.trace.push(TraceEvent::Allocation {
            allocation: root.allocation,
            cell,
            ty,
        });
        self.trace.push(TraceEvent::StorageLive { cell });
        Ok(root)
    }

    fn entry_referent(&mut self, target: TypeId, input: &EntryValue) -> ExecResult<PlaceRef> {
        // An inline owner gives even an empty slice a stable address.
        let slice = matches!(self.types.get(target), Some(TypeKind::Slice { .. }));
        let ty = match (self.types.get(target), input) {
            (Some(TypeKind::Slice { element }), EntryValue::Sequence(values)) => {
                self.types.inline_array(*element, values.len() as u64)
            }
            _ => target,
        };
        let dest = self.input_root(ty)?;
        self.install_input(&dest, input)?;
        let mut root = self.root_place(dest.cell)?;
        if slice {
            root.sequence = Some(self.sequence_at(root.cell, Span::synthetic())?);
        }
        Ok(root)
    }

    fn install_input(&mut self, dest: &PlaceRef, input: &EntryValue) -> ExecResult<()> {
        let value = self.input_value(dest.allocation, dest.cell, input)?;
        self.storage.put(dest.cell, value)?;
        self.trace.push(TraceEvent::CellWrite { cell: dest.cell });
        Ok(())
    }

    fn input_value(
        &mut self,
        allocation: AllocationId,
        cell: CellId,
        input: &EntryValue,
    ) -> ExecResult<RuntimeValue> {
        let mismatch = || {
            RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "entry value does not match its declared type",
            )
        };
        let ty = self.storage.cell(cell).ok_or_else(mismatch)?.ty;
        let layouts = &self.program.layouts;
        Ok(match input {
            EntryValue::Boxed(payload) => {
                let target = layouts.box_payload(ty).ok_or_else(mismatch)?;
                RuntimeValue::Box(self.new_payload(
                    AllocationKind::BoxPayload,
                    cell,
                    target,
                    |m, allocation, payload_cell| m.input_value(allocation, payload_cell, payload),
                )?)
            }
            EntryValue::Sequence(items)
            | EntryValue::Array {
                elements: items, ..
            } => {
                if let Some(element) = layouts.array_element(ty) {
                    let capacity = match input {
                        EntryValue::Array { capacity, .. } => *capacity,
                        _ => items.len() as u64,
                    };
                    return self.array_value(cell, element, capacity, items, Self::input_value);
                }
                let Some(&TypeKind::InlineArray { element, length }) = self.types.get(ty) else {
                    return Err(mismatch().into());
                };
                if length != items.len() as u64 || !matches!(input, EntryValue::Sequence(_)) {
                    return Err(mismatch().into());
                }
                let cells = self.allocate_components(
                    allocation,
                    items.iter().map(|v| (element, v)),
                    Self::input_value,
                )?;
                Storage::aggregate_value(AggregateShape::InlineArray { element, length }, cells)
            }
            EntryValue::Aggregate(fields) | EntryValue::Variant(_, fields) => {
                let tag = match input {
                    EntryValue::Variant(variant, _) => {
                        if layouts
                            .variant(*variant)
                            .and_then(|layout| layout.definition)
                            .is_none()
                        {
                            return Err(mismatch().into());
                        }
                        Some(*variant)
                    }
                    _ => None,
                };
                let shape = layouts
                    .aggregate_shape(&mut self.types, ty, tag)
                    .map_err(|_| mismatch())?;
                let types = shape
                    .component_types()
                    .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
                if fields.len() != types.len() {
                    return Err(mismatch().into());
                }
                let cells = self.allocate_components(
                    allocation,
                    types.into_iter().zip(fields),
                    Self::input_value,
                )?;
                Storage::aggregate_value(shape, cells)
            }
            _ => input.scalar(self.types.get(ty))?,
        })
    }
}
