//! Suspend and resume checked foreign calls without executing a model body.
use super::*;
use crate::runtime::host::{Host, Reply};
use crate::types::{
    ffi::{CScalar, CType, ForeignParam},
    FloatType,
};

#[derive(Default)]
pub(super) struct ForeignExecution {
    pub(super) host: Option<Host>,
    calls: BTreeMap<ActivationId, Flight>,
    pub(super) callbacks: BTreeMap<ActivationId, Option<CType>>,
    finishing: BTreeSet<ActivationId>,
}
struct Flight {
    task: ActivationId,
    reply: Option<Reply>,
}
fn invalid(message: impl Into<String>) -> InterpreterError {
    RuntimeError::new(RuntimeErrorKind::TypeMismatch, message).into()
}
fn pack(value: &RuntimeValue, ty: CScalar) -> ExecResult<u64> {
    match (value, ty) {
        (RuntimeValue::Integer(v), CScalar::Integer(ty)) if v.ty() == ty => Ok(v.bits()),
        (RuntimeValue::Float(v), CScalar::Float(ty)) if v.ty() == ty => Ok(v.bits()),
        (RuntimeValue::Bool(v), CScalar::Bool) => Ok(u64::from(*v)),
        (RuntimeValue::ForeignHandle(v), CScalar::Handle) => Ok(*v),
        _ => Err(invalid("C scalar has the wrong runtime type")),
    }
}
fn unpack(bits: u64, ty: CScalar) -> RuntimeValue {
    match ty {
        CScalar::Integer(ty) => RuntimeValue::Integer(IntegerValue::from_bits(ty, bits.into())),
        CScalar::Float(FloatType::F32) => {
            RuntimeValue::Float(FloatValue::from_f32_bits(bits as u32))
        }
        CScalar::Float(FloatType::F64) => RuntimeValue::Float(FloatValue::from_f64_bits(bits)),
        CScalar::Bool => RuntimeValue::Bool(bits != 0),
        CScalar::Handle => RuntimeValue::ForeignHandle(bits),
    }
}
fn borrowed_cells(reference: &ReferenceValue, slice: bool) -> ExecResult<&[CellId]> {
    if slice {
        reference
            .elements
            .as_deref()
            .ok_or_else(|| invalid("C slice has no element cells"))
    } else {
        Ok(std::slice::from_ref(&reference.target.cell))
    }
}

fn component(ty: &CType, i: usize) -> ExecResult<(&CType, std::ops::Range<usize>)> {
    let (field, offset) = match ty {
        CType::Record(r) => {
            let f = r.fields.get(i).ok_or_else(|| invalid("invalid C field"))?;
            (&f.ty, f.offset)
        }
        CType::Array { element, count, .. } if i < *count as usize => {
            (element.as_ref(), i * element.layout().size())
        }
        _ => return Err(invalid("invalid C component")),
    };
    Ok((field, offset..offset + field.layout().size()))
}

impl Machine<'_> {
    pub(crate) fn attach_host(&mut self, host: Host) {
        self.tasks.attach_host(host.workers);
        self.foreign.host = Some(host);
    }
    pub(crate) fn finish_host(&mut self, normal: bool) -> std::io::Result<Option<Vec<u8>>> {
        self.foreign
            .host
            .take()
            .map(|mut h| h.finish(normal))
            .transpose()
    }
    fn host_error(&mut self, error: std::io::Error) -> InterpreterError {
        use std::os::unix::process::ExitStatusExt;
        if error.kind() == std::io::ErrorKind::TimedOut {
            return InterpreterError::Limit(ExecutionLimit::Deadline);
        }
        if matches!(
            error.kind(),
            std::io::ErrorKind::UnexpectedEof | std::io::ErrorKind::BrokenPipe
        ) {
            if let Ok(status) = self.foreign.host.as_mut().unwrap().wait_for_exit() {
                let message = format!("C host terminated with {status}");
                if status.code() == Some(3) || status.signal() == Some(libc::SIGABRT) {
                    return InterpreterError::Abort {
                        reason: AbortReason::new(AbortReasonKind::SourceAbort, message),
                        span: Span::synthetic(),
                    };
                }
                return RuntimeError::new(RuntimeErrorKind::ForeignHost, message).into();
            }
        }
        if self
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return InterpreterError::Limit(ExecutionLimit::Deadline);
        }
        RuntimeError::new(RuntimeErrorKind::ForeignHost, error.to_string()).into()
    }

    pub(super) fn schedule_foreign(&mut self) -> ExecResult<()> {
        let mut block = false;
        loop {
            if let Some(reply) = self
                .foreign
                .host
                .as_ref()
                .unwrap()
                .poll(block)
                .map_err(|e| self.host_error(e))?
            {
                let call = match &reply {
                    Reply::Parked(call)
                    | Reply::Callback { call, .. }
                    | Reply::Returned { call, .. } => *call,
                };
                let flight = self
                    .foreign
                    .calls
                    .get_mut(&call)
                    .ok_or_else(|| invalid("C reply does not belong to a live call"))?;
                if matches!(reply, Reply::Parked(_)) {
                    self.tasks.release_worker(flight.task);
                } else {
                    if flight.reply.replace(reply).is_some() {
                        return Err(invalid("duplicate C reply"));
                    }
                    self.tasks.wake_foreign(flight.task);
                }
            }
            if self.tasks.schedule_available(&mut self.activations) {
                return Ok(());
            }
            if self.foreign.calls.is_empty() {
                return Err(InterpreterError::Stalled);
            }
            block = true;
        }
    }

    fn borrowed(&self, cell: CellId, mode: RefMode) -> ExecResult<&ReferenceValue> {
        let RuntimeValue::Reference(reference) = self.storage.value(cell)? else {
            return Err(invalid("C borrow requires a reference"));
        };
        self.validate_foreign_access(reference, mode)?;
        Ok(reference)
    }

    // Only scalar leaves cross the storage boundary. Never copy language
    // references, allocation identities or padding into the host process.
    fn pack_object(&self, cell: CellId, ty: &CType, dst: &mut [u8]) -> ExecResult<()> {
        if let CType::Scalar(scalar) = ty {
            let bits = pack(self.storage.value(cell)?, *scalar)?;
            dst.copy_from_slice(&bits.to_le_bytes()[..dst.len()]);
        } else {
            let RuntimeValue::Aggregate(value) = self.storage.value(cell)? else {
                return Err(invalid("expected a C aggregate"));
            };
            for (i, &child) in value.components.iter().enumerate() {
                let (field, range) = component(ty, i)?;
                self.pack_object(child, field, &mut dst[range])?;
            }
        }
        Ok(())
    }

    fn pack_objects(&self, cells: &[CellId], ty: &CType) -> ExecResult<Vec<u8>> {
        let stride = ty.layout().size();
        let len = stride
            .checked_mul(cells.len())
            .ok_or(InterpreterError::Limit(ExecutionLimit::Capacity))?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(len)
            .map_err(|_| InterpreterError::Limit(ExecutionLimit::Capacity))?;
        bytes.resize(len, 0);
        for (&cell, dst) in cells.iter().zip(bytes.chunks_exact_mut(stride)) {
            self.pack_object(cell, ty, dst)?;
        }
        Ok(bytes)
    }

    // For a returned record, allocate the normal component cells. On a
    // writeback, update the existing cells so other projections stay valid.
    fn unpack_object(&mut self, cell: CellId, ty: &CType, src: &[u8]) -> ExecResult<()> {
        if src.len() != ty.layout().size() {
            return Err(invalid("wrong C object size"));
        }
        if let CType::Scalar(scalar) = ty {
            let mut bytes = [0; 8];
            bytes[..src.len()].copy_from_slice(src);
            let value = unpack(u64::from_le_bytes(bytes), *scalar);
            if self.storage.cell(cell).is_some_and(|c| c.is_present()) {
                *self.storage.value_mut(cell)? = value;
            } else {
                self.storage.put(cell, value)?;
            }
            self.trace.push(TraceEvent::CellWrite { cell });
        } else {
            self.ensure_aggregate_skeleton(cell, &BTreeSet::new())?;
            let RuntimeValue::Aggregate(value) = self.storage.value(cell)? else {
                return Err(invalid("expected a C aggregate destination"));
            };
            for (i, child) in value.components.clone().into_iter().enumerate() {
                let (field, range) = component(ty, i)?;
                self.unpack_object(child, field, &src[range])?;
            }
        }
        Ok(())
    }

    pub(super) fn foreign_step(&mut self, index: usize, body: &TypedBody) -> ExecResult<Step> {
        let id = self.activations[index].id;
        let parameters: Vec<_> = body
            .iter_locals()
            .filter(|(_, d)| d.role == crate::mir::LocalRole::Parameter)
            .map(|(l, _)| self.activations[index].locals[l.index()])
            .collect();
        let span = body
            .source_span(self.activations[index].point)
            .unwrap_or(Span::synthetic());
        if self.foreign.finishing.contains(&id) {
            if self.foreign_cleanup(index, &parameters, span)? {
                return Ok(Step::Continue);
            }
            self.foreign.finishing.remove(&id);
            return self.execute_return(index);
        }
        let host = self.foreign.host.as_ref().expect("checked C binding");
        let binding = &host.bindings[&body.id];
        let waiting = binding.waiting;
        let sig = binding.signature.clone();
        let task = self.current_task();
        if binding.pins_task {
            self.tasks.pin(task);
        }
        let worker = self.tasks.worker(task);
        if let Some(flight) = self.foreign.calls.get_mut(&id) {
            match flight
                .reply
                .take()
                .ok_or_else(|| invalid("resumed a pending C call"))?
            {
                Reply::Parked(_) => unreachable!("park notification handled by scheduler"),
                Reply::Callback {
                    parameter,
                    arguments,
                    ..
                } => {
                    let Some(ForeignParam::Callback {
                        parameters: types,
                        result,
                    }) = sig.parameters.get(parameter)
                    else {
                        return Err(invalid("invalid C callback parameter"));
                    };
                    self.enter_callback(
                        parameters[parameter],
                        types,
                        result.clone(),
                        &arguments,
                        span,
                    )?;
                }
                Reply::Returned { result, writes, .. } => {
                    for (i, bytes) in writes {
                        let Some(ForeignParam::Borrow {
                            mode: RefMode::Exclusive,
                            element,
                            slice,
                        }) = sig.parameters.get(i)
                        else {
                            return Err(invalid("invalid C writeback parameter"));
                        };
                        let reference = self.borrowed(parameters[i], RefMode::Exclusive)?;
                        let cells = borrowed_cells(reference, *slice)?.to_vec();
                        let stride = element.layout().size();
                        if cells.len().checked_mul(stride) != Some(bytes.len()) {
                            return Err(invalid("C writeback changed the object size"));
                        }
                        for (cell, src) in cells.into_iter().zip(bytes.chunks_exact(stride)) {
                            self.unpack_object(cell, element, src)?;
                        }
                    }
                    let cell = self.local_cell(index, body.return_local)?;
                    self.storage.mark_live(cell)?;
                    if let Some(ty) = &sig.result {
                        self.unpack_object(cell, ty, &result)?;
                    } else {
                        self.storage.put(cell, RuntimeValue::Unit)?;
                    }
                    self.foreign.calls.remove(&id);
                    self.foreign.finishing.insert(id);
                }
            }
            return Ok(Step::Continue);
        }
        let mut args = Vec::new();
        for (&cell, param) in parameters.iter().zip(&sig.parameters) {
            let arg = match param {
                ForeignParam::Value(ty) => self.pack_objects(&[cell], ty)?,
                ForeignParam::Borrow {
                    mode,
                    element,
                    slice,
                } => {
                    let r = self.borrowed(cell, *mode)?;
                    if *slice && matches!(element, CType::Scalar(CScalar::Integer(IntType::U8))) {
                        self.reference_byte_sequence(r, "invalid FFI byte view")?
                    } else {
                        self.pack_objects(borrowed_cells(r, *slice)?, element)?
                    }
                }
                ForeignParam::Callback { .. } => {
                    if !matches!(self.storage.value(cell)?, RuntimeValue::Closure { .. }) {
                        return Err(invalid("expected C callback closure"));
                    }
                    Vec::new()
                }
            };
            args.push(arg);
        }
        let lane = if waiting { u64::MAX } else { worker as u64 };
        self.foreign
            .host
            .as_mut()
            .unwrap()
            .call(lane, id, body.id, &args)
            .map_err(|e| self.host_error(e))?;
        self.foreign.calls.insert(id, Flight { task, reply: None });
        self.tasks.wait_foreign();
        Ok(Step::Continue)
    }

    fn enter_callback(
        &mut self,
        closure: CellId,
        types: &[CType],
        result: Option<CType>,
        args: &[Vec<u8>],
        span: Span,
    ) -> ExecResult<()> {
        let RuntimeValue::Closure { body, bindings, .. } = self.storage.value(closure)? else {
            return Err(invalid("missing callback closure"));
        };
        let body = self
            .program
            .body(*body)
            .ok_or_else(|| invalid("missing callback body"))?;
        let frame = self.make_activation(body.id, bindings.clone())?;
        if args.len() != types.len() {
            return Err(invalid("wrong number of C callback arguments"));
        }
        let mut args = args.iter().zip(types);
        for (local, decl) in body.iter_locals() {
            let cell = frame.locals[local.index()];
            match decl.role {
                crate::mir::LocalRole::Environment => {
                    self.storage.mark_live(cell)?;
                    self.borrow_place(
                        &self.root_place(closure)?,
                        RefMode::Exclusive,
                        &self.root_place(cell)?,
                        span,
                    )?;
                }
                crate::mir::LocalRole::Parameter => {
                    let (bytes, ty) = args
                        .next()
                        .ok_or_else(|| invalid("missing callback argument"))?;
                    self.storage.mark_live(cell)?;
                    self.unpack_object(cell, ty, bytes)?;
                }
                _ => {}
            }
        }
        if args.next().is_some() {
            return Err(invalid("too many callback arguments"));
        }
        self.foreign.callbacks.insert(frame.id, result);
        self.activations.push(frame);
        Ok(())
    }
    pub(super) fn return_callback(&mut self, index: usize, cell: CellId) -> ExecResult<Step> {
        let result = self
            .foreign
            .callbacks
            .remove(&self.activations[index].id)
            .unwrap();
        let bytes = if let Some(ty) = result {
            self.pack_objects(&[cell], &ty)?
        } else {
            Vec::new()
        };
        let frame = self.activations.pop().unwrap();
        self.release_activation(frame)?;
        let task = self.current_task();
        let host = self.foreign.host.as_mut().unwrap();
        host.resume(self.tasks.worker(task), &bytes)
            .map_err(|e| self.host_error(e))?;
        self.tasks.wait_foreign();
        Ok(Step::Continue)
    }
}
