//! Suspend and resume checked foreign calls without executing a model body.
use super::*;
use crate::runtime::host::{Argument, Host, Reply};
use crate::types::{
    ffi::{ForeignParam, ForeignValue},
    FloatType,
};

#[derive(Default)]
pub(super) struct ForeignExecution {
    pub(super) host: Option<Host>,
    calls: BTreeMap<ActivationId, Flight>,
    pub(super) callbacks: BTreeMap<ActivationId, Option<ForeignValue>>,
    finishing: BTreeSet<ActivationId>,
}
struct Flight {
    task: ActivationId,
    reply: Option<Reply>,
}
fn invalid(message: impl Into<String>) -> InterpreterError {
    RuntimeError::new(RuntimeErrorKind::TypeMismatch, message).into()
}
fn pack(value: &RuntimeValue, ty: ForeignValue) -> ExecResult<u64> {
    match (value, ty) {
        (RuntimeValue::Integer(v), ForeignValue::Integer(ty)) if v.ty() == ty => Ok(v.bits()),
        (RuntimeValue::Float(v), ForeignValue::Float(ty)) if v.ty() == ty => Ok(v.bits()),
        (RuntimeValue::Bool(v), ForeignValue::Bool) => Ok(u64::from(*v)),
        (RuntimeValue::ForeignHandle(v), ForeignValue::Handle) => Ok(*v),
        _ => Err(invalid("C scalar has the wrong runtime type")),
    }
}
fn unpack(bits: u64, ty: Option<ForeignValue>) -> RuntimeValue {
    match ty {
        None => RuntimeValue::Unit,
        Some(ForeignValue::Integer(ty)) => {
            RuntimeValue::Integer(IntegerValue::from_bits(ty, bits.into()))
        }
        Some(ForeignValue::Float(FloatType::F32)) => {
            RuntimeValue::Float(FloatValue::from_f32_bits(bits as u32))
        }
        Some(ForeignValue::Float(FloatType::F64)) => {
            RuntimeValue::Float(FloatValue::from_f64_bits(bits))
        }
        Some(ForeignValue::Bool) => RuntimeValue::Bool(bits != 0),
        Some(ForeignValue::Handle) => RuntimeValue::ForeignHandle(bits),
    }
}
impl Machine<'_> {
    pub(crate) fn attach_host(&mut self, host: Host) {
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
        RuntimeError::new(RuntimeErrorKind::ForeignHost, error.to_string()).into()
    }

    pub(super) fn schedule_foreign(&mut self) -> ExecResult<()> {
        let workers = self.foreign.host.as_ref().unwrap().workers;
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
                    self.tasks.release_worker(flight.task, workers);
                } else {
                    if flight.reply.replace(reply).is_some() {
                        return Err(invalid("duplicate C reply"));
                    }
                    self.tasks.wake_foreign(flight.task);
                }
            }
            if self
                .tasks
                .schedule_available(&mut self.activations, workers)
            {
                return Ok(());
            }
            if self.foreign.calls.is_empty() {
                return Err(InterpreterError::Stalled);
            }
            block = true;
        }
    }

    fn byte_argument(&self, cell: CellId, mode: RefMode) -> ExecResult<&ReferenceValue> {
        let RuntimeValue::Reference(reference) = self.storage.value(cell)? else {
            return Err(invalid("C byte slice requires a reference"));
        };
        self.validate_reference(reference)?;
        if reference.mode != mode {
            return Err(invalid("C byte slice has the wrong borrow mode"));
        }
        let authority = reference.loans.iter().copied().collect();
        if let Some(elements) = &reference.elements {
            for &cell in elements {
                self.check_access(cell, mode == RefMode::Exclusive, &authority)?;
            }
        } else {
            self.check_access(
                reference.target.cell,
                mode == RefMode::Exclusive,
                &authority,
            )?;
        }
        Ok(reference)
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
        let worker = self.tasks.worker(task, host.workers);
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
                    self.enter_callback(parameters[parameter], types, *result, &arguments, span)?;
                }
                Reply::Returned { bits, writes, .. } => {
                    for (i, bytes) in writes {
                        if sig.parameters.get(i) != Some(&ForeignParam::Bytes(RefMode::Exclusive)) {
                            return Err(invalid("invalid C writeback parameter"));
                        }
                        let reference = self.byte_argument(parameters[i], RefMode::Exclusive)?;
                        let elements = reference
                            .elements
                            .as_ref()
                            .ok_or_else(|| invalid("mutable byte slice has no element cells"))?
                            .clone();
                        if elements.len() != bytes.len() {
                            return Err(invalid("C writeback changed slice length"));
                        }
                        for (cell, byte) in elements.into_iter().zip(bytes) {
                            *self.storage.value_mut(cell)? = RuntimeValue::Integer(
                                IntegerValue::from_bits(IntType::U8, byte.into()),
                            );
                            self.trace.push(TraceEvent::CellWrite { cell });
                        }
                    }
                    let cell = self.local_cell(index, body.return_local)?;
                    self.storage.mark_live(cell)?;
                    self.storage.put(cell, unpack(bits, sig.result))?;
                    self.foreign.calls.remove(&id);
                    self.foreign.finishing.insert(id);
                }
            }
            return Ok(Step::Continue);
        }
        let mut args = Vec::new();
        for (&cell, param) in parameters.iter().zip(&sig.parameters) {
            let mut arg = Argument {
                bits: 0,
                bytes: Vec::new(),
            };
            match param {
                ForeignParam::Value(ty) => arg.bits = pack(self.storage.value(cell)?, *ty)?,
                ForeignParam::Bytes(mode) => {
                    let r = self.byte_argument(cell, *mode)?;
                    arg.bytes = self.reference_byte_sequence(r, "invalid FFI byte view")?;
                }
                ForeignParam::Callback { .. } => {
                    if !matches!(self.storage.value(cell)?, RuntimeValue::Closure { .. }) {
                        return Err(invalid("expected C callback closure"));
                    }
                }
            }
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
        types: &[ForeignValue],
        result: Option<ForeignValue>,
        args: &[u64],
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
                        &self.task_place(closure)?,
                        RefMode::Exclusive,
                        &self.task_place(cell)?,
                        span,
                    )?;
                }
                crate::mir::LocalRole::Parameter => {
                    let (&bits, &ty) = args
                        .next()
                        .ok_or_else(|| invalid("missing callback argument"))?;
                    self.storage.mark_live(cell)?;
                    self.storage.put(cell, unpack(bits, Some(ty)))?;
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
        let bits = if let Some(ty) = result {
            pack(self.storage.value(cell)?, ty)?
        } else {
            0
        };
        let frame = self.activations.pop().unwrap();
        self.release_activation(frame)?;
        let task = self.current_task();
        let host = self.foreign.host.as_mut().unwrap();
        host.resume(self.tasks.worker(task, host.workers), bits)
            .map_err(|e| self.host_error(e))?;
        self.tasks.wait_foreign();
        Ok(Step::Continue)
    }
}
