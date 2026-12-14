use super::*;
use crate::mir::CallArgument;
use crate::runtime::sync::{AtomicCell, Scalar, SharedGroup};

fn type_error(message: &str) -> InterpreterError {
    RuntimeError::new(RuntimeErrorKind::TypeMismatch, message).into()
}

impl Scalar {
    fn from_value(value: RuntimeValue) -> ExecResult<Self> {
        match value {
            RuntimeValue::Integer(n) => Ok(Self::Integer(n)),
            RuntimeValue::Bool(b) => Ok(Self::Bool(b)),
            _ => Err(type_error("expected an integer or boolean atomic operand")),
        }
    }

    fn value(self) -> RuntimeValue {
        match self {
            Self::Integer(n) => RuntimeValue::Integer(n),
            Self::Bool(b) => RuntimeValue::Bool(b),
        }
    }
}

impl Machine<'_> {
    fn take_scalar(&mut self, index: usize, arg: &CallArgument, span: Span) -> ExecResult<Scalar> {
        Scalar::from_value(self.take_intrinsic_argument(index, arg, span)?)
    }

    pub(super) fn execute_atomic(
        &mut self,
        kind: IntrinsicKind,
        index: usize,
        args: &[CallArgument],
        dest: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        use IntrinsicKind::*;

        if let (AtomicNew, [arg]) = (kind, args) {
            let value = self.take_scalar(index, arg, span)?;
            return self.install_simple(dest, RuntimeValue::Atomic(AtomicCell::new(value)), span);
        }
        let (first, rest) = args
            .split_first()
            .ok_or_else(|| type_error("missing atomic cell"))?;
        let taken = self.take_reference_argument(index, first, span)?;
        let mut values = Vec::with_capacity(rest.len());
        for arg in rest {
            values.push(self.take_scalar(index, arg, span)?);
        }
        self.check_access(taken.target_cell, false, &taken.authority)?;
        let RuntimeValue::Atomic(cell) = self.storage.value(taken.target_cell)? else {
            return Err(type_error("atomic operation requires an atomic cell"));
        };
        let checked = |error| match error {
            NumericError::Unsupported => type_error("incompatible atomic operand types"),
            e => numeric_abort(e, span),
        };
        let value = match (kind, values.as_slice()) {
            (AtomicLoad, []) => Some(cell.load().value()),
            (AtomicStore, [next]) => {
                cell.exchange(*next).map_err(checked)?;
                None
            }
            (AtomicExchange, [next]) => Some(cell.exchange(*next).map_err(checked)?.value()),
            (AtomicCompareExchange, [expected, desired]) => {
                let (success, prior) = cell
                    .compare_exchange(*expected, *desired)
                    .map_err(checked)?;
                let layout = self
                    .program
                    .prelude()
                    .result
                    .ok_or_else(|| type_error("missing Result layout"))?;
                let variant = if success {
                    layout.ok_variant
                } else {
                    layout.err_variant
                };
                let types = self.result_type_arguments(dest.ty)?;
                Some(self.build_variant_payload(
                    dest.allocation,
                    variant,
                    types[0],
                    prior.value(),
                )?)
            }
            (AtomicFetchAdd | AtomicFetchSub, [delta]) => {
                let op = if kind == AtomicFetchAdd {
                    BinaryOp::Add
                } else {
                    BinaryOp::Sub
                };
                Some(cell.fetch(op, *delta).map_err(checked)?.value())
            }
            _ => return Err(type_error("invalid atomic argument list")),
        };
        self.end_reference(taken.holder, &taken.loans);
        if let Some(value) = value {
            self.install_simple(dest, value, span)?;
        }
        Ok(())
    }

    pub(super) fn execute_shared(
        &mut self,
        kind: IntrinsicKind,
        index: usize,
        args: &[CallArgument],
        dest: &PlaceRef,
        types: &[TypeId],
        span: Span,
    ) -> ExecResult<()> {
        use IntrinsicKind::*;
        let [arg] = args else {
            return Err(type_error("expected one shared package operand"));
        };

        match kind {
            SharedNew => {
                let payload_ty = self
                    .intrinsic_element_type(dest.ty, types)
                    .ok_or_else(|| type_error("missing shared package type"))?;
                let storage = self.allocate_payload(
                    index,
                    arg,
                    payload_ty,
                    AllocationKind::SharedPayload,
                    dest,
                    span,
                )?;
                self.check_package_full(storage.payload)?;
                self.install_simple(
                    dest,
                    RuntimeValue::Shared(Arc::new(SharedGroup::new(storage))),
                    span,
                )
            }
            SharedRetain | SharedTryClaim => {
                let taken = self.take_reference_argument(index, arg, span)?;
                self.check_access(taken.target_cell, false, &taken.authority)?;
                let RuntimeValue::Shared(group) = self.storage.value(taken.target_cell)? else {
                    return Err(type_error("expected a shared package handle"));
                };
                let value = if kind == SharedRetain {
                    RuntimeValue::Shared(Arc::clone(group))
                } else if group.try_claim() {
                    self.trace.push(TraceEvent::PackageHandoff {
                        payload: group.storage.payload,
                        task: self.current_task(),
                        claimed: true,
                    });
                    let claim = RuntimeValue::Claim(Arc::clone(group));
                    let ty = self.option_payload_type(dest.ty)?;
                    self.build_option_some(dest.allocation, claim, ty)?
                } else {
                    self.build_option_none()?
                };
                self.end_reference(taken.holder, &taken.loans);
                self.install_simple(dest, value, span)
            }
            ClaimMut => {
                let taken = self.take_reference_argument(index, arg, span)?;
                if taken.mode != RefMode::Exclusive {
                    return Err(type_error("claim_mut requires exclusive access"));
                }
                self.check_access(taken.target_cell, true, &taken.authority)?;
                let RuntimeValue::Claim(group) = self.storage.value(taken.target_cell)? else {
                    return Err(type_error("expected an active claim"));
                };
                let payload = group.storage;
                let source = PlaceRef {
                    ty: payload.payload_ty,
                    cell: payload.payload,
                    allocation: payload.allocation,
                    footprint: if self.resource_checks {
                        self.storage.inline_footprint(payload.payload)
                    } else {
                        BTreeSet::new()
                    },
                    authority: taken.authority,
                    read_only: false,
                    sequence: None,
                    temporary: false,
                };
                self.borrow_place(&source, RefMode::Exclusive, dest, span)?;
                self.end_reference(taken.holder, &taken.loans);
                Ok(())
            }
            SharedPublish | SharedRelease => {
                let value = self.take_intrinsic_argument(index, arg, span)?;
                let group = match (kind, value) {
                    (SharedPublish, RuntimeValue::Claim(group)) => {
                        let payload = group.storage.payload;
                        self.check_package_full(payload)?;
                        if self.resource_checks {
                            let cells = self.storage.owned_footprint(payload);
                            let mut internal = self.storage.reference_holders(payload);
                            internal
                                .extend(self.storage.region_row_view_dependency_holders(&cells));
                            if self
                                .loans
                                .loans_intersecting(&cells)
                                .any(|loan| !loan.holders.is_subset(&internal))
                            {
                                return Err(ResourceError::new(
                                    ResourceErrorKind::ExternalSurvivor,
                                    "cannot publish while an external loan needs the package",
                                )
                                .into());
                            }
                        }
                        if !group.publish() {
                            return Err(ResourceError::new(
                                ResourceErrorKind::ExclusiveConflict,
                                "the package has no active claimant",
                            )
                            .into());
                        }
                        self.trace.push(TraceEvent::PackageHandoff {
                            payload,
                            task: self.current_task(),
                            claimed: false,
                        });
                        group
                    }
                    (SharedRelease, RuntimeValue::Shared(group)) => group,
                    _ => return Err(type_error("wrong handle for shared package operation")),
                };
                self.release_package_after_handoff(index, group, span)
            }
            _ => Err(type_error("unknown shared package operation")),
        }
    }

    fn check_package_full(&self, payload: CellId) -> ExecResult<()> {
        if !self.resource_checks {
            return Ok(());
        }
        for cell in self.storage.access_footprint(payload) {
            self.storage.value(cell)?;
        }
        Ok(())
    }

    pub(super) fn release_group(
        &mut self,
        group: Arc<SharedGroup>,
        reason: CleanupReason,
        span: Span,
    ) -> ExecResult<()> {
        if let Some(group) = Arc::into_inner(group) {
            self.cleanup_cell(
                group.storage.payload,
                reason,
                true,
                false,
                &BTreeSet::new(),
                span,
            )?;
            self.storage.release_allocation(group.storage.allocation);
        }
        Ok(())
    }
}
