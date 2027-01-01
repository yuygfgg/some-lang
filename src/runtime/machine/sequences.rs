//! Sequence projections move the reference and its grant unchanged.
//! Splits delegate two disjoint grants over the original element cells.

use super::*;
use crate::mir::{Assumption, AssumptionKind, CallArgument};

fn invalid(message: &str) -> InterpreterError {
    RuntimeError::new(RuntimeErrorKind::InvalidLayout, message).into()
}

fn bounds(span: Span, message: &str) -> InterpreterError {
    InterpreterError::Abort {
        reason: AbortReason::new(AbortReasonKind::BoundsFailure, message),
        span,
    }
}

impl SequenceRef {
    fn take(reference: &mut ReferenceValue, kind: IntrinsicKind) -> ExecResult<Self> {
        use IntrinsicKind::*;
        let expected = match kind {
            Strided | StridedLen | StridedStride | StridedSelect | StridedSlice | LaneCount => {
                RefMode::Shared
            }
            _ => RefMode::Exclusive,
        };
        if reference.mode != expected {
            return Err(ResourceError::new(
                ResourceErrorKind::SharedConflict,
                "sequence reference has the wrong borrow mode",
            )
            .into());
        }
        let cells = reference
            .elements
            .take()
            .ok_or_else(|| invalid("expected a sequence reference"))?;
        let source = reference
            .source
            .take()
            .ok_or_else(|| invalid("missing sequence source"))?;
        let element_ty = reference
            .element_ty
            .ok_or_else(|| invalid("missing sequence element type"))?;
        if source.lanes.is_some() != matches!(kind, SplitLane | LaneCount)
            || (matches!(kind, Strided | StridedMut | SplitAt | LanesMut) && !source.contiguous())
        {
            return Err(invalid("sequence layout does not match the operation"));
        }
        Ok(Self {
            allocation: reference.target.allocation,
            cells,
            source,
            element_ty,
            handle_cell: reference.target.cell,
        })
    }

    /// Select logical positions. Only cell identities move in the interpreter.
    fn select(&mut self, start: u64, end: u64, step: u64, span: Span) -> ExecResult<()> {
        if step == 0 || start > end || end > self.cells.len() as u64 {
            return Err(bounds(span, "invalid strided range or step"));
        }
        let stride =
            self.source
                .stride
                .checked_mul(step)
                .ok_or_else(|| InterpreterError::Abort {
                    reason: AbortReason::new(
                        AbortReasonKind::ArithmeticOverflow,
                        "stride overflow",
                    ),
                    span,
                })?;
        let (start, end) = (start as usize, end as usize);
        self.source.start = self
            .source
            .boundary(start, self.cells.len())
            .ok_or_else(|| invalid("invalid sequence offset"))?;
        self.source.stride = stride;
        if start != 0 || end != self.cells.len() || step != 1 {
            self.cells = self.cells[start..end]
                .iter()
                .step_by(usize::try_from(step).unwrap_or(usize::MAX))
                .copied()
                .collect();
        }
        Ok(())
    }

    fn split_at(mut self, at: u64, span: Span) -> ExecResult<(Self, Self)> {
        if at > self.cells.len() as u64 {
            return Err(bounds(span, "split index exceeds the view length"));
        }
        let at = at as usize;
        let start = self
            .source
            .boundary(at, self.cells.len())
            .ok_or_else(|| invalid("invalid split offset"))?;
        let tail = Self {
            cells: self.cells.split_off(at),
            source: SliceSource {
                start,
                ..self.source.clone()
            },
            ..self
        };
        Ok((self, tail))
    }

    /// The remainder stores its cells in physical order. After one lane is
    /// detached, each row contains one fewer entry, even for ragged input.
    fn split_lane(mut self, span: Span) -> ExecResult<(Self, Self)> {
        let width = self
            .source
            .lanes
            .ok_or_else(|| invalid("expected a lane set"))?;
        if width == 0 {
            return Err(bounds(span, "no lanes remain"));
        }
        let mut lane = Vec::with_capacity((self.cells.len() as u64).div_ceil(width) as usize);
        let mut index = 0u64;
        self.cells.retain(|&cell| {
            let take = index.is_multiple_of(width);
            if take {
                lane.push(cell);
            }
            index += 1;
            !take
        });
        let selected = Self {
            cells: lane,
            source: SliceSource {
                lanes: None,
                ..self.source.clone()
            },
            ..self
        };
        self.source.start += usize::from(!selected.cells.is_empty());
        self.source.lanes = Some(width - 1);
        Ok((selected, self))
    }
}

impl Machine<'_> {
    /// Inspect the selected cells without reading through the named loans.
    pub(super) fn check_selection(
        &self,
        index: usize,
        claim: &Assumption,
        selected: &PlaceRef,
    ) -> ExecResult<()> {
        let invalid = || {
            RuntimeError::new(
                RuntimeErrorKind::TypeMismatch,
                "invalid binding for an array selection assumption",
            )
        };
        let violated = |message| {
            ResourceError::new(
                ResourceErrorKind::FalseAssumption {
                    kind: claim.kind,
                    span: claim.span,
                },
                message,
            )
        };
        match (claim.kind, claim.anchors.as_ref()) {
            (AssumptionKind::Initialized, []) => {
                for cell in self.storage.access_footprint(selected.cell) {
                    if self.storage.cell(cell).is_some_and(|c| !c.is_present()) {
                        return Err(violated(
                            "`assume_initialized` failed because the selected element is not fully initialized",
                        ).into());
                    }
                }
            }
            (AssumptionKind::Disjoint, anchors) if !anchors.is_empty() => {
                for &anchor in anchors {
                    let cell = self.local_cell(index, anchor)?;
                    let RuntimeValue::Reference(previous) = self.storage.value(cell)? else {
                        return Err(invalid().into());
                    };
                    self.validate_reference(previous)?;
                    // An empty slice keeps a descriptor but selects no cells.
                    let cells = previous
                        .elements
                        .as_deref()
                        .unwrap_or_else(|| std::slice::from_ref(&previous.target.cell));
                    if cells.iter().any(|cell| selected.footprint.contains(cell)) {
                        return Err(violated(
                            "`assume_disjoint` failed because the selections overlap",
                        )
                        .into());
                    }
                }
            }
            (AssumptionKind::Target, &[anchor]) => {
                let cell = self.local_cell(index, anchor)?;
                let RuntimeValue::Array(owner) = self.storage.value(cell)? else {
                    return Err(invalid().into());
                };
                // Moving a dynamic array handle preserves the backing allocation.
                if owner.allocation != selected.allocation {
                    return Err(violated(
                        "`assume_target` failed because the slice comes from a different array",
                    )
                    .into());
                }
            }
            _ => return Err(invalid().into()),
        }
        Ok(())
    }

    pub(super) fn execute_sequence(
        &mut self,
        kind: IntrinsicKind,
        index: usize,
        args: &[CallArgument],
        dest: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        use IntrinsicKind::*;
        let (arg, rest) = args
            .split_first()
            .ok_or_else(|| invalid("missing sequence"))?;
        let mut reference = self.take_reference_value(index, arg, span)?;
        let mut seq = SequenceRef::take(&mut reference, kind)?;
        let length = seq.cells.len() as u64;
        let mut number = |arg| self.intrinsic_usize(index, arg, span);
        match (kind, rest) {
            (StridedLen | StridedStride | LaneCount, []) => {
                let n = match kind {
                    StridedLen => length,
                    StridedStride => seq.source.stride,
                    _ => seq
                        .source
                        .lanes
                        .ok_or_else(|| invalid("expected a lane set"))?,
                };
                self.end_reference(reference.holder, &reference.loans);
                let value = IntegerValue::from_u128(IntType::Usize, n.into());
                return self.install_simple(dest, RuntimeValue::Integer(value), span);
            }
            (Strided | StridedMut, [offset, step]) => {
                seq.select(number(offset)?, length, number(step)?, span)?;
            }
            (StridedSelect | StridedSelectMut, [start, end, step]) => {
                seq.select(number(start)?, number(end)?, number(step)?, span)?;
            }
            (StridedSlice | StridedSliceMut, [start, count]) => {
                let start = number(start)?;
                let count = number(count)?;
                if count > 1 && seq.source.stride != 1 {
                    return Err(bounds(span, "selected elements are not contiguous"));
                }
                let end = start
                    .checked_add(count)
                    .ok_or_else(|| bounds(span, "slice end exceeds the view length"))?;
                seq.select(start, end, 1, span)?;
                seq.source.stride = 1;
            }
            (LanesMut, [width]) => {
                let width = number(width)?;
                if width == 0 {
                    return Err(bounds(span, "lane count must be positive"));
                }
                seq.source.stride = width;
                seq.source.lanes = Some(width);
            }
            (SplitAt | SplitStrided, [at]) => {
                let parts = seq.split_at(number(at)?, span)?;
                return self.install_split(reference, parts, dest, span);
            }
            (SplitLane, []) => {
                let parts = seq.split_lane(span)?;
                return self.install_split(reference, parts, dest, span);
            }
            _ => return Err(invalid("invalid sequence operation")),
        }
        reference.target.cell = self.sequence_anchor(&seq)?;
        reference.length = Some(seq.cells.len() as u64);
        reference.elements = Some(seq.cells);
        reference.source = Some(seq.source);
        self.install_simple(dest, RuntimeValue::Reference(reference), span)
    }

    fn install_split(
        &mut self,
        source: ReferenceValue,
        (prefix, suffix): (SequenceRef, SequenceRef),
        dest: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let (left, right) = self
            .tuple2_types(dest.ty)
            .ok_or_else(|| invalid("split destination is not a pair"))?;
        let parents: BTreeSet<_> = source.loans.iter().copied().collect();
        let a = self.slice_reference(prefix, parents.clone(), Some(LoanOutput::SplitPrefix))?;
        let b = self.slice_reference(suffix, parents, Some(LoanOutput::SplitSuffix))?;
        self.end_reference(source.holder, &source.loans);
        self.install_tuple2(
            dest,
            RuntimeValue::Reference(a),
            RuntimeValue::Reference(b),
            left,
            right,
            span,
        )
    }

    pub(super) fn sequence_anchor(&mut self, seq: &SequenceRef) -> ExecResult<CellId> {
        match seq.cells.first() {
            Some(first) => Ok(*first),
            None => self.empty_slice_handle(&seq.source, seq.allocation, seq.element_ty),
        }
    }
}
