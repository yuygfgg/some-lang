//! Owned byte transport for the services supplied by an expansion driver.
use super::*;

/// One execution's host environment. Requests are copied out before a
/// service runs. Neither side receives a pointer to the other's storage.
pub trait HostServices {
    /// An error ends execution. Recoverable service errors travel in the reply.
    fn exchange(&mut self, request: &[u8]) -> Result<Vec<u8>, String>;
}

impl Machine<'_> {
    pub(super) fn host_exchange(
        &mut self,
        index: usize,
        arguments: &[crate::mir::CallArgument],
        destination: &PlaceRef,
        span: Span,
    ) -> ExecResult<()> {
        let invalid = || RuntimeError::new(RuntimeErrorKind::TypeMismatch, "invalid host exchange");
        let [argument] = arguments else {
            return Err(invalid().into());
        };
        let element_ty = self.u8_type_id()?;
        if self.intrinsic_element_type(destination.ty, &[]) != Some(element_ty) {
            return Err(invalid().into());
        }
        let request =
            self.consume_intrinsic_argument(index, argument, span, |machine, value| {
                let RuntimeValue::Reference(reference) = value else {
                    return Err(invalid().into());
                };
                machine.validate_byte_access(reference, RefMode::Shared)?;
                machine.reference_byte_sequence(reference, "invalid host request")
            })?;
        let host = self.services.as_mut().ok_or_else(|| {
            RuntimeError::new(
                RuntimeErrorKind::HostService,
                "compiler services unavailable",
            )
        })?;
        let bytes = host
            .exchange(&request)
            .map_err(|e| RuntimeError::new(RuntimeErrorKind::HostService, e))?;
        let allocation = self
            .storage
            .allocate_allocation(AllocationKind::ArrayBacking, Some(destination.cell))?;
        let elements = self.allocate_bytes(allocation, &bytes)?;
        let length = elements.len() as u64;
        self.trace.push(TraceEvent::ArrayAllocation {
            allocation,
            handle: destination.cell,
            length,
            capacity: length,
        });
        self.install_simple(
            destination,
            RuntimeValue::Array(ArrayHandle {
                allocation,
                elements,
                element_ty,
                capacity: length,
            }),
            span,
        )
    }
}
