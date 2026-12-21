//! Host the Lean machine and its proof checker inside the compiler.
//! Every object is created, consumed and released on the same calling thread.

mod abi;
#[cfg(test)]
mod bench;
mod callable;
mod capture;
mod compare;
mod foreign;
mod layout;
mod modules;
mod proof;

pub(crate) use modules::{check_proofs, Check};
pub(crate) use proof::templates::{templates, ProofAction};
pub(crate) use proof::{proof_entry, verify};

use crate::driver::{build_runtime_program, CheckedProgram};
use crate::ids::{BlockId, Span};

#[derive(Debug)]
pub enum RunError {
    Unsupported(String),
    Aborted(Span, String),
    Limit(Span, String),
    Stalled(Span),
    Fault(Span, String),
}

impl From<String> for RunError {
    fn from(message: String) -> Self {
        Self::Unsupported(message)
    }
}

/// Execute the checked entry with Lean. Unsupported operations are diagnosed
/// before execution. The Rust interpreter is never a fallback.
pub fn execute(checked: &CheckedProgram, fuel: u64) -> Result<(), RunError> {
    abi::initialize()?;
    let program = &checked.program;
    let root = program.body_of[&capture::select(program, "main")?];
    let mut runtime = build_runtime_program(program);
    let image = capture::compile(program, &mut runtime, root)?;
    let report = abi::interpret(image.value, fuel);
    let code = report.code();
    if code == 0 {
        return Ok(());
    }
    let (function, block, op) = report.point();
    let span = image
        .indices
        .iter()
        .find(|(_, instances)| instances.values().any(|&i| i == function))
        .and_then(|(body, _)| runtime.body(*body))
        .and_then(|body| body.block(BlockId::from_u32(block as u32)))
        .map(|bb| {
            bb.operations
                .get(op)
                .map_or(bb.terminator.source, |i| i.source)
                .primary
        })
        .unwrap_or_else(|| Span::empty(program.file, 0));
    let message = abi::report_message(report).text();
    Err(match code {
        2 => RunError::Limit(span, message),
        3 => RunError::Aborted(span, message),
        5 => RunError::Stalled(span),
        _ => RunError::Fault(span, message),
    })
}

/// Compare the Rust and sequential Lean interpreters at each instruction.
pub fn compare(checked: &CheckedProgram, fuel: u32) -> Result<String, String> {
    abi::initialize()?;
    let program = &checked.program;
    let root = program.body_of[&capture::select(program, "main")?];
    let mut runtime = build_runtime_program(program);
    let image = capture::compile(program, &mut runtime, root)?;
    let args = abi::text_arguments(abi::list(std::iter::empty()));
    let result = compare::run(&mut runtime, image, args, fuel)?;
    Ok(abi::report(result).result()?.text())
}
