//! The `some-lang` compiler library.
//!
//! The driver checks source programs and passes typed MIR to the interpreter
//! or native backend.

pub mod analysis;
pub mod diagnostic;
pub mod driver;
pub mod dump;
pub mod frontend;
pub mod ids;
pub mod lean;
pub mod mir;
pub mod native;
mod package;
pub mod runtime;
pub mod source;
pub mod support;
pub mod types;
pub mod validation;

pub use driver::{
    analyze_main, check_main, compile_file, compile_source, dump_analysis, dump_analysis_named,
    dump_program, dump_schema, execute_checked, execute_checked_with_inputs, AnalysisReport,
    CheckedProgram, CompiledProgram, DumpError,
};
pub use mir::{finalize_program, FinalizeOutput};
pub use validation::{
    check_correspondence, check_observation, observe, ConcreteObservation, CorrespondenceReport,
    Mismatch, MismatchKind, RoleInterpretation,
};
