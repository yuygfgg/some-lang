//! The `some-lang` compiler library.
//!
//! M0 exposes frozen contracts only: typed identities, source management,
//! structured diagnostics, deterministic arenas, the type-representation
//! foundation, and the CLI/dump surface.

pub mod analysis;
pub mod diagnostic;
pub mod driver;
pub mod dump;
pub mod frontend;
pub mod ids;
pub mod mir;
pub mod native;
pub mod runtime;
pub mod source;
pub mod support;
pub mod types;
pub mod validation;

pub use driver::{
    analyze_main, check_main, compile_file, compile_source, dump_analysis, dump_analysis_named,
    dump_program, dump_schema, execute_checked, AnalysisReport, CheckedProgram, CompiledProgram,
    DumpError,
};
pub use mir::{finalize_program, FinalizeOutput};
pub use validation::{
    check_correspondence, check_observation, observe, ConcreteObservation, CorrespondenceReport,
    Mismatch, MismatchKind, RoleInterpretation,
};
