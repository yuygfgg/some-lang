//! Lower source fixtures and inspect their draft or finalized MIR.

use std::collections::BTreeMap;

use some_lang::frontend::parse_source;
use some_lang::ids::{BodyId, DefId};
use some_lang::mir::body::TypedBody;
use some_lang::mir::{
    finalize_program, lower_program, ConstantPool, FinalizeOutput, LowerOutput, SignatureTable,
};
use some_lang::source::SourceMap;
use some_lang::types::definitions::Definitions;
use some_lang::types::TypeInterner;

pub struct Drafted {
    pub output: LowerOutput,
    pub definitions: Definitions,
    pub types: TypeInterner,
}

pub struct Finalized {
    pub output: FinalizeOutput,
    pub definitions: Definitions,
    pub types: TypeInterner,
    body_of: BTreeMap<DefId, BodyId>,
}

pub fn draft(text: &str) -> Drafted {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file("lowering.lang", text)
        .expect("source file");
    let parsed = parse_source(file, text);
    assert!(
        parsed.diagnostics.is_empty(),
        "unexpected parse diagnostics: {:?}",
        parsed.diagnostics
    );
    let collected = Definitions::collect(&parsed.file);
    assert!(
        collected.diagnostics.is_empty(),
        "unexpected collection diagnostics: {:?}",
        collected.diagnostics
    );
    let mut definitions = collected.definitions;
    let mut types = collected.types;
    let mut signatures = SignatureTable::new();
    let mut constants = ConstantPool::new();
    let output = lower_program(
        &parsed.file,
        &mut definitions,
        &mut types,
        &mut signatures,
        &mut constants,
    );
    Drafted {
        output,
        definitions,
        types,
    }
}

pub fn finalized(text: &str) -> Finalized {
    let drafted = draft(text);
    assert!(
        drafted.output.is_ok(),
        "unexpected lowering diagnostics: {:?}",
        drafted.output.diagnostics
    );
    let body_of = drafted.output.program.body_of.clone();
    let mut types = drafted.types;
    let output = finalize_program(drafted.output.program, &mut types, &drafted.definitions);
    assert!(
        output.diagnostics.is_empty(),
        "unexpected finalization diagnostics: {:?}",
        output.diagnostics
    );
    Finalized {
        output,
        definitions: drafted.definitions,
        types,
        body_of,
    }
}

impl Finalized {
    pub fn body_id(&self, name: &str) -> BodyId {
        let def = self
            .definitions
            .value(name)
            .unwrap_or_else(|| panic!("missing value {name}"))
            .def_id;
        *self
            .body_of
            .get(&def)
            .unwrap_or_else(|| panic!("missing body for {name}"))
    }

    pub fn body_by_id(&self, id: BodyId) -> &TypedBody {
        self.output
            .bodies
            .iter()
            .find(|body| body.id == id)
            .unwrap_or_else(|| panic!("missing typed body {id}"))
    }

    pub fn body(&self, name: &str) -> &TypedBody {
        self.body_by_id(self.body_id(name))
    }
}
