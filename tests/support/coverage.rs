//! Inspect the coverage facts produced by the analysis.

use std::collections::{BTreeMap, BTreeSet};

use crate::program::compile;
use some_lang::analysis::{AnalysisLimits, GroupMask, MustFact};
use some_lang::driver::{analyze_main, AnalysisReport, CompiledProgram};
use some_lang::ids::{BodyId, DomainPortId, ProgramPoint};

pub fn analyze(name: &str, text: &str) -> AnalysisReport {
    let program = compile(name, text);
    analyze_main(&program, &AnalysisLimits::default())
        .unwrap_or_else(|diagnostics| panic!("expected a complete analysis, got {diagnostics:?}"))
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct CoverFact {
    pub body: BodyId,
    pub point: ProgramPoint,
    pub port: DomainPortId,
    pub mask: GroupMask,
}

pub fn cover_facts(report: &AnalysisReport) -> BTreeSet<CoverFact> {
    let mut facts = BTreeSet::new();
    for (_, context) in report.analysis.contexts.iter() {
        for (point, state) in &context.nodes {
            for (_, base) in state.iter() {
                let Some(must) = base.must() else {
                    continue;
                };
                for fact in must.iter() {
                    if let MustFact::Covers(port, mask) = fact {
                        facts.insert(CoverFact {
                            body: context.key().body,
                            point: *point,
                            port,
                            mask,
                        });
                    }
                }
            }
        }
    }
    facts
}

pub fn main_body(report: &AnalysisReport) -> BodyId {
    report
        .analysis
        .contexts
        .get(report.root)
        .expect("root context")
        .key()
        .body
}

pub fn body_ids_by_name(program: &CompiledProgram) -> BTreeMap<String, BodyId> {
    let mut names = BTreeMap::new();
    for (definition, name) in &program.def_name {
        if let Some(body) = program.body_of.get(definition) {
            names.insert(name.clone(), *body);
        }
    }
    names
}

pub fn body_cover_masks(report: &AnalysisReport, body: BodyId) -> BTreeSet<GroupMask> {
    cover_facts(report)
        .into_iter()
        .filter(|fact| fact.body == body)
        .map(|fact| fact.mask)
        .collect()
}
