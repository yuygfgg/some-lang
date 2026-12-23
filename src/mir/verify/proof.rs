//! Check marker identity and the dominance of each condition's start.

use super::{Issue, OperationKind, TypedBody};
use crate::ids::{ProgramPoint, ProofSiteId, SourceRef};
use std::collections::BTreeMap;

#[derive(Default)]
struct Site {
    bare: bool,
    start: Option<(ProgramPoint, SourceRef)>,
    check: Option<(ProgramPoint, SourceRef)>,
}

pub(super) fn verify(body: &TypedBody, issues: &mut Vec<Issue>) {
    let mut sites = BTreeMap::<ProofSiteId, Site>::new();
    for (block, data) in body.iter_blocks() {
        for (i, op) in data.operations.iter().enumerate() {
            let (id, marker) = match op.kind {
                OperationKind::ProofStart { site, kind } => {
                    let markers = sites.entry(site).or_default();
                    markers.bare = kind == crate::mir::ProofKind::Marker;
                    (site, &mut markers.start)
                }
                OperationKind::ProofAssert { site, .. } => {
                    (site, &mut sites.entry(site).or_default().check)
                }
                _ => continue,
            };
            if marker
                .replace((ProgramPoint::new(block, i as u32), op.source))
                .is_some()
            {
                issues.push(Issue::new(
                    op.source,
                    format!("duplicate marker for proof site {id}"),
                ));
            }
        }
    }
    for (id, site) in sites {
        // A bare marker has no condition. A diverging condition also
        // has a start but no normal value to check.
        let Some((check, source)) = site.check else {
            continue;
        };
        let Some((start, origin)) = site.start else {
            issues.push(Issue::new(
                source,
                format!("missing start for proof site {id}"),
            ));
            continue;
        };
        if site.bare {
            issues.push(Issue::new(
                source,
                format!("bare marker {id} cannot have a condition"),
            ));
        }
        if source != origin {
            issues.push(Issue::new(
                source,
                format!("proof site {id} has inconsistent source locations"),
            ));
        }
        if !dominates(body, start, check) {
            issues.push(Issue::new(
                source,
                format!("proof site {id} can bypass its start"),
            ));
        }
    }
}

fn dominates(body: &TypedBody, start: ProgramPoint, check: ProgramPoint) -> bool {
    if start.block == check.block {
        return start.operation < check.operation;
    }
    // A path to the check after removing the start block is a bypass.
    !crate::mir::visit::reaches_without(&body.blocks, body.entry, check.block, start.block)
}
