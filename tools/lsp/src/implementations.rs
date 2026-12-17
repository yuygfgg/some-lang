//! File IDs belong to one compilation. Use the defining path and operation
//! name to join results from open documents that import the same interface.

use std::collections::{BTreeMap, BTreeSet};

use lsp_types::{Location, Position};
use some_lang::{
    driver::editor::Report,
    frontend::ast::ItemKind,
    ids::{FileId, Span},
};

use crate::{features::Snapshot, symbols::Kind};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Interface {
    module: Option<String>,
    name: String,
}

#[derive(Default)]
pub struct Implementations {
    targets: BTreeMap<Interface, BTreeSet<Span>>,
    selected: BTreeMap<Span, Span>,
    builtins: BTreeSet<FileId>,
}

impl Implementations {
    pub fn new(report: &Report) -> Self {
        let mut result = Self {
            builtins: report.builtins.clone(),
            ..Self::default()
        };
        let key = |(module, name): &(FileId, String)| Interface {
            module: report.sources.file_name(*module).map(str::to_owned),
            name: name.clone(),
        };
        for (id, targets) in &report.interfaces.implementations {
            result.targets.insert(
                key(id),
                targets
                    .iter()
                    .map(|&s| report.sources.original_span(s))
                    .collect(),
            );
        }
        for id in &report.builtins {
            for item in &report.parsed[id].items {
                if let ItemKind::Impl(imp) = &item.kind {
                    if let [name] = imp.interface.segments.as_slice() {
                        let id = Interface {
                            module: None,
                            name: name.name.clone(),
                        };
                        result.targets.entry(id).or_default().insert(name.name_span);
                    }
                }
            }
        }
        for (alias, members) in &report.interfaces.members {
            let targets = members
                .iter()
                .filter_map(|id| result.targets.get(&key(id)))
                .flatten()
                .copied()
                .collect();
            result.targets.insert(key(alias), targets);
        }
        for (&site, &target) in &report.interfaces.selected {
            if site.file == report.entry {
                let source = report.sources.original_span(site);
                if report.sources.span_text(site) == report.sources.span_text(source) {
                    result
                        .selected
                        .insert(source, report.sources.original_span(target));
                }
            }
        }
        result
    }
}

impl Snapshot {
    pub fn implementations<'a>(
        &self,
        position: Position,
        snapshots: impl Iterator<Item = &'a Snapshot>,
    ) -> Vec<Location> {
        let Some((symbol, token)) = self.symbol_at(position) else {
            return vec![];
        };
        // A named transformation is an ordinary function with its body at
        // the declaration. It has no separate interface implementation.
        if symbol.kind == Kind::Function && self.transformations.header_at(token.start).is_some() {
            return self.location(symbol.name_span).into_iter().collect();
        }
        if let Some(&target) = self.implementations.selected.get(&token) {
            return self.location(target).into_iter().collect();
        }
        let Some(name) = &symbol.interface else {
            return vec![];
        };
        let module = self
            .sources
            .file_name(symbol.module)
            .filter(|_| !self.implementations.builtins.contains(&symbol.module));
        let key = Interface {
            module: module.map(str::to_owned),
            name: name.clone(),
        };
        let mut targets = Vec::new();
        for snapshot in snapshots {
            if let Some(spans) = snapshot.implementations.targets.get(&key) {
                targets.extend(spans.iter().filter_map(|&span| snapshot.location(span)));
            }
        }
        targets.sort_by(|a, b| {
            (&a.uri, a.range.start, a.range.end).cmp(&(&b.uri, b.range.start, b.range.end))
        });
        targets.dedup();
        targets
    }
}
