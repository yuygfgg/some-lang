//! Inspect the compiler's results for this revision. A request never starts
//! another execution, even for a transformation with observable side effects.

use std::{borrow::Cow, collections::BTreeMap, path::Path};

use lsp_types::{Position, Range};
use some_lang::{
    driver::editor::{Expansion, Report, ENTRY},
    frontend::parser::{Category, Header, Site},
    ids::{FileId, Span},
};

use crate::{features::Snapshot, positions, symbols::Kind};

pub struct Transformations {
    sites: Vec<Site>,
    results: BTreeMap<Span, Expansion>,
    document: Option<FileId>,
}

pub struct Preview<'a> {
    pub name: &'a str,
    pub text: Cow<'a, str>,
    pub range: Range,
}

impl Transformations {
    pub fn from_report(report: &mut Report) -> Self {
        Self {
            sites: std::mem::take(&mut report.sites),
            results: std::mem::take(&mut report.expansions),
            document: report.expanded_document(),
        }
    }

    pub fn header_at(&self, byte: u32) -> Option<&Header> {
        self.sites
            .iter()
            .flat_map(|s| &s.headers)
            .filter(|h| (h.span.start..=h.span.end).contains(&byte))
            .max_by_key(|h| h.span.start)
    }

    fn site_at(&self, byte: u32) -> Option<&Site> {
        self.sites
            .iter()
            .filter(|s| (s.span.start..=s.span.end).contains(&byte))
            .min_by_key(|s| (s.span.end == byte, s.span.len()))
    }
}

impl Snapshot {
    pub fn in_item_input(&self, position: Position) -> bool {
        positions::offset(self.file(), position).is_some_and(|byte| {
            self.transformations.sites.iter().any(|site| {
                site.category == Category::Item
                    && (site.input.start..=site.input.end).contains(&byte)
            })
        })
    }

    pub fn resolves_header(&self, position: Position) -> bool {
        positions::offset(self.file(), position)
            .and_then(|byte| self.transformations.header_at(byte))
            .is_some_and(|h| h.name.is_some())
            && self
                .symbol_at(position)
                .is_some_and(|(s, _)| s.kind == Kind::Function)
    }

    pub fn expansion(&self, position: Option<Position>) -> Option<Preview<'_>> {
        let transforms = &self.transformations;
        let Some(position) = position else {
            // Only the compiler's final snapshot represents the complete file.
            let file = self.file();
            return Some(Preview {
                name: Path::new(file.name()).file_name()?.to_str()?,
                text: Cow::Borrowed(self.sources.text(transforms.document?)?),
                range: positions::range(file, Span::new(ENTRY, 0, file.len() as u32))?,
            });
        };

        let byte = positions::offset(self.file(), position)?;
        let site = transforms.site_at(byte)?;
        // A cursor in the input selects the complete stack. A cursor on a
        // header shows the state just after that step, including added items.
        let selected = site
            .headers
            .iter()
            .rposition(|h| (h.span.start..=h.span.end).contains(&byte))
            .unwrap_or(site.headers.len() - 1);
        let mut primary = self.sources.span_text(site.input)?;
        let mut items = Vec::new();
        for header in &site.headers[..=selected] {
            let output = transforms.results.get(&header.expression)?;
            if let Some(replacement) = &output.replacement {
                primary = replacement;
            }
            items.extend(output.items.iter().map(String::as_str));
        }
        let mut text = Cow::Borrowed(primary);
        for item in items {
            if !text.is_empty() {
                text.to_mut().push_str("\n\n");
            }
            text.to_mut().push_str(item);
        }
        let header = site.headers[selected];
        Some(Preview {
            name: header
                .name
                .and_then(|span| self.sources.span_text(span))
                .unwrap_or("transformation"),
            text,
            range: positions::range(self.file(), site.span)?,
        })
    }

    pub fn append_expansion_preview(&self, position: Position, hover: &mut String) {
        let Some(result) = self.expansion(Some(position)) else {
            return;
        };
        // Keep large tables and generated constants out of the hover popup.
        let text = result.text.trim();
        if text.is_empty() {
            return;
        }
        hover.push_str("\n\n// Expansion\n");
        let start = hover.len();
        let mut lines = 0;
        for ch in text.chars() {
            if hover.len() - start >= 600 || lines >= 8 {
                hover.push_str("\n// …");
                break;
            }
            lines += usize::from(ch == '\n');
            hover.push(ch);
        }
    }
}
