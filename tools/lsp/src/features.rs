//! One checked revision backs every editor feature. Drop the full AST and MIR
//! after indexing so open documents retain only the data needed for queries.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use lsp_types::{
    CompletionItem, CompletionItemKind, Diagnostic, DiagnosticRelatedInformation,
    DiagnosticSeverity, DocumentSymbol, Hover, HoverContents, InlayHint, InlayHintKind,
    LanguageString, Location, MarkedString, NumberOrString, Position, Range, SymbolKind, Url,
};
use some_lang::{
    diagnostic::DiagnosticCode,
    driver::editor::{self, Report, ENTRY},
    frontend::{
        lexer::lex_with_comments,
        token::{Keyword, PrimitiveType, Token, TokenKind},
    },
    ids::Span,
    source::{SourceFile, SourceMap},
};

use crate::{
    expansion::Transformations,
    implementations::Implementations,
    index::Index,
    positions,
    symbols::{Kind, Symbol},
};

pub type Diagnostics = BTreeMap<Url, Vec<Diagnostic>>;

pub struct Snapshot {
    pub sources: SourceMap,
    pub tokens: Vec<Token>,
    pub comments: Vec<Span>,
    pub index: Index,
    pub transformations: Transformations,
    pub implementations: Implementations,
    pub diagnostics: Diagnostics,
    uris: BTreeMap<PathBuf, Url>,
}

impl Snapshot {
    pub fn check(
        path: &Path,
        buffers: &BTreeMap<PathBuf, String>,
        std_root: &Path,
        uris: BTreeMap<PathBuf, Url>,
        meta: editor::MetaMode,
    ) -> Self {
        let report = editor::check_with_meta(path, buffers, std_root, meta);
        Self::new(report, uris)
    }

    pub fn new(mut report: Report, uris: BTreeMap<PathBuf, Url>) -> Self {
        if report.entry != ENTRY {
            expose_copied_fragments(&mut report);
        }
        let mut snapshot = Self {
            implementations: Implementations::new(&report),
            index: Index::new(&report),
            transformations: Transformations::from_report(&mut report),
            sources: report.sources,
            tokens: report.tokens,
            comments: report.comments,
            diagnostics: BTreeMap::new(),
            uris,
        };
        for error in report.diagnostics {
            let Location { uri, range } = snapshot
                .location(error.primary)
                .or_else(|| snapshot.location(Span::empty(ENTRY, 0)))
                .expect("the open document has a file URI");
            let related: Vec<_> = error
                .related
                .into_iter()
                .filter_map(|label| {
                    Some(DiagnosticRelatedInformation {
                        location: snapshot.location(label.span)?,
                        message: label.label,
                    })
                })
                .collect();
            let mut message = error.message;
            for note in error.notes {
                message.push('\n');
                message.push_str(&note);
            }
            let severity = match error.code {
                DiagnosticCode::Internal(some_lang::diagnostic::InternalCode::NotImplemented) => {
                    DiagnosticSeverity::WARNING
                }
                _ => DiagnosticSeverity::ERROR,
            };
            snapshot
                .diagnostics
                .entry(uri)
                .or_default()
                .push(Diagnostic {
                    range,
                    severity: Some(severity),
                    message,
                    code: Some(NumberOrString::String(error.code.to_string())),
                    source: Some("some-lang".into()),
                    related_information: (!related.is_empty()).then_some(related),
                    ..Diagnostic::default()
                });
        }
        snapshot
    }

    pub fn file(&self) -> &SourceFile {
        self.sources.file(ENTRY).expect("open document")
    }

    pub(crate) fn location(&self, span: Span) -> Option<Location> {
        let file = self.sources.file(span.file)?;
        let path = Path::new(file.name());
        let uri = self
            .uris
            .get(path)
            .cloned()
            .or_else(|| Url::from_file_path(path).ok())?;
        Some(Location::new(uri, positions::range(file, span)?))
    }

    pub(crate) fn symbol_at(&self, position: Position) -> Option<(&Symbol, Span)> {
        let byte = positions::offset(self.file(), position)?;
        if let Some(header) = self.transformations.header_at(byte) {
            if let Some(name) = header.name {
                let symbol = self.index.transformer(&self.tokens, name)?;
                let span = if (name.start..=name.end).contains(&byte) {
                    name
                } else {
                    header.span
                };
                return Some((symbol, span));
            }
        }
        let i = self.tokens.partition_point(|t| t.span.end <= byte);
        // Prefer a name starting at the cursor, then a name ending there.
        for index in [Some(i), i.checked_sub(1)].into_iter().flatten() {
            let Some(token) = self.tokens.get(index) else {
                continue;
            };
            if token.span.start <= byte && byte <= token.span.end {
                if let Some(symbol) = self.index.resolve(&self.tokens, index) {
                    return Some((symbol, token.span));
                }
            }
        }
        None
    }

    pub fn hover(&self, position: Position) -> Option<Hover> {
        let (symbol, span) = self.symbol_at(position)?;
        let range = positions::range(self.file(), span)?;
        let mut value = String::new();
        if let Some(source) = self.sources.file(symbol.span.file) {
            let line = source.line_col(symbol.span.start)?.line;
            let mut first = line;
            while first > 0 && source.line_text(first - 1)?.trim_start().starts_with("//") {
                first -= 1;
            }
            for i in first..line {
                value.push_str(source.line_text(i)?.trim());
                value.push('\n');
            }
        }
        value.push_str(&symbol.detail);
        if self
            .transformations
            .header_at(span.start)
            .is_some_and(|h| h.name.is_some())
        {
            self.append_expansion_preview(position, &mut value);
        }
        Some(Hover {
            contents: HoverContents::Scalar(MarkedString::LanguageString(LanguageString {
                language: "some-lang".into(),
                value,
            })),
            range: Some(range),
        })
    }

    pub fn definition(&self, position: Position) -> Option<Location> {
        let offset = positions::offset(self.file(), position)?;
        let destination = match self.index.import_at(offset) {
            Some(target) => Span::empty(target, 0),
            None => self.symbol_at(position)?.0.name_span,
        };
        self.location(destination)
    }

    pub fn inlay_hints(&self, range: Range) -> Vec<InlayHint> {
        let mut hints = Vec::new();
        for binding in self.index.declarations().filter(|s| s.inferred_let) {
            let span = binding.name_span;
            // A synthesized name can map to a transformation header. Only
            // display hints on bindings that exist in the original document.
            if span.file != ENTRY || self.sources.span_text(span) != Some(&binding.name) {
                continue;
            }
            let (Some(ty), Some(position)) =
                (&binding.ty, positions::position(self.file(), span.end))
            else {
                continue;
            };
            if !(range.start..range.end).contains(&position) {
                continue;
            }
            hints.push(InlayHint {
                position,
                label: format!(": {ty}").into(),
                kind: Some(InlayHintKind::TYPE),
                text_edits: None,
                tooltip: None,
                padding_left: None,
                padding_right: None,
                data: None,
            });
        }
        hints.sort_by_key(|hint| hint.position);
        hints.dedup_by_key(|hint| hint.position);
        hints
    }

    pub fn completions(&self, position: Position) -> Vec<CompletionItem> {
        let Some(at) = positions::offset(self.file(), position) else {
            return Vec::new();
        };
        if self.comments.iter().any(|s| {
            s.start <= at
                && (at < s.end
                    || at == s.end
                        && self
                            .sources
                            .span_text(*s)
                            .is_some_and(|text| text.starts_with("//")))
        }) {
            return Vec::new();
        }
        let mut end = self.tokens.partition_point(|token| token.span.start < at);
        if let Some(last) = self.tokens[..end].last().filter(|t| t.span.end >= at) {
            match last.kind {
                TokenKind::Ident(_) | TokenKind::Keyword(_) | TokenKind::Primitive(_) => end -= 1,
                TokenKind::Str(_) | TokenKind::Fragment(_) if at < last.span.end => {
                    return Vec::new()
                }
                _ => {}
            }
        }
        let before = &self.tokens[..end];
        let mut seen = BTreeSet::new();
        let mut items = Vec::new();
        for symbol in self.index.candidates(before, at, None) {
            if seen.insert(&symbol.name) {
                items.push(CompletionItem {
                    label: symbol.name.clone(),
                    detail: Some(symbol.detail.clone()),
                    kind: Some(symbol.kind.completion()),
                    ..CompletionItem::default()
                });
            }
        }
        if !matches!(
            before.last().map(|t| &t.kind),
            Some(TokenKind::ColonColon | TokenKind::Dot)
        ) {
            let keywords = Keyword::ALL
                .iter()
                .map(|k| (k.as_str(), CompletionItemKind::KEYWORD));
            let types = PrimitiveType::ALL
                .iter()
                .map(|t| (t.as_str(), CompletionItemKind::STRUCT));
            items.extend(keywords.chain(types).map(|(label, kind)| CompletionItem {
                label: label.into(),
                kind: Some(kind),
                ..CompletionItem::default()
            }));
        }
        items
    }

    #[allow(deprecated)] // LSP retains the optional deprecated field for older clients.
    pub fn outline(&self) -> Vec<DocumentSymbol> {
        let mut top = Vec::new();
        let mut children = BTreeMap::<&str, Vec<DocumentSymbol>>::new();
        for s in self
            .index
            .declarations()
            .filter(|s| s.scope.is_none() && s.kind != Kind::Method)
        {
            let (Some(range), Some(selection_range)) = (
                positions::range(self.file(), s.span),
                positions::range(self.file(), s.name_span),
            ) else {
                continue;
            };
            let symbol = DocumentSymbol {
                name: s.name.clone(),
                detail: Some(s.detail.clone()),
                kind: s.kind.outline(),
                range,
                selection_range,
                children: None,
                tags: None,
                deprecated: None,
            };
            if let Some(owner) = s.owner.as_deref() {
                children.entry(owner).or_default().push(symbol);
            } else {
                top.push(symbol);
            }
        }
        top.sort_by_key(|s| s.range.start);
        for symbol in &mut top {
            if matches!(symbol.kind, SymbolKind::STRUCT | SymbolKind::ENUM) {
                symbol.children = children.remove(symbol.name.as_str()).map(|mut members| {
                    members.sort_by_key(|s| s.range.start);
                    members
                });
            }
        }
        top
    }
}

/// Recover the parts of a braced input that the transformation copied into
/// the program. A rewrite can keep a receiver and its operands while changing
/// the operator between them. Do not resolve discarded text or raw strings.
fn expose_copied_fragments(report: &mut Report) {
    let copies = report.sources.copied_spans(report.entry);
    let headers = report
        .sites
        .iter()
        .flat_map(|s| s.headers.iter().map(|h| h.span));
    let mut ranges: Vec<_> = copies
        .chain(headers)
        .filter(|s| s.file == ENTRY && !s.is_empty())
        .collect();
    ranges.sort_unstable();
    // Copies can overlap or occur more than once in the output.
    let mut visible: Vec<Span> = Vec::new();
    for range in ranges {
        if let Some(last) = visible.last_mut().filter(|s| s.end >= range.start) {
            last.end = last.end.max(range.end);
        } else {
            visible.push(range);
        }
    }
    for token in std::mem::take(&mut report.tokens) {
        let inner = match token.kind {
            TokenKind::Fragment(span) if span.start == token.span.start + 1 => span,
            _ => {
                report.tokens.push(token);
                continue;
            }
        };
        let start = visible.partition_point(|s| s.end <= inner.start);
        let end = visible.partition_point(|s| s.start < inner.end);
        if start >= end {
            report.tokens.push(token);
            continue;
        }
        let mut ranges = visible[start..end].iter().peekable();
        let text = report.sources.span_text(inner).expect("captured source");
        let (lexed, comments) = lex_with_comments(ENTRY, text);
        let shift = |s: Span| Span::new(ENTRY, s.start + inner.start, s.end + inner.start);
        for mut token in lexed.tokens {
            if token.kind != TokenKind::Eof {
                token.span = shift(token.span);
                while ranges.next_if(|s| s.end <= token.span.start).is_some() {}
                if !ranges
                    .peek()
                    .is_some_and(|s| s.start <= token.span.start && token.span.end <= s.end)
                {
                    token.kind = TokenKind::Fragment(token.span);
                }
                report.tokens.push(token);
            }
        }
        report.comments.extend(comments.into_iter().map(shift));
    }
    report.comments.sort_unstable();
}

impl Kind {
    fn completion(self) -> CompletionItemKind {
        use CompletionItemKind as Item;
        match self {
            Self::Namespace => Item::MODULE,
            Self::Function => Item::FUNCTION,
            Self::Method => Item::METHOD,
            Self::Struct => Item::STRUCT,
            Self::Enum => Item::ENUM,
            Self::EnumMember => Item::ENUM_MEMBER,
            Self::Interface => Item::INTERFACE,
            Self::Property => Item::FIELD,
            Self::TypeParameter => Item::TYPE_PARAMETER,
            Self::Parameter | Self::Variable => Item::VARIABLE,
        }
    }

    fn outline(self) -> SymbolKind {
        match self {
            Self::Namespace => SymbolKind::MODULE,
            Self::Function => SymbolKind::FUNCTION,
            Self::Method => SymbolKind::METHOD,
            Self::Struct => SymbolKind::STRUCT,
            Self::Enum => SymbolKind::ENUM,
            Self::EnumMember => SymbolKind::ENUM_MEMBER,
            Self::Interface => SymbolKind::INTERFACE,
            Self::Property => SymbolKind::FIELD,
            Self::TypeParameter => SymbolKind::TYPE_PARAMETER,
            Self::Parameter | Self::Variable => SymbolKind::VARIABLE,
        }
    }
}
