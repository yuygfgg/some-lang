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
    diagnostic::{
        AssumptionBinding, CheckEvidence, CheckOutcome, DiagnosticCode, Requirement,
        UnsafeSuggestion,
    },
    driver::editor::{self, Report, ENTRY},
    frontend::token::{Keyword, PrimitiveType, Token, TokenKind},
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
    pub law_inputs: BTreeSet<PathBuf>,
    law_imports: BTreeMap<Span, PathBuf>,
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
        let mut snapshot = Self {
            implementations: Implementations::new(&report),
            index: Index::new(&report),
            transformations: Transformations::from_report(&mut report),
            sources: report.sources,
            tokens: report.tokens,
            comments: report.comments,
            diagnostics: BTreeMap::new(),
            law_inputs: report.law_inputs,
            law_imports: report.law_imports,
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
            let mut data = serde_json::Map::new();
            if let Some(check) = error.evidence {
                data.insert("capabilityCheck".into(), snapshot.capability_check(&check));
            }
            if let Some(suggestion) = error.suggestion {
                if let Some(review) = snapshot.unsafe_suggestion(&suggestion) {
                    message.push_str(&format!("\nunsafe: {suggestion}"));
                    data.insert("unsafeSuggestion".into(), review);
                }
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
                    data: (!data.is_empty()).then_some(data.into()),
                    ..Diagnostic::default()
                });
        }
        snapshot
    }

    /// Expose the cause independently of whether the user can supply a fact.
    /// Use public source locations. MIR local IDs are private to this revision.
    fn capability_check(&self, check: &CheckEvidence<Span>) -> serde_json::Value {
        use serde_json::json;
        use Requirement::*;
        let outcome = match check.outcome {
            CheckOutcome::Violated => "violated",
            CheckOutcome::Unproven => "unproven",
            CheckOutcome::Unresolved => "unresolved",
            CheckOutcome::Unsupported => "unsupported",
        };
        let mut data = json!({ "outcome": outcome });
        let requirement = match &check.requirement {
            Disjoint { anchors } => {
                let holders: Vec<_> = anchors.iter().map(|&span| self.location(span)).collect();
                data["anchors"] = json!(holders);
                "disjoint"
            }
            Target { candidates } => {
                let owners: Vec<_> = candidates.iter().map(|&span| self.location(span)).collect();
                data["candidates"] = json!(owners);
                "target"
            }
            ElementInitialized { previous } => {
                if let Some(span) = previous {
                    data["previous"] = json!(self.location(*span));
                }
                "elementInitialized"
            }
            Assumption { kind } => {
                data["assumption"] = json!(kind.name());
                "assumption"
            }
            NoConflictingLoan => "noConflictingLoan",
            LiveDescriptor => "liveDescriptor",
            ReadPermission => "readPermission",
            WritePermission => "writePermission",
            Initialized => "initialized",
            Ownership => "ownership",
            Copyable => "copyable",
            AddressStable => "addressStable",
            CallSignature => "callSignature",
            VacancyContract => "vacancyContract",
            Restoration => "restoration",
            Capture => "capture",
            Generator => "generator",
            SameSource => "sameSource",
            SeparateGroups => "separateGroups",
            RowsRetained => "rowsRetained",
            Coverage => "coverage",
            Join => "join",
            Publication => "publication",
            ThreadSafety => "threadSafety",
            Destructor => "destructor",
            Transfer => "transfer",
        };
        data["requirement"] = json!(requirement);
        data
    }

    /// Supply review metadata only. An assumption is never a mechanical fix.
    fn unsafe_suggestion(&self, suggestion: &UnsafeSuggestion) -> Option<serde_json::Value> {
        let names = |bindings: &[AssumptionBinding]| {
            bindings
                .iter()
                .map(|binding| {
                    Some(serde_json::json!({
                        "name": binding.name,
                        "declaration": self.location(binding.declaration)?,
                    }))
                })
                .collect::<Option<Vec<_>>>()
        };
        let additional = suggestion
            .additional
            .iter()
            .map(|clause| {
                Some(serde_json::json!({
                    "kind": clause.kind.name(),
                    "bindings": names(&clause.bindings)?,
                }))
            })
            .collect::<Option<Vec<_>>>()?;
        let previews = suggestion
            .previews
            .iter()
            .map(|preview| {
                Some(serde_json::json!({
                    "bindings": names(&preview.bindings)?,
                    "otherFailingOperations": preview.other_failing_operations,
                }))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(serde_json::json!({
            "kind": suggestion.kind.name(),
            "additional": additional,
            "location": self.location(suggestion.span)?,
            "replacement": suggestion.replacement,
            "obligation": suggestion.obligation,
            "requiresReview": true,
            "previews": previews,
        }))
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
        let operator = self.index.operator_at(byte);
        if operator.is_some_and(|(_, span)| byte < span.end) {
            return operator;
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
        operator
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
        if let Some((_, path)) = self
            .law_imports
            .iter()
            .find(|(span, _)| (span.start..span.end).contains(&offset))
        {
            return Some(Location::new(
                Url::from_file_path(path).ok()?,
                Range::default(),
            ));
        }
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
            Some(TokenKind::ColonColon | TokenKind::Dot | TokenKind::Hash)
        ) {
            let keywords = Keyword::ALL
                .iter()
                .map(|k| k.as_str())
                .chain(self.index.proofs.completions(at).iter().copied())
                .map(|k| (k, CompletionItemKind::KEYWORD));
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
            if matches!(
                symbol.kind,
                SymbolKind::STRUCT | SymbolKind::ENUM | SymbolKind::FUNCTION
            ) {
                symbol.children = children.remove(symbol.name.as_str()).map(|mut members| {
                    members.sort_by_key(|s| s.range.start);
                    members
                });
            }
        }
        top
    }
}

impl Kind {
    fn completion(self) -> CompletionItemKind {
        use CompletionItemKind as Item;
        match self {
            Self::Namespace | Self::LawNamespace => Item::MODULE,
            Self::Law => Item::INTERFACE,
            Self::Marker { .. } => Item::REFERENCE,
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
            Self::Namespace | Self::LawNamespace => SymbolKind::MODULE,
            Self::Law => SymbolKind::INTERFACE,
            Self::Marker { .. } => SymbolKind::KEY,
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
