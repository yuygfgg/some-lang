//! Structured diagnostics and deterministic rendering.
//!
//! Diagnostics are values. No library function prints, exits, or chooses an
//! exit code. `main` renders them and maps the driver's structured outcome to a
//! process status.

use std::fmt;

use crate::ids::Span;
use crate::mir::AssumptionKind;
use crate::source::{LineColumn, SourceFile, SourceMap};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RenderSource(crate::ids::FileId, String);

impl fmt::Display for RenderSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.1)
    }
}

/// Top-level diagnostic classes required by the implementation plan.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DiagnosticCode {
    Syntax(SyntaxCode),
    Type(TypeCode),
    Capability(CapabilityCode),
    Proof(ProofCode),
    ResourceLimit(ResourceLimitCode),
    Internal(InternalCode),
}

impl DiagnosticCode {
    /// Stable short code used in text and snapshots.
    pub const fn code(self) -> &'static str {
        match self {
            DiagnosticCode::Syntax(code) => code.code(),
            DiagnosticCode::Type(code) => code.code(),
            DiagnosticCode::Capability(code) => code.code(),
            DiagnosticCode::Proof(code) => code.code(),
            DiagnosticCode::ResourceLimit(code) => code.code(),
            DiagnosticCode::Internal(code) => code.code(),
        }
    }
}

impl fmt::Display for DiagnosticCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SyntaxCode {
    UnexpectedToken,
    UnterminatedComment,
    InvalidEscape,
    MalformedLiteral,
    InvalidUtf8,
}

impl SyntaxCode {
    pub const fn code(self) -> &'static str {
        match self {
            SyntaxCode::UnexpectedToken => "S001",
            SyntaxCode::UnterminatedComment => "S002",
            SyntaxCode::InvalidEscape => "S003",
            SyntaxCode::MalformedLiteral => "S004",
            SyntaxCode::InvalidUtf8 => "S005",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeCode {
    Mismatch,
    UnknownName,
    ArityMismatch,
    InvalidConversion,
    MissingMain,
}

impl TypeCode {
    pub const fn code(self) -> &'static str {
        match self {
            TypeCode::Mismatch => "T001",
            TypeCode::UnknownName => "T002",
            TypeCode::ArityMismatch => "T003",
            TypeCode::InvalidConversion => "T004",
            TypeCode::MissingMain => "T005",
        }
    }
}

/// Stable capability diagnostic categories. Classify the failed requirement
/// at the check site so that wording and source labels can change independently.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CapabilityCode {
    MissingPermission,
    SurvivingDependency,
    InvalidTransfer,
    UninitializedValue,
    UseAfterMove,
    UseAfterDrop,
    PartialInitialization,
    ConflictingBorrow,
    InvalidatedDestination,
    VacancyViolation,
    ConsumedCapture,
    GeneratorBorrow,
    InvalidRowView,
    UnjoinedTask,
    InvalidClaim,
    ThreadSafety,
    DestructorRestriction,
    FalseAssumption,
}

impl CapabilityCode {
    pub const fn code(self) -> &'static str {
        match self {
            CapabilityCode::MissingPermission => "C001",
            CapabilityCode::SurvivingDependency => "C002",
            CapabilityCode::InvalidTransfer => "C003",
            CapabilityCode::UninitializedValue => "C004",
            CapabilityCode::UseAfterMove => "C005",
            CapabilityCode::UseAfterDrop => "C006",
            CapabilityCode::PartialInitialization => "C007",
            CapabilityCode::ConflictingBorrow => "C008",
            CapabilityCode::InvalidatedDestination => "C009",
            CapabilityCode::VacancyViolation => "C010",
            CapabilityCode::ConsumedCapture => "C011",
            CapabilityCode::GeneratorBorrow => "C012",
            CapabilityCode::InvalidRowView => "C013",
            CapabilityCode::UnjoinedTask => "C014",
            CapabilityCode::InvalidClaim => "C015",
            CapabilityCode::ThreadSafety => "C016",
            CapabilityCode::DestructorRestriction => "C017",
            CapabilityCode::FalseAssumption => "C018",
        }
    }
}

/// The specific question that failed at a capability check. The solver uses
/// local IDs. A published diagnostic uses the declaration spans instead.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Requirement<T> {
    /// The new selection must be separate from each earlier borrow.
    Disjoint {
        anchors: Vec<T>,
    },
    /// Exactly one candidate must back the selected access.
    Target {
        candidates: Vec<T>,
    },
    /// The selected element must contain a value at this access. An earlier
    /// index can identify a possible vacancy when the move occurred locally.
    ElementInitialized {
        previous: Option<Span>,
    },
    Assumption {
        kind: AssumptionKind,
    },
    NoConflictingLoan,
    LiveDescriptor,
    ReadPermission,
    WritePermission,
    Initialized,
    Ownership,
    Copyable,
    AddressStable,
    CallSignature,
    VacancyContract,
    Restoration,
    Capture,
    Generator,
    SameSource,
    SeparateGroups,
    RowsRetained,
    Coverage,
    Join,
    Publication,
    ThreadSafety,
    Destructor,
    Transfer,
}

/// A failed proof and an observed violation require different remedies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckOutcome {
    Violated,
    Unproven,
    Unresolved,
    Unsupported,
}

/// Evidence for explaining one check. This is never an input to analysis.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckEvidence<T> {
    pub requirement: Requirement<T>,
    pub outcome: CheckOutcome,
}

impl<T> CheckEvidence<T> {
    pub fn new(requirement: Requirement<T>, outcome: CheckOutcome) -> Self {
        Self {
            requirement,
            outcome,
        }
    }
}

/// A named operand of an assumption in the original source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumptionBinding {
    pub declaration: Span,
    pub name: String,
}

/// An additional claim required at the same access in every preview.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumptionClause {
    pub kind: AssumptionKind,
    pub bindings: Vec<AssumptionBinding>,
}

/// Effect of replaying one complete claim. Separation checks all bindings
/// together. A target names one owner. An element check needs no binding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumptionPreview {
    pub bindings: Vec<AssumptionBinding>,
    pub other_failing_operations: usize,
}

impl AssumptionPreview {
    pub(crate) fn binding_names(&self) -> String {
        self.bindings
            .iter()
            .map(|b| b.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// A manual edit for an explicit access. For a target choice, `replacement`
/// contains an owner placeholder and `previews` lists all eligible bindings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsafeSuggestion {
    pub kind: AssumptionKind,
    pub additional: Vec<AssumptionClause>,
    pub span: Span,
    pub replacement: String,
    pub obligation: String,
    pub previews: Vec<AssumptionPreview>,
}

impl UnsafeSuggestion {
    fn preview_summary(&self) -> String {
        let result = match self.previews.as_slice() {
            [one] => match one.other_failing_operations {
                0 => "No other failing operations.".to_owned(),
                1 => "1 other operation still fails.".to_owned(),
                n => format!("{n} other operations still fail."),
            },
            choices => {
                let counts = choices
                    .iter()
                    .map(|choice| {
                        let names = choice.binding_names();
                        format!("{} with `{names}`", choice.other_failing_operations)
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("Other operations that still fail: {counts}.")
            }
        };
        format!("{result} A preview does not verify the assumption.")
    }
}

impl fmt::Display for UnsafeSuggestion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}\n{}\n{}",
            self.obligation,
            self.replacement,
            self.preview_summary()
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProofCode {
    Missing,
    Invalid,
    Input,
}

impl ProofCode {
    pub const fn code(self) -> &'static str {
        match self {
            ProofCode::Missing => "P001",
            ProofCode::Invalid => "P002",
            ProofCode::Input => "P003",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ResourceLimitCode {
    Preparation,
    Context,
    Partition,
    Execution,
}

impl ResourceLimitCode {
    pub const fn code(self) -> &'static str {
        match self {
            ResourceLimitCode::Preparation => "R001",
            ResourceLimitCode::Context => "R002",
            ResourceLimitCode::Partition => "R003",
            ResourceLimitCode::Execution => "R004",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InternalCode {
    Usage,
    Io,
    NotImplemented,
    InvariantViolation,
}

impl InternalCode {
    pub const fn code(self) -> &'static str {
        match self {
            InternalCode::Usage => "I001",
            InternalCode::Io => "I002",
            InternalCode::NotImplemented => "I003",
            InternalCode::InvariantViolation => "I004",
        }
    }
}

/// A secondary labelled location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelatedSpan {
    pub span: Span,
    pub label: String,
}

impl RelatedSpan {
    pub fn new(span: Span, label: impl Into<String>) -> Self {
        Self {
            span,
            label: label.into(),
        }
    }
}

/// A structured, renderable compiler diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: DiagnosticCode,
    pub message: String,
    pub primary: Span,
    pub related: Vec<RelatedSpan>,
    pub notes: Vec<String>,
    /// The specific requirement when the checker can identify it.
    pub evidence: Option<Box<CheckEvidence<Span>>>,
    /// A conditional proposal for manual review. Never apply automatically.
    pub suggestion: Option<Box<UnsafeSuggestion>>,
}

impl Diagnostic {
    pub fn new(code: DiagnosticCode, message: impl Into<String>, primary: Span) -> Self {
        Self {
            code,
            message: message.into(),
            primary,
            related: Vec::new(),
            notes: Vec::new(),
            evidence: None,
            suggestion: None,
        }
    }

    pub fn with_evidence(mut self, requirement: Requirement<Span>, outcome: CheckOutcome) -> Self {
        self.evidence = Some(Box::new(CheckEvidence::new(requirement, outcome)));
        self
    }

    pub fn with_related(mut self, span: Span, label: impl Into<String>) -> Self {
        self.related.push(RelatedSpan::new(span, label));
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    pub(crate) fn resolve_origins<'a>(&'a self, sources: &SourceMap) -> std::borrow::Cow<'a, Self> {
        let mut resolved = std::borrow::Cow::Borrowed(self);
        // Resolve existing labels only. The provenance labels added below
        // deliberately show the generated source alongside the invocation.
        for (index, related) in self.related.iter().enumerate() {
            let span = sources.original_span(related.span);
            if span != related.span {
                resolved.to_mut().related[index].span = span;
            }
        }
        let mut point = self.primary;
        while let Some((origin, header)) = sources.origin(point) {
            let diagnostic = resolved.to_mut();
            if let Some(header) = header {
                let name = sources.span_text(header).unwrap_or_default();
                diagnostic
                    .related
                    .push(RelatedSpan::new(point, format!("generated by @({name})")));
                if origin != header {
                    diagnostic
                        .related
                        .push(RelatedSpan::new(header, "expanded here"));
                }
            }
            diagnostic.primary = origin;
            point = origin;
        }
        resolved
    }

    /// Deterministic plain-text rendering. This representation is the stable
    /// oracle used by tests; `ariadne` is an optional display enhancement.
    pub fn render_plain(&self, sources: &SourceMap) -> String {
        self.resolve_origins(sources).render_plain_resolved(sources)
    }

    fn render_plain_resolved(&self, sources: &SourceMap) -> String {
        let mut out = String::new();
        out.push_str(&format!("error[{}]: {}\n", self.code.code(), self.message));

        if let Some((file, start, end)) = self.primary_location(sources) {
            out.push_str(&format!(
                "  --> {}:{}:{}\n",
                crate::source::display_name(file.name()),
                start.display_line(),
                start.display_column()
            ));
            render_source_line(&mut out, file, start, end);
        }

        for related in &self.related {
            if let Some((file, start, end)) = location_for(sources, related.span) {
                out.push_str(&format!(
                    "  = related: {}:{}:{}",
                    crate::source::display_name(file.name()),
                    start.display_line(),
                    start.display_column()
                ));
                if !related.label.is_empty() {
                    out.push_str(&format!(": {}", related.label));
                }
                out.push('\n');
                render_source_line(&mut out, file, start, end);
            }
        }

        for note in &self.notes {
            out.push_str(&format!("  = note: {note}\n"));
        }
        if let Some(suggestion) = &self.suggestion {
            out.push_str(&format!("  = unsafe: {}\n", suggestion.obligation));
            for line in suggestion.replacement.lines() {
                out.push_str(&format!("            {line}\n"));
            }
            out.push_str(&format!("  = preview: {}\n", suggestion.preview_summary()));
        }

        out
    }

    /// Optional colour-capable rendering through `ariadne`.
    ///
    /// The returned string omits ANSI colour when written into a plain `Vec`,
    /// so it remains snapshot-friendly. Falls back to `render_plain` when the
    /// primary span has no source text.
    pub fn render_ariadne(&self, sources: &SourceMap) -> String {
        self.resolve_origins(sources)
            .render_ariadne_resolved(sources)
    }

    fn render_ariadne_resolved(&self, sources: &SourceMap) -> String {
        use ariadne::{Color, Label, Report, ReportKind};

        let Some((primary_file, _, _)) = self.primary_location(sources) else {
            return self.render_plain_resolved(sources);
        };
        let Some(primary_range) = char_range(primary_file, self.primary) else {
            return self.render_plain_resolved(sources);
        };

        let source_id =
            |id, file: &SourceFile| RenderSource(id, crate::source::display_name(file.name()));
        let primary_id = source_id(self.primary.file, primary_file);
        let mut builder = Report::build(
            ReportKind::Error,
            (primary_id.clone(), primary_range.clone()),
        )
        .with_config(ariadne::Config::default().with_color(false))
        .with_code(self.code.code())
        .with_message(&self.message)
        .with_label(
            Label::new((primary_id.clone(), primary_range))
                .with_message(&self.message)
                .with_color(Color::Red),
        );

        for related in &self.related {
            let Some((file, _, _)) = location_for(sources, related.span) else {
                continue;
            };
            let Some(range) = char_range(file, related.span) else {
                continue;
            };
            builder = builder.with_label(
                Label::new((source_id(related.span.file, file), range))
                    .with_message(&related.label)
                    .with_color(Color::Yellow),
            );
        }
        for note in &self.notes {
            builder = builder.with_note(note);
        }
        if let Some(suggestion) = &self.suggestion {
            builder = builder.with_note(format!("unsafe: {suggestion}"));
        }

        let cache = ariadne::sources(
            sources
                .iter_files()
                .map(|(id, file)| (source_id(id, file), file.text().to_owned())),
        );
        let mut bytes = Vec::new();
        if builder.finish().write(cache, &mut bytes).is_err() {
            return self.render_plain_resolved(sources);
        }
        String::from_utf8(bytes).unwrap_or_else(|_| self.render_plain_resolved(sources))
    }

    fn primary_location<'a>(
        &self,
        sources: &'a SourceMap,
    ) -> Option<(&'a SourceFile, LineColumn, LineColumn)> {
        location_for(sources, self.primary)
    }
}

fn render_source_line(out: &mut String, file: &SourceFile, start: LineColumn, end: LineColumn) {
    let Some(line) = file.line_text(start.line) else {
        return;
    };
    let gutter = start.display_line().to_string();
    let pad = " ".repeat(gutter.len());
    out.push_str(&format!("{pad} |\n"));
    let column = (start.column as usize).min(line.len());
    let left = line.floor_char_boundary(column.saturating_sub(80));
    let right = line.ceil_char_boundary((column + 160).min(line.len()));
    let leading = if left == 0 { "" } else { "..." };
    let trailing = if right == line.len() { "" } else { "..." };
    out.push_str(&format!(
        "{gutter} | {leading}{}{trailing}\n",
        &line[left..right]
    ));
    out.push_str(&pad);
    out.push_str(" | ");
    out.push_str(&" ".repeat(leading.len()));
    let prefix = line.get(left..column).unwrap_or_default();
    // Keep tabs at the same tab stops as the displayed source.
    for part in prefix.split_inclusive('\t') {
        let text = part.trim_end_matches('\t');
        out.push_str(&" ".repeat(unicode_width::UnicodeWidthStr::width(text)));
        if part.ends_with('\t') {
            out.push('\t');
        }
    }
    let width = if end.line == start.line {
        line.get(column..right.min(end.column as usize))
            .map(unicode_width::UnicodeWidthStr::width)
            .unwrap_or(1)
            .max(1)
    } else {
        1
    };
    out.push_str(&"^".repeat(width));
    out.push('\n');
}

fn location_for(sources: &SourceMap, span: Span) -> Option<(&SourceFile, LineColumn, LineColumn)> {
    if span.is_synthetic() || span.start > span.end {
        return None;
    }
    let file = sources.file(span.file)?;
    let start = file.line_col(span.start)?;
    let end = file.line_col(span.end)?;
    Some((file, start, end))
}

fn char_range(file: &SourceFile, span: Span) -> Option<std::ops::Range<usize>> {
    if span.is_synthetic() || span.start > span.end {
        return None;
    }
    let text = file.text();
    let start_bytes = text.get(..span.start as usize)?;
    let end_bytes = text.get(..span.end as usize)?;
    Some(start_bytes.chars().count()..end_bytes.chars().count())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::FileId;

    #[test]
    fn ariadne_preserves_the_file_id_when_source_names_repeat() {
        let mut sources = SourceMap::new();
        let old = sources.add_file("sample.lang", "first").unwrap();
        sources.add_file("sample.lang", "later").unwrap();
        let report = Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
            "value",
            Span::new(old, 0, 5),
        )
        .render_ariadne(&sources);
        assert!(report.contains("first"));
        assert!(!report.contains("later"));
    }

    fn sample_sources() -> (SourceMap, FileId) {
        let mut sources = SourceMap::new();
        let file = sources
            .add_file("test.lang", "let y = 1;\nlet x = ;\n")
            .unwrap();
        (sources, file)
    }

    #[test]
    fn plain_rendering_is_stable() {
        let (sources, file) = sample_sources();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
            "unexpected token",
            Span::new(file, 19, 20),
        )
        .with_related(Span::new(file, 4, 5), "binding declared here")
        .with_note("expected an expression");

        let expected = concat!(
            "error[S001]: unexpected token\n",
            "  --> test.lang:2:9\n",
            "  |\n",
            "2 | let x = ;\n",
            "  |         ^\n",
            "  = related: test.lang:1:5: binding declared here\n",
            "  |\n",
            "1 | let y = 1;\n",
            "  |     ^\n",
            "  = note: expected an expression\n",
        );
        assert_eq!(diagnostic.render_plain(&sources), expected);
        assert_eq!(diagnostic.render_plain(&sources), expected);
    }

    #[test]
    fn plain_carets_use_display_width_and_paths_stay_on_one_line() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("line\nbreak", "\u{754c} \u{e9}").unwrap();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "invalid literal",
            Span::new(file, 4, 6),
        );
        let rendered = diagnostic.render_plain(&sources);
        assert!(rendered.contains("line\\nbreak:1:5"));
        assert_eq!(rendered.lines().last(), Some("  |    ^"));
        assert!(!diagnostic.render_ariadne(&sources).contains('\x1b'));
    }

    #[test]
    fn synthetic_span_renders_without_a_location() {
        let sources = SourceMap::new();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::Usage),
            "missing command",
            Span::synthetic(),
        )
        .with_note("run with --help for usage");

        assert_eq!(
            diagnostic.render_plain(&sources),
            concat!(
                "error[I001]: missing command\n",
                "  = note: run with --help for usage\n",
            )
        );
    }

    #[test]
    fn empty_and_multiline_spans_have_visible_markers() {
        let (sources, file) = sample_sources();
        let empty = Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "empty span",
            Span::empty(file, 18),
        );
        assert!(empty.render_plain(&sources).contains("  |        ^\n"));

        let multiline = Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            "multiline span",
            Span::new(file, 4, 20),
        );
        assert!(multiline.render_plain(&sources).contains("  |     ^\n"));
    }

    #[test]
    fn related_spans_keep_their_order() {
        let (sources, file) = sample_sources();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Capability(CapabilityCode::MissingPermission),
            "cannot move",
            Span::new(file, 4, 5),
        )
        .with_related(Span::new(file, 0, 3), "first")
        .with_related(Span::new(file, 11, 14), "second");

        let rendered = diagnostic.render_plain(&sources);
        let first = rendered.find("first").unwrap();
        let second = rendered.find("second").unwrap();
        assert!(first < second);
    }

    #[test]
    fn ariadne_rendering_mentions_the_message_and_source() {
        let (sources, file) = sample_sources();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
            "unexpected token",
            Span::new(file, 19, 20),
        )
        .with_note("expected an expression");

        let rendered = diagnostic.render_ariadne(&sources);
        assert!(rendered.contains("unexpected token"));
        assert!(rendered.contains("expected an expression"));
        assert!(rendered.contains("test.lang"));
    }

    #[test]
    fn ariadne_rendering_falls_back_for_synthetic_spans() {
        let sources = SourceMap::new();
        let diagnostic = Diagnostic::new(
            DiagnosticCode::Internal(InternalCode::Usage),
            "missing command",
            Span::synthetic(),
        );
        assert_eq!(
            diagnostic.render_ariadne(&sources),
            diagnostic.render_plain(&sources)
        );
    }
}
