//! Source files, byte spans, line lookup, and symbol interning.
//!
//! `SourceMap` owns UTF-8 text. `add_file` takes an already valid Rust string;
//! `add_file_bytes` is the byte-oriented entry point and rejects invalid UTF-8
//! before the file is admitted. Line and column values are zero-based byte
//! coordinates, which is the representation diagnostics and editor tooling
//! expect; renderers add one when displaying human-facing locations.

use std::collections::BTreeMap;
use std::fmt;

use crate::ids::{FileId, IdCounter, IdOverflow, Span, SymbolId};

/// Keep source names on one line in diagnostics and dump headers.
pub(crate) fn display_name(name: &str) -> String {
    let mut display = String::new();
    for ch in name.chars() {
        if ch.is_control() || ch == '\\' {
            display.extend(ch.escape_default());
        } else {
            display.push(ch);
        }
    }
    display
}

/// Errors produced while adding a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceError {
    IdOverflow(IdOverflow),
    TooLarge,
    InvalidUtf8 { name: String },
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceError::TooLarge => write!(f, "source exceeds the 32-bit span limit"),
            SourceError::IdOverflow(error) => write!(f, "{error}"),
            SourceError::InvalidUtf8 { name } => {
                write!(f, "source file {name:?} is not valid UTF-8")
            }
        }
    }
}

impl std::error::Error for SourceError {}

impl From<IdOverflow> for SourceError {
    fn from(value: IdOverflow) -> Self {
        Self::IdOverflow(value)
    }
}

/// A zero-based line and byte-column pair.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineColumn {
    pub line: u32,
    pub column: u32,
}

impl LineColumn {
    /// One-based line number for human-facing text.
    pub const fn display_line(self) -> u32 {
        self.line + 1
    }

    /// One-based byte column for human-facing text.
    pub const fn display_column(self) -> u32 {
        self.column + 1
    }
}

/// One admitted UTF-8 source file.
#[derive(Debug, Clone)]
pub struct SourceFile {
    name: String,
    text: String,
    line_starts: Vec<u32>,
    origins: Vec<Origin>,
}

/// A copied range has a byte-for-byte source. Synthesized text falls back
/// to the responsible header. Both refer to earlier, immutable snapshots.
#[derive(Debug, Clone)]
pub(crate) struct Origin {
    pub range: std::ops::Range<usize>,
    pub kind: OriginKind,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum OriginKind {
    /// Text outside the transformation sites in this round.
    Copied(Span),
    /// An exact copy of a transformation input. An edit can change the output.
    Spliced(Span),
    Generated(Span),
    Fresh(Span),
}

impl SourceFile {
    fn new(name: String, text: String) -> Self {
        debug_assert!(text.is_char_boundary(text.len()));
        let line_starts = compute_line_starts(&text);
        Self {
            name,
            text,
            line_starts,
            origins: Vec::new(),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn len(&self) -> usize {
        self.text.len()
    }

    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    /// Number of lines. A trailing newline starts a final empty line.
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Byte offset of the first character of a zero-based line.
    pub fn line_start(&self, line: u32) -> Option<u32> {
        self.line_starts.get(line as usize).copied()
    }

    pub fn line_col(&self, byte: u32) -> Option<LineColumn> {
        if byte as usize > self.text.len() {
            return None;
        }
        let index = match self.line_starts.binary_search(&byte) {
            Ok(index) => index,
            Err(index) => index.checked_sub(1)?,
        };
        let line_start = self.line_starts[index];
        Some(LineColumn {
            line: index as u32,
            column: byte - line_start,
        })
    }

    /// Text of a zero-based line, without its terminating newline.
    pub fn line_text(&self, line: u32) -> Option<&str> {
        let start = self.line_start(line)? as usize;
        let end = self
            .line_starts
            .get(line as usize + 1)
            .map_or(self.text.len(), |next| *next as usize);
        let text = self.text.get(start..end)?;
        let text = text.strip_suffix('\n').unwrap_or(text);
        let text = text.strip_suffix('\r').unwrap_or(text);
        Some(text)
    }
}

/// Reserve the last coordinate for one-based EOF locations.
pub(crate) fn source_length_fits(bytes: u64) -> bool {
    bytes < u64::from(u32::MAX)
}

fn compute_line_starts(text: &str) -> Vec<u32> {
    let mut starts = vec![0];
    for (index, byte) in text.bytes().enumerate() {
        if byte == b'\n' || (byte == b'\r' && text.as_bytes().get(index + 1) != Some(&b'\n')) {
            starts.push(index as u32 + 1);
        }
    }
    starts
}

/// Owned source files and the deterministic symbol table for one compilation.
#[derive(Debug, Clone)]
pub struct SourceMap {
    files: Vec<std::sync::Arc<SourceFile>>,
    file_counter: IdCounter<FileId>,
    symbols: Vec<String>,
    symbol_ids: BTreeMap<String, SymbolId>,
    symbol_counter: IdCounter<SymbolId>,
}

impl SourceMap {
    /// Format a source position for a human-readable diagnostic.
    pub(crate) fn display_location(&self, span: Span) -> Option<String> {
        let span = self.original_span(span);
        let file = self.file(span.file)?;
        let start = file.line_col(span.start)?;
        Some(format!(
            "{}:{}:{}",
            display_name(file.name()),
            start.display_line(),
            start.display_column()
        ))
    }

    pub fn new() -> Self {
        Self {
            files: Vec::new(),
            file_counter: IdCounter::new(),
            symbols: Vec::new(),
            symbol_ids: BTreeMap::new(),
            symbol_counter: IdCounter::new(),
        }
    }

    /// Add UTF-8 source text. The input is already a valid Rust string, so
    /// invalid UTF-8 cannot reach this entry point.
    pub fn add_file(
        &mut self,
        name: impl Into<String>,
        text: impl Into<String>,
    ) -> Result<FileId, SourceError> {
        self.add_owned_file(name.into(), text.into())
    }

    /// Add source bytes, rejecting invalid UTF-8 before assigning a `FileId`.
    pub fn add_file_bytes(
        &mut self,
        name: impl Into<String>,
        bytes: Vec<u8>,
    ) -> Result<FileId, SourceError> {
        let name = name.into();
        let text = String::from_utf8(bytes)
            .map_err(|_| SourceError::InvalidUtf8 { name: name.clone() })?;
        self.add_owned_file(name, text)
    }

    fn add_owned_file(&mut self, name: String, text: String) -> Result<FileId, SourceError> {
        if !source_length_fits(text.len() as u64) {
            return Err(SourceError::TooLarge);
        }
        let id = self.file_counter.alloc()?;
        debug_assert_eq!(id.index(), self.files.len());
        self.files
            .push(std::sync::Arc::new(SourceFile::new(name, text)));
        Ok(id)
    }

    pub fn file(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.index()).map(AsRef::as_ref)
    }

    pub(crate) fn add_expanded_file(
        &mut self,
        name: String,
        text: String,
        origins: Vec<Origin>,
    ) -> Result<FileId, SourceError> {
        let file = self.add_owned_file(name, text)?;
        std::sync::Arc::make_mut(&mut self.files[file.index()]).origins = origins;
        Ok(file)
    }

    fn origin_part(&self, span: Span) -> Option<&Origin> {
        let origins = &self.file(span.file)?.origins;
        let start = span.start as usize;
        // A missing token at EOF points just past the last byte. For an
        // insertion point allow that boundary, including an empty fragment.
        let part = origins.get(origins.partition_point(|o| {
            o.range.end < start || (o.range.end == start && !span.is_empty())
        }))?;
        (start >= part.range.start).then_some(part)
    }

    /// Follow only older snapshots. The parser and visibility checks always
    /// see the final module's FileId, independently of diagnostic locations.
    pub(crate) fn origin(&self, span: Span) -> Option<(Span, Option<Span>)> {
        let part = self.origin_part(span)?;
        let (source, header) = match part.kind {
            OriginKind::Copied(original) | OriginKind::Spliced(original) => {
                let offset = span.start - part.range.start as u32;
                let lo = original.start.checked_add(offset)?;
                let hi = lo.saturating_add(span.len()).min(original.end);
                let origin = Span::new(original.file, lo, hi);
                self.span_text(origin)?;
                (origin, None)
            }
            OriginKind::Generated(header) | OriginKind::Fresh(header) => (header, Some(header)),
        };
        (source.file < span.file).then_some((source, header))
    }

    /// A mark belongs to an entire identifier. It survives byte-for-byte
    /// copies through later expansion rounds, never a prefix or suffix.
    pub(crate) fn is_fresh(&self, mut span: Span) -> bool {
        while let Some(part) = self.origin_part(span) {
            if span.end as usize > part.range.end {
                return false;
            }
            match part.kind {
                OriginKind::Fresh(_) => return part.range.len() == span.len() as usize,
                OriginKind::Generated(_) => return false,
                OriginKind::Copied(source) | OriginKind::Spliced(source) => {
                    let offset = span.start - part.range.start as u32;
                    let start = source.start + offset;
                    span = Span::new(source.file, start, start + span.len());
                }
            }
        }
        false
    }

    /// Resolve copied text and generated headers through every expansion round.
    pub fn original_span(&self, mut span: Span) -> Span {
        while let Some((origin, _)) = self.origin(span) {
            span = origin;
        }
        span
    }

    /// Map both ends of a range that can cross several expansion fragments.
    /// A generated or reordered range falls back to the origin of its start.
    pub fn original_range(&self, span: Span) -> Span {
        let start = self.original_span(span);
        if start.file == span.file || span.is_empty() {
            return start;
        }
        let end = self.original_span(Span::empty(span.file, span.end));
        if end.file == start.file && end.end >= start.end {
            Span {
                end: end.end,
                ..start
            }
        } else {
            start
        }
    }

    /// A transformation can wrap a closure body in generated operators.
    /// Keep the binding visible over the written operands, even when both
    /// delimiters point to the transformation header.
    pub fn original_scope(&self, span: Span) -> Span {
        if let Some(original) = self.copied_span(span) {
            return original;
        }
        let fallback = self.original_range(span);
        self.copied_in(span)
            .filter(|piece| piece.file == fallback.file)
            .reduce(|a, b| Span::new(a.file, a.start.min(b.start), a.end.max(b.end)))
            .unwrap_or(fallback)
    }

    /// Follow a complete, byte-for-byte copy. A generated token can point at
    /// a header for diagnostics without being a copy of the header itself.
    pub(crate) fn copied_span(&self, span: Span) -> Option<Span> {
        self.trace_copy(span, true)
    }

    /// Only unchanged source outside every transformation input can be
    /// edited without running the transformation on different source text.
    pub(crate) fn editable_span(&self, span: Span) -> Option<Span> {
        self.trace_copy(span, false)
    }

    fn trace_copy(&self, mut span: Span, allow_splices: bool) -> Option<Span> {
        while let Some((origin, generated)) = self.origin(span) {
            if generated.is_some() || origin.len() != span.len() {
                return None;
            }
            if !allow_splices && matches!(self.origin_part(span)?.kind, OriginKind::Spliced(_)) {
                return None;
            }
            span = origin;
        }
        Some(span)
    }

    /// Original ranges copied verbatim into an expanded module, in output order.
    /// A later round can copy a range that straddles several earlier fragments.
    /// Follow each overlapping piece separately and skip generated text.
    pub fn copied_spans(&self, file: FileId) -> impl Iterator<Item = Span> + '_ {
        let end = self.file(file).map_or(0, |source| source.len() as u32);
        self.copied_in(Span::new(file, 0, end))
    }

    fn copied_in(&self, range: Span) -> impl Iterator<Item = Span> + '_ {
        let mut pending = Vec::new();
        if !range.is_empty() && self.file(range.file).is_some_and(|s| !s.origins.is_empty()) {
            pending.push(range);
        }
        std::iter::from_fn(move || {
            while let Some(span) = pending.pop() {
                let origins = &self.file(span.file)?.origins;
                if origins.is_empty() {
                    return Some(span);
                }
                let start = span.start as usize;
                let end = span.end as usize;
                let first = origins.partition_point(|part| part.range.end <= start);
                let last = origins.partition_point(|part| part.range.start < end);
                for part in origins[first..last].iter().rev() {
                    let (OriginKind::Copied(original) | OriginKind::Spliced(original)) = part.kind
                    else {
                        continue;
                    };
                    let lo = start.max(part.range.start) - part.range.start;
                    let hi = end.min(part.range.end) - part.range.start;
                    if lo < hi && original.file < span.file {
                        pending.push(Span::new(
                            original.file,
                            original.start + lo as u32,
                            original.start + hi as u32,
                        ));
                    }
                }
            }
            None
        })
    }

    pub fn file_name(&self, id: FileId) -> Option<&str> {
        self.file(id).map(SourceFile::name)
    }

    pub fn text(&self, id: FileId) -> Option<&str> {
        self.file(id).map(SourceFile::text)
    }

    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    /// Iterate files in insertion order with their IDs.
    pub fn iter_files(&self) -> impl Iterator<Item = (FileId, &SourceFile)> + '_ {
        self.files
            .iter()
            .enumerate()
            .map(|(index, file)| (FileId::from_u32(index as u32), file.as_ref()))
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Return the text covered by a half-open span, or `None` for synthetic,
    /// reversed, out-of-range, or non-character-boundary spans.
    pub fn span_text(&self, span: Span) -> Option<&str> {
        if span.start > span.end {
            return None;
        }
        let file = self.file(span.file)?;
        let text = file.text();
        let start = span.start as usize;
        let end = span.end as usize;
        if end > text.len() || !text.is_char_boundary(start) || !text.is_char_boundary(end) {
            return None;
        }
        text.get(start..end)
    }

    pub fn line_col(&self, file: FileId, byte: u32) -> Option<LineColumn> {
        self.file(file)?.line_col(byte)
    }

    /// Intern a symbol. IDs are assigned in first-insertion order.
    ///
    /// This infallible entry point panics only if more than `u32::MAX` distinct
    /// symbols are interned. Use `try_intern` where that limit must be a
    /// structured error.
    pub fn intern(&mut self, name: &str) -> SymbolId {
        self.try_intern(name)
            .expect("symbol intern table exhausted its u32 identifier space")
    }

    pub fn try_intern(&mut self, name: &str) -> Result<SymbolId, SourceError> {
        if let Some(id) = self.symbol_ids.get(name) {
            return Ok(*id);
        }
        let id = self.symbol_counter.alloc()?;
        debug_assert_eq!(id.index(), self.symbols.len());
        self.symbols.push(name.to_owned());
        self.symbol_ids.insert(name.to_owned(), id);
        Ok(id)
    }

    /// Resolve a symbol ID created by this map.
    ///
    /// Panics when given a fabricated or out-of-range value. `SymbolId` stores
    /// only a `u32` index, so an ID produced by another map with the same
    /// in-range index is indistinguishable from a local one; detecting those
    /// would require encoding map origin in `SymbolId` itself.
    pub fn resolve(&self, id: SymbolId) -> &str {
        self.symbols.get(id.index()).unwrap_or_else(|| {
            panic!(
                "symbol {id} is out of range for this SourceMap ({} interned symbol(s))",
                self.symbols.len()
            )
        })
    }

    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }
}

impl Default for SourceMap {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spans_slice_half_open_ranges() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("test.lang", "a\nbc\n").unwrap();

        assert_eq!(sources.span_text(Span::new(file, 0, 1)), Some("a"));
        assert_eq!(sources.span_text(Span::new(file, 2, 4)), Some("bc"));
        assert_eq!(sources.span_text(Span::new(file, 4, 4)), Some(""));
        assert_eq!(sources.span_text(Span::new(file, 4, 2)), None);
        assert_eq!(sources.span_text(Span::new(file, 0, 7)), None);
        assert_eq!(
            sources.span_text(Span::new(FileId::from_u32(99), 0, 1)),
            None
        );
    }

    #[test]
    fn a_copy_across_earlier_origins_keeps_only_the_overlapping_source_bytes() {
        let mut map = SourceMap::new();
        let source = map.add_file("original", "first second").unwrap();
        let first = map
            .add_expanded_file(
                "round 1".into(),
                "second+first".into(),
                vec![
                    Origin {
                        range: 0..6,
                        kind: OriginKind::Spliced(Span::new(source, 6, 12)),
                    },
                    Origin {
                        range: 6..7,
                        kind: OriginKind::Generated(Span::new(source, 5, 6)),
                    },
                    Origin {
                        range: 7..12,
                        kind: OriginKind::Copied(Span::new(source, 0, 5)),
                    },
                ],
            )
            .unwrap();
        let second = map
            .add_expanded_file(
                "round 2".into(),
                "ond+fi".into(),
                vec![Origin {
                    range: 0..6,
                    kind: OriginKind::Copied(Span::new(first, 3, 9)),
                }],
            )
            .unwrap();
        assert_eq!(
            map.copied_spans(second).collect::<Vec<_>>(),
            [Span::new(source, 9, 12), Span::new(source, 0, 2)]
        );
        assert!(map.copied_span(Span::new(second, 0, 6)).is_none());
        let splice = Span::new(second, 0, 3);
        assert_eq!(map.copied_span(splice), Some(Span::new(source, 9, 12)));
        assert_eq!(map.editable_span(splice), None);
        assert_eq!(
            map.editable_span(Span::new(second, 4, 6)),
            Some(Span::new(source, 0, 2))
        );
    }

    #[test]
    fn spans_reject_non_character_boundaries() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("unicode.lang", "é").unwrap();

        assert_eq!(sources.span_text(Span::new(file, 0, 2)), Some("é"));
        assert_eq!(sources.span_text(Span::new(file, 0, 1)), None);
        assert_eq!(sources.span_text(Span::new(file, 1, 2)), None);
    }

    #[test]
    fn line_lookup_crosses_newlines() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("lines.lang", "a\nbc\n\n").unwrap();
        assert_eq!(sources.file(file).unwrap().line_count(), 4);

        let cases = [
            (0, LineColumn { line: 0, column: 0 }),
            (1, LineColumn { line: 0, column: 1 }),
            (2, LineColumn { line: 1, column: 0 }),
            (3, LineColumn { line: 1, column: 1 }),
            (4, LineColumn { line: 1, column: 2 }),
            (5, LineColumn { line: 2, column: 0 }),
            (6, LineColumn { line: 3, column: 0 }),
        ];
        for (byte, expected) in cases {
            assert_eq!(sources.line_col(file, byte), Some(expected));
        }
        assert_eq!(sources.line_col(file, 7), None);

        let source_file = sources.file(file).unwrap();
        assert_eq!(source_file.line_text(0), Some("a"));
        assert_eq!(source_file.line_text(1), Some("bc"));
        assert_eq!(source_file.line_text(2), Some(""));
        assert_eq!(source_file.line_text(3), Some(""));
    }

    #[test]
    fn span_text_uses_utf8_bytes_not_characters() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("unicode.lang", "αβ").unwrap();
        assert_eq!(sources.span_text(Span::new(file, 0, 2)), Some("α"));
        assert_eq!(sources.span_text(Span::new(file, 2, 4)), Some("β"));
    }

    #[test]
    fn symbols_are_deterministic_in_insertion_order() {
        let mut first = SourceMap::new();
        let alpha = first.intern("alpha");
        let beta = first.intern("beta");
        let alpha_again = first.intern("alpha");

        assert_eq!(alpha, SymbolId::from_u32(0));
        assert_eq!(beta, SymbolId::from_u32(1));
        assert_eq!(alpha_again, alpha);
        assert_eq!(first.resolve(alpha), "alpha");
        assert_eq!(first.resolve(beta), "beta");
        assert_eq!(first.symbol_count(), 2);

        let mut second = SourceMap::new();
        assert_eq!(second.intern("alpha"), alpha);
        assert_eq!(second.intern("beta"), beta);
        assert_eq!(second.intern("alpha"), alpha);
    }

    #[test]
    fn byte_entry_point_rejects_invalid_utf8() {
        let mut sources = SourceMap::new();
        let error = sources
            .add_file_bytes("bad.lang", vec![0xff, 0xfe])
            .unwrap_err();
        assert_eq!(
            error,
            SourceError::InvalidUtf8 {
                name: "bad.lang".to_owned()
            }
        );
        assert_eq!(sources.file_count(), 0);
    }
}
