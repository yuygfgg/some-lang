//! Reuse written declarations before expansion and the compiler's copy map
//! afterwards. Raw strings and opaque inputs never participate in name lookup.

use std::collections::BTreeSet;

use super::{Report, ENTRY};
use crate::{
    driver::expansion::MAX_ROUNDS,
    frontend::{
        ast::ItemKind,
        lexer::lex_with_comments,
        parse_tokens,
        parser::Category,
        token::{Token, TokenKind},
    },
    ids::Span,
    source::SourceMap,
};

/// The lexer returns offsets relative to its input. Nested fragments also
/// carry a second, delimiter-free span used when opening another level.
fn lex_input(sources: &SourceMap, input: Span) -> (Vec<Token>, Vec<Span>) {
    let text = sources.span_text(input).expect("captured input");
    let (lexed, comments) = lex_with_comments(input.file, text);
    let shift =
        |span: Span| Span::new(input.file, input.start + span.start, input.start + span.end);
    let mut tokens = lexed.tokens;
    for token in &mut tokens {
        token.span = shift(token.span);
        if let TokenKind::Fragment(inner) = &mut token.kind {
            *inner = shift(*inner);
        }
    }
    (tokens, comments.into_iter().map(shift).collect())
}

/// An attached item can itself contain expression transformations. Leave
/// those inputs opaque. Only the declaration grammar can expose a new item.
fn recover_items(report: &mut Report, open: &mut BTreeSet<Span>, visible: &mut Vec<Span>) {
    let mut work = report
        .pending
        .iter()
        .filter(|site| site.category == Category::Item)
        .map(|site| (site.input, 0))
        .collect::<Vec<_>>();
    let Some(file) = report.parsed.get_mut(&report.entry) else {
        return;
    };
    let sources = &report.sources;
    while let Some((input, depth)) = work.pop() {
        // Bound the cost of re-lexing successively nested inputs. A raw
        // string starts after its opening quote, even with a hash fence.
        if input.is_empty()
            || depth >= MAX_ROUNDS
            || sources
                .text(input.file)
                .is_none_or(|text| text[..input.start as usize].ends_with('"'))
        {
            continue;
        }
        let (tokens, _) = lex_input(sources, input);
        let mut parsed = parse_tokens(input.file, tokens);
        parsed
            .file
            .items
            .retain(|item| !matches!(item.kind, ItemKind::Invalid));
        parsed.sites.retain(|site| site.category == Category::Item);
        if parsed.file.items.is_empty() && parsed.sites.is_empty() {
            continue;
        }
        open.insert(sources.original_range(input));
        for item in parsed.file.items {
            visible.push(sources.original_range(item.span));
            file.items.push(item);
        }
        work.extend(parsed.sites.into_iter().map(|site| (site.input, depth + 1)));
    }
    file.items.sort_by_key(|item| item.span.start);
}

/// Collect disjoint source intervals. One input token can occur in several
/// generated functions or cross two adjacent copies of the same input.
fn merged(mut spans: Vec<Span>) -> Vec<Span> {
    spans.retain(|s| s.file == ENTRY && !s.is_empty());
    spans.sort_unstable();
    let mut visible: Vec<Span> = Vec::new();
    for span in spans {
        if let Some(last) = visible.last_mut().filter(|s| s.end >= span.start) {
            last.end = last.end.max(span.end);
        } else {
            visible.push(span);
        }
    }
    visible
}

pub(super) fn index(report: &mut Report) {
    if report.sites.is_empty() {
        return;
    }
    let mut open = BTreeSet::new();
    let mut spans: Vec<_> = report.sources.copied_spans(report.entry).collect();
    for site in &report.sites {
        spans.extend(site.headers.iter().map(|h| h.span));
        open.insert(site.input);
    }
    if !report.pending.is_empty() {
        // A successful header has a preview even if a later header fails.
        // Until the round commits, the current parser still sees an opaque
        // input. Only the item grammar below can open it for navigation.
        for site in &report.pending {
            if let Some(original) = report.sources.copied_span(site.input) {
                open.remove(&original);
            }
        }
        recover_items(report, &mut open, &mut spans);
    }
    let visible = merged(spans);
    let covers = |span: Span| {
        let i = visible.partition_point(|s| s.end <= span.start);
        visible
            .get(i)
            .is_some_and(|s| s.start <= span.start && span.end <= s.end)
    };
    let mut pending = std::mem::take(&mut report.tokens);
    pending.reverse();
    while let Some(token) = pending.pop() {
        let TokenKind::Fragment(inner) = token.kind else {
            report.tokens.push(token);
            continue;
        };
        let start = visible.partition_point(|s| s.end <= inner.start);
        if inner.start != token.span.start + 1
            || !open.contains(&inner)
            || visible.get(start).is_none_or(|s| s.start >= inner.end)
        {
            report.tokens.push(token);
            continue;
        }
        let (tokens, comments) = lex_input(&report.sources, inner);
        report
            .comments
            .extend(comments.into_iter().filter(|s| covers(*s)));
        for mut token in tokens.into_iter().rev() {
            if token.kind == TokenKind::Eof {
                continue;
            }
            if !matches!(token.kind, TokenKind::Fragment(_)) && !covers(token.span) {
                token.kind = TokenKind::Fragment(token.span);
            }
            pending.push(token);
        }
    }
    report.comments.sort_unstable();
}
