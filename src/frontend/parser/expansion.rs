//! Parse source with opaque expansion sites using the ordinary grammar.
//! The skeleton's Invalid nodes stand in for sites until expansion commits.
//! A skeleton with outstanding sites must never enter name resolution.

use super::{
    lexer, parse_source, Diagnostic, Expr, File, FileId, Keyword, Parser, Pattern, Span, TokenKind,
    Type,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Category {
    Item,
    Expr,
    Type,
    Pattern,
}

/// Keep the delimiters distinct from the expression copied into the wrapper.
/// A path names a transformation directly. A closure or a call can instead
/// construct one and has no single name to navigate to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    pub span: Span,
    pub expression: Span,
    pub name: Option<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    /// Range of the whole invocation, including headers and delimiters.
    pub span: Span,
    /// Transformations in application order.
    pub headers: Vec<Header>,
    /// Exact captured source. An attached declaration includes its modifiers.
    pub input: Span,
    pub category: Category,
}

#[derive(Debug)]
pub enum FragmentSyntax {
    Item(File),
    Expr(Expr),
    Type(Type),
    Pattern(Pattern),
}

/// Collect outermost sites in source order and only the exposed imports.
pub fn parse_skeleton(file: FileId, text: &str) -> Result<(File, Vec<Site>), Vec<Diagnostic>> {
    let parsed = parse_source(file, text);
    if parsed.has_errors() {
        Err(parsed.diagnostics)
    } else {
        Ok((parsed.file, parsed.sites))
    }
}

/// Parse a complete fragment in isolation, without expanding nested sites.
/// A fragment cannot contribute trailing tokens to the enclosing syntax.
pub fn parse_fragment(
    file: FileId,
    text: &str,
    category: Category,
) -> Result<FragmentSyntax, Vec<Diagnostic>> {
    parse_fragment_with_markers(file, text, category).map(|(syntax, _)| syntax)
}

/// An expression fragment has no containing file to hold its marker names.
pub(crate) fn parse_fragment_with_markers(
    file: FileId,
    text: &str,
    category: Category,
) -> Result<(FragmentSyntax, Vec<crate::frontend::ast::ProofMarker>), Vec<Diagnostic>> {
    let mut parser = Parser::new(file, lexer::lex(file, text));
    let node = match category {
        Category::Item => FragmentSyntax::Item(parser.parse_file(true)),
        Category::Expr => FragmentSyntax::Expr(parser.parse_expr()),
        Category::Type => FragmentSyntax::Type(parser.parse_type()),
        Category::Pattern => FragmentSyntax::Pattern(parser.parse_pattern()),
    };
    parser.expect(&TokenKind::Eof, "end of fragment");
    if parser.diagnostics.is_empty() {
        Ok((node, parser.markers))
    } else {
        Err(parser.diagnostics)
    }
}

impl Parser {
    pub(super) fn at_site(&self) -> bool {
        !self.prelude && self.at(&TokenKind::At) && self.peek(1).kind == TokenKind::LParen
    }

    pub(super) fn parse_site(&mut self, category: Category) -> Span {
        let start = self.current().span.start;
        let outer_count = self.sites.len();
        let marker_count = self.markers.len();
        // The header and input are parsed independently. Neither tree
        // becomes a child of the placeholder in the containing expression.
        let outer_depth = self.expression_depth;
        let mut headers = Vec::new();
        while self.at_site() {
            let at = self.current().span.start;
            self.bump();
            self.bump();
            let expression = self.parse_expr();
            let name = match &expression.kind {
                super::ExprKind::Path(path) => path.segments.last().map(|s| s.name_span),
                _ => None,
            };
            self.expect(&TokenKind::RParen, "`)` after a transformation header");
            headers.push(Header {
                span: self.span_from(at),
                expression: expression.span,
                name,
            });
        }
        let input = if let TokenKind::Fragment(inner) = self.current().kind {
            self.bump();
            inner
        } else if category == Category::Item {
            // Use the declaration grammar for item boundaries. This also
            // covers semicolon-terminated imports and interface signatures.
            let first = self.current().span.start;
            let exported = self.eat_keyword(Keyword::Export);
            if self.at_keyword(Keyword::Import) {
                self.parse_import(exported);
            } else if self.at_word("law") {
                self.parse_law(exported);
            } else if self.at_word("prove") {
                self.parse_proof_decl();
            } else {
                self.parse_item();
            }
            self.span_from(first)
        } else {
            self.expected("a braced or raw transformation input");
            self.current().span
        };
        let span = Span::new(self.file, start, self.consumed_end());
        self.expression_depth = outer_depth;
        // Inner headers expand in a synthetic module. Sites inside the
        // attached declaration only become visible if the output retains them.
        self.sites.truncate(outer_count);
        self.markers.truncate(marker_count);
        self.sites.push(Site {
            span,
            headers,
            input,
            category,
        });
        span
    }
}
