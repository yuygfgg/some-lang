//! Parse source with opaque expansion sites using the ordinary grammar.
//! The skeleton's Invalid nodes stand in for sites until expansion commits.
//! A skeleton with outstanding sites must never enter name resolution.

use super::{
    lexer, Diagnostic, Expr, File, FileId, Keyword, Parser, Pattern, Span, TokenKind, Type,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Category {
    Item,
    Expr,
    Type,
    Pattern,
}

#[derive(Debug, Clone)]
pub struct Site {
    /// Range of the whole invocation, including headers and delimiters.
    pub span: Span,
    /// Callable expressions, excluding the surrounding parentheses.
    pub headers: Vec<Span>,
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
    parse_skeleton_tokens(file, lexer::lex(file, text))
}

pub(crate) fn parse_skeleton_tokens(
    file: FileId,
    lexed: lexer::LexOutput,
) -> Result<(File, Vec<Site>), Vec<Diagnostic>> {
    let mut parser = Parser::with_diagnostics(file, lexed.tokens, lexed.diagnostics);
    parser.sites = Some(Vec::new());
    let module = parser.parse_file(false);
    if parser.diagnostics.is_empty() {
        Ok((module, parser.sites.unwrap()))
    } else {
        Err(parser.diagnostics)
    }
}

/// Parse a complete fragment in isolation, without expanding nested sites.
/// A fragment cannot contribute trailing tokens to the enclosing syntax.
pub fn parse_fragment(
    file: FileId,
    text: &str,
    category: Category,
) -> Result<FragmentSyntax, Vec<Diagnostic>> {
    let mut parser = Parser::skeleton(file, text);
    let node = match category {
        Category::Item => FragmentSyntax::Item(parser.parse_file(true)),
        Category::Expr => FragmentSyntax::Expr(parser.parse_expr()),
        Category::Type => FragmentSyntax::Type(parser.parse_type()),
        Category::Pattern => FragmentSyntax::Pattern(parser.parse_pattern()),
    };
    parser.expect(&TokenKind::Eof, "end of fragment");
    if parser.diagnostics.is_empty() {
        Ok(node)
    } else {
        Err(parser.diagnostics)
    }
}

impl Parser {
    fn skeleton(file: FileId, text: &str) -> Self {
        let lexed = lexer::lex(file, text);
        let mut parser = Self::with_diagnostics(file, lexed.tokens, lexed.diagnostics);
        parser.sites = Some(Vec::new());
        parser
    }

    pub(super) fn at_site(&self) -> bool {
        self.sites.is_some() && self.at(&TokenKind::At) && self.peek(1).kind == TokenKind::LParen
    }

    pub(super) fn parse_site(&mut self, category: Category) -> Span {
        let start = self.current().span.start;
        let outer_count = self.sites.as_ref().unwrap().len();
        // The header and input are parsed independently. Neither tree
        // becomes a child of the placeholder in the containing expression.
        let outer_depth = self.expression_depth;
        let mut headers = Vec::new();
        while self.at_site() {
            self.bump();
            self.bump();
            headers.push(self.parse_expr().span);
            self.expect(&TokenKind::RParen, "`)` after a transformation header");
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
            } else {
                self.parse_item();
            }
            Span::new(self.file, first, self.consumed_end())
        } else {
            self.expected("a braced or raw transformation input");
            self.current().span
        };
        let span = Span::new(self.file, start, self.consumed_end());
        self.expression_depth = outer_depth;
        let sites = self.sites.as_mut().unwrap();
        // Inner headers expand in a synthetic module. Sites inside the
        // attached declaration only become visible if the output retains them.
        sites.truncate(outer_count);
        sites.push(Site {
            span,
            headers,
            input,
            category,
        });
        span
    }
}
