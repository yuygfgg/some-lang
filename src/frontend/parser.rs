//! Recursive-descent item/statement/type parser plus a Pratt expression parser.
//!
//! The parser owns a token cursor. It can separate a closing type bracket
//! or a selector delimiter from the following operator.

use crate::diagnostic::{Diagnostic, DiagnosticCode, ResourceLimitCode, SyntaxCode};
use crate::ids::{FileId, Span};

use super::ast::{
    AssignStmt, BinOp, BinaryExpr, Block, CallArg, CallExpr, Capture, CastExpr, ClosureExpr,
    ClosureParam, CompoundOp, ElseBranch, EnumDef, EnumVariant, Expr, ExprKind, FieldDef,
    FieldExpr, FieldName, File, FnDef, ForExpr, GenDef, GenericExpr, GenericParam, IfExpr, Import,
    IndexExpr, Item, ItemKind, LetStmt, MatchArm, MatchExpr, Parameter, PathExpr, PathExprSegment,
    PathType, Pattern, PatternField, PatternKind, PatternLiteral, ProofKind, RecordExpr,
    RecordField, SliceExpr, Stmt, StmtKind, StructDef, Type, TypeKind, TypePathSegment, UnaryExpr,
    UnaryOp, VariantPayload, WhileExpr,
};
use super::lexer;
mod expansion;
mod interfaces;
mod proofs;
use super::token::{IntBase, IntLiteral, Keyword, Token, TokenKind};
pub(crate) use expansion::parse_fragment_with_markers;
pub use expansion::{parse_fragment, parse_skeleton, Category, FragmentSyntax, Header, Site};
pub(crate) use proofs::parse_law_params;

const BP_OR: u8 = 3;
const BP_AND: u8 = 4;
const BP_COMPARISON: u8 = 5;
const BP_NAMED: u8 = 6;
const BP_RANGE: u8 = 7;
const BP_BITOR: u8 = 8;
const BP_BITXOR: u8 = 9;
const BP_BITAND: u8 = 10;
const BP_SHIFT: u8 = 11;
const BP_SUM: u8 = 12;
const BP_PRODUCT: u8 = 13;
const BP_CAST: u8 = 15;
const BP_PREFIX_OPERAND: u8 = 16;

/// Maximum syntactic nesting accepted before reporting a structured incomplete
/// parse. The bound keeps adversarial parenthesis/expression nesting from
/// exhausting the host stack; it is deliberately below the lowering guard so
/// the frontend reports the resource limit first.
const MAX_PARSE_DEPTH: usize = 128;

// Iterative productions can build a much taller tree than the parse stack.
const MAX_EXPRESSION_DEPTH: usize = crate::mir::DEFAULT_MAX_LOWER_DEPTH;

/// A complete or recovered file. Sites contain the outermost transformations
/// in source order. Their placeholders require expansion before binding.
#[derive(Debug, Clone)]
pub struct ParseOutput {
    pub file: File,
    pub sites: Vec<Site>,
    /// True when the parser completed and all errors are confined to
    /// callable bodies. Outstanding sites still require expansion.
    pub declarations_valid: bool,
    pub diagnostics: Vec<Diagnostic>,
}

impl ParseOutput {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}

/// Lex and parse source text.
pub fn parse_source(file: FileId, text: &str) -> ParseOutput {
    parse_lexed(file, lexer::lex(file, text))
}

/// Parse tokens and retain the lexer's diagnostics and local error ranges.
pub fn parse_lexed(file: FileId, lexed: lexer::LexOutput) -> ParseOutput {
    Parser::new(file, lexed).parse_file_output()
}

pub(crate) fn parse_prelude(file: FileId, text: &str) -> ParseOutput {
    parse_prelude_lexed(file, lexer::lex(file, text))
}

/// Built-in interfaces allow opaque structs and bodyless function signatures.
pub(crate) fn parse_prelude_lexed(file: FileId, lexed: lexer::LexOutput) -> ParseOutput {
    let mut parser = Parser::new(file, lexed);
    parser.prelude = true;
    parser.parse_file_output()
}

/// Parse an already-lexed token stream.
///
/// The caller keeps responsibility for any lexer diagnostics; this entry point
/// only reports parser diagnostics.
pub fn parse_tokens(file: FileId, tokens: Vec<Token>) -> ParseOutput {
    parse_lexed(
        file,
        lexer::LexOutput {
            tokens,
            diagnostics: Vec::new(),
        },
    )
}

struct Parser {
    prelude: bool,
    sites: Vec<Site>,
    markers: Vec<super::ast::ProofMarker>,
    file: FileId,
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
    lex_errors: Vec<u32>,
    body_errors: usize,
    depth: usize,
    /// Height in edges of the current expression's tallest branch.
    expression_depth: usize,
    aborted: bool,
}

impl Parser {
    fn new(file: FileId, lexed: lexer::LexOutput) -> Self {
        let lexer::LexOutput {
            mut tokens,
            diagnostics,
        } = lexed;
        // A string diagnostic can follow a more local escape diagnostic.
        let mut lex_errors: Vec<_> = diagnostics.iter().map(|d| d.primary.start).collect();
        lex_errors.sort_unstable();
        if tokens.is_empty() {
            tokens.push(Token::new(TokenKind::Eof, Span::empty(file, 0)));
        }
        if !matches!(tokens.last().map(|token| &token.kind), Some(TokenKind::Eof)) {
            let at = tokens.last().map_or(0, |token| token.span.end);
            tokens.push(Token::new(TokenKind::Eof, Span::empty(file, at)));
        }
        Self {
            prelude: false,
            sites: Vec::new(),
            markers: Vec::new(),
            file,
            tokens,
            pos: 0,
            diagnostics,
            lex_errors,
            body_errors: 0,
            depth: 0,
            expression_depth: 0,
            aborted: false,
        }
    }

    /// Enter one recursive parse production. Returns false when the nesting
    /// budget is exhausted or a previous overflow already aborted the parse.
    fn enter_nesting(&mut self) -> bool {
        if self.aborted {
            return false;
        }
        if self.depth >= MAX_PARSE_DEPTH {
            self.abort_limit("parser recursion depth limit exceeded");
            return false;
        }
        self.depth += 1;
        true
    }

    fn leave_nesting(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// A postfix or infix operator makes the entire expression so far its
    /// child. Count that edge before parsing the operator's other children,
    /// which are siblings.
    fn extend_expression(&mut self) -> bool {
        if self.expression_depth >= MAX_EXPRESSION_DEPTH {
            self.abort_limit("expression chain exceeds the syntax tree depth limit");
            return false;
        }
        self.expression_depth += 1;
        true
    }

    fn abort_limit(&mut self, message: &'static str) {
        if self.aborted {
            return;
        }
        let span = self.current().span;
        self.aborted = true;
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::ResourceLimit(ResourceLimitCode::Preparation),
                message,
                span,
            )
            .with_note(
                "the source nests parentheses, expressions, types, patterns, or blocks beyond the \
                 frontend budget",
            )
            .with_note("this is a structured incomplete parse, not an internal defect"),
        );
        // Stop the cursor so unwinding loops terminate without consuming the
        // rest of the file or emitting a cascade of secondary parse errors.
        if !self.tokens.is_empty() {
            self.pos = self.tokens.len() - 1;
        }
    }

    fn parse_file_output(mut self) -> ParseOutput {
        let file = self.parse_file(false);
        ParseOutput {
            file,
            declarations_valid: !self.aborted && self.body_errors == self.diagnostics.len(),
            sites: self.sites,
            diagnostics: self.diagnostics,
        }
    }

    fn parse_file(&mut self, include_modifiers: bool) -> File {
        let start = self.current().span;
        let mut items = Vec::new();
        let mut imports = Vec::new();
        let mut proofs = super::ast::ProofModule::default();
        while !self.at(&TokenKind::Eof) {
            if self.at_site() {
                let span = self.parse_site(Category::Item);
                items.push(Item {
                    kind: ItemKind::Invalid,
                    exported: false,
                    span,
                });
                continue;
            }
            let before = self.pos;
            let exported = self.eat_keyword(Keyword::Export);
            if self.at_keyword(Keyword::Import) {
                let (mut import, law) = self.parse_import(exported);
                if include_modifiers {
                    import.span.start = self.tokens[before].span.start;
                }
                if law {
                    proofs.law_imports.push(import);
                } else {
                    imports.push(import);
                }
            } else if self.at_word("law") {
                let mut law = self.parse_law(exported);
                if include_modifiers {
                    law.span.start = self.tokens[before].span.start;
                }
                proofs.laws.push(law);
            } else if self.at_word("prove") {
                if exported {
                    self.unexpected("a proof goal cannot be exported");
                }
                proofs.proofs.push(self.parse_proof_decl());
            } else {
                let mut item = self.parse_item();
                if include_modifiers {
                    item.span.start = self.tokens[before].span.start;
                }
                if exported && matches!(item.kind, ItemKind::Impl(_) | ItemKind::MarkerImpl(_)) {
                    self.unexpected_at(
                        item.span,
                        "an impl participates in the whole program and cannot be exported",
                    );
                }
                item.exported = exported;
                items.push(item);
            }
            if self.pos == before {
                self.unexpected("expected an item declaration");
                self.bump();
            }
        }
        let end = self.current().span.end;
        let span = Span::new(self.file, start.start, end);
        proofs.markers = std::mem::take(&mut self.markers);
        File {
            items,
            imports,
            proofs,
            span,
        }
    }

    // ------------------------------------------------------------------
    // Token cursor helpers
    // ------------------------------------------------------------------

    fn current(&self) -> &Token {
        let index = self.pos.min(self.tokens.len() - 1);
        &self.tokens[index]
    }

    fn consumed_end(&self) -> u32 {
        self.pos
            .checked_sub(1)
            .map_or(self.current().span.start, |i| self.tokens[i].span.end)
    }

    // A production can return without consuming a token during recovery.
    fn span_from(&self, start: u32) -> Span {
        Span::new(self.file, start, self.consumed_end().max(start))
    }

    fn expect_binding(&mut self, what: &str) -> (String, Span) {
        if matches!(&self.current().kind, TokenKind::Ident(name) if name == "_") {
            return ("_".to_owned(), self.bump().span);
        }
        self.expect_ident(what)
    }

    fn peek(&self, offset: usize) -> &Token {
        let index = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[index]
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.current().kind == kind
    }

    fn at_keyword(&self, keyword: Keyword) -> bool {
        self.at(&TokenKind::Keyword(keyword))
    }

    fn at_word(&self, word: &str) -> bool {
        matches!(&self.current().kind, TokenKind::Ident(s) if s == word)
    }

    fn bump(&mut self) -> Token {
        let token = self.current().clone();
        if !matches!(token.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        token
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_keyword(&mut self, keyword: Keyword) -> bool {
        self.eat(&TokenKind::Keyword(keyword))
    }

    fn expect(&mut self, kind: &TokenKind, what: &str) -> bool {
        if self.eat(kind) {
            true
        } else {
            self.expected(what);
            false
        }
    }

    fn expect_keyword(&mut self, keyword: Keyword) -> bool {
        self.expect(&TokenKind::Keyword(keyword), keyword.as_str())
    }

    fn unexpected(&mut self, message: impl Into<String>) {
        if self.aborted {
            return;
        }
        let span = self.current().span;
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
            message,
            span,
        ));
    }

    fn unexpected_at(&mut self, span: Span, message: impl Into<String>) {
        if self.aborted {
            return;
        }
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
            message,
            span,
        ));
    }

    fn expected(&mut self, what: &str) {
        let found = self.current().kind.describe();
        self.unexpected(format!("expected {what}, found {found}"));
    }

    fn error_malformed(&mut self, message: impl Into<String>, span: Span) {
        if self.aborted {
            return;
        }
        self.diagnostics.push(Diagnostic::new(
            DiagnosticCode::Syntax(SyntaxCode::MalformedLiteral),
            message,
            span,
        ));
    }

    fn expect_ident(&mut self, what: &str) -> (String, Span) {
        if let TokenKind::Ident(name) = &self.current().kind {
            let name = name.clone();
            let span = self.bump().span;
            if name == "_" {
                self.unexpected_at(span, format!("expected {what}, found wildcard"));
            }
            (name, span)
        } else {
            let span = self.recover_node(what, &[TokenKind::Semi, TokenKind::Comma]);
            (String::new(), span)
        }
    }

    fn at_owned_interface(&self) -> bool {
        matches!(&self.current().kind, TokenKind::Ident(name) if name == "owned")
            && self.peek(1).kind == TokenKind::Keyword(Keyword::Interface)
    }

    /// Only unambiguous declarations can end an unfinished block. In
    /// particular, `unsafe {}`, `drop (x);` and function types are legal inside.
    fn at_declaration(&self) -> bool {
        match self.current().kind {
            TokenKind::Keyword(Keyword::Fn) => self.peek(1).kind.is_ident(),
            TokenKind::Keyword(Keyword::Unsafe) => {
                matches!(
                    self.peek(1).kind,
                    TokenKind::Keyword(Keyword::Impl | Keyword::Interface)
                ) || matches!(&self.peek(1).kind, TokenKind::Ident(name) if name == "owned"
                && self.peek(2).kind == TokenKind::Keyword(Keyword::Interface))
            }
            TokenKind::Keyword(Keyword::Drop) => {
                self.peek(1).kind == TokenKind::Lt
                    || (self.peek(1).kind == TokenKind::LParen
                        && self.peek(3).kind == TokenKind::Colon)
            }
            TokenKind::Keyword(
                Keyword::Struct
                | Keyword::Interface
                | Keyword::Impl
                | Keyword::Extern
                | Keyword::Enum
                | Keyword::Gen
                | Keyword::Import
                | Keyword::Export,
            ) => true,
            _ => self.at_owned_interface(),
        }
    }

    fn recover_to_item(&mut self) {
        while !self.at(&TokenKind::Eof) && !self.at_declaration() && !self.at_site() {
            self.bump();
        }
    }

    fn at_brace_boundary(&self) -> bool {
        matches!(
            self.current().kind,
            TokenKind::RBrace | TokenKind::Eof | TokenKind::Keyword(Keyword::Else)
        ) || self.at_declaration()
    }

    fn close_brace(&mut self, open: Span) {
        if self.eat(&TokenKind::RBrace) || self.aborted {
            return;
        }
        let insertion = Span::empty(self.file, self.consumed_end());
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
                format!("expected `}}`, found {}", self.current().kind.describe()),
                insertion,
            )
            .with_related(open, "opening brace here"),
        );
    }

    /// Leave a delimiter for the caller. A missing node occupies no bytes.
    fn recover_node(&mut self, expected: &str, delimiters: &[TokenKind]) -> Span {
        self.expected(expected);
        if self.at_brace_boundary() || delimiters.contains(&self.current().kind) {
            Span::empty(self.file, self.current().span.start)
        } else {
            self.bump().span
        }
    }

    // ------------------------------------------------------------------
    // Items
    // ------------------------------------------------------------------

    fn parse_item(&mut self) -> Item {
        let start = self.current().span;
        match self.current().kind {
            TokenKind::Ident(_) if self.at_owned_interface() => self.parse_interface_item(),
            TokenKind::Keyword(Keyword::Interface | Keyword::Impl | Keyword::Unsafe) => {
                self.parse_interface_item()
            }
            TokenKind::Keyword(Keyword::Extern) => self.parse_foreign_item(),
            TokenKind::Keyword(Keyword::Struct) => self.parse_struct(false),
            TokenKind::Keyword(Keyword::Enum) => self.parse_enum(),
            TokenKind::Keyword(keyword @ (Keyword::Fn | Keyword::Gen | Keyword::Drop)) => {
                self.parse_fn(keyword, false)
            }
            _ => {
                self.unexpected("expected a struct, enum, fn, gen, drop, extern, interface, or impl declaration");
                self.recover_to_item();
                Item {
                    exported: false,
                    kind: ItemKind::Invalid,
                    span: start,
                }
            }
        }
    }

    fn parse_import(&mut self, exported: bool) -> (Import, bool) {
        let start = self.bump().span.start;
        // A package may already be called `law` or `law/order`. A space
        // separates the import category from an absolute SDK path.
        let law = self.at_word("law")
            && match self.peek(1).kind {
                TokenKind::Slash => self.current().span.end < self.peek(1).span.start,
                TokenKind::Dot | TokenKind::DotDot | TokenKind::Ident(_) => true,
                _ => false,
            };
        if law {
            self.bump();
        }
        let mut path = String::new();
        if self.eat(&TokenKind::Slash) {
            path.push('/');
        } else if self.eat(&TokenKind::Dot) {
            self.expect(&TokenKind::Slash, "`/`");
            path.push_str("./");
        } else {
            while self.eat(&TokenKind::DotDot) {
                self.expect(&TokenKind::Slash, "`/`");
                path.push_str("../");
            }
        }
        path.push_str(&self.expect_ident("a module path component").0);
        while self.eat(&TokenKind::Slash) {
            path.push('/');
            path.push_str(&self.expect_ident("a module path component").0);
        }
        let (alias, alias_span) = self
            .eat_keyword(Keyword::As)
            .then(|| self.expect_ident("a module alias"))
            .unzip();
        self.expect(&TokenKind::Semi, "`;`");
        let import = Import {
            path,
            alias,
            alias_span,
            exported,
            span: Span::new(self.file, start, self.consumed_end()),
        };
        (import, law)
    }

    fn parse_generics(&mut self) -> Vec<GenericParam> {
        self.generic_parameters(false).0
    }

    fn parse_struct(&mut self, foreign: bool) -> Item {
        let start = self.bump().span;
        let (name, name_span) = self.expect_ident("a struct name");
        let generics = self.parse_generics();
        let mut fields = Vec::new();
        let opaque = self.prelude && self.eat(&TokenKind::Semi);
        let open = self.current().span;
        if !opaque && self.expect(&TokenKind::LBrace, "`{`") {
            while !self.at_brace_boundary() {
                let field_start = self.current().span;
                let private =
                    self.peek(1).kind.is_ident() && self.eat(&TokenKind::Ident("private".into()));
                let (field_name, field_name_span) = self.expect_ident("a field name");
                self.expect(&TokenKind::Colon, "`:`");
                let ty = self.parse_type();
                let field_end = ty.span;
                if !self.expect(&TokenKind::Semi, "`;`") {
                    self.recover_statement_separator();
                }
                fields.push(FieldDef {
                    private,
                    name: field_name,
                    name_span: field_name_span,
                    ty,
                    span: Span::new(self.file, field_start.start, field_end.end),
                });
            }
            self.close_brace(open);
        }
        let end = self.consumed_end();
        Item {
            exported: false,
            kind: ItemKind::Struct(StructDef {
                c_name: foreign.then(|| name.clone()),
                name,
                name_span,
                opaque,
                generics,
                fields,
                span: Span::new(self.file, start.start, end),
            }),
            span: Span::new(self.file, start.start, end),
        }
    }

    fn parse_enum(&mut self) -> Item {
        let start = self.bump().span;
        let (name, name_span) = self.expect_ident("an enum name");
        let generics = self.parse_generics();
        let mut variants = Vec::new();
        let open = self.current().span;
        if self.expect(&TokenKind::LBrace, "`{`") {
            while !self.at_brace_boundary() {
                let variant_start = self.current().span;
                let (variant_name, variant_name_span) = self.expect_ident("a variant name");
                let payload = if self.eat(&TokenKind::LParen) {
                    let mut types = Vec::new();
                    if self.at(&TokenKind::RParen) {
                        self.unexpected("unit variants omit parentheses");
                    }
                    if !self.at(&TokenKind::RParen) {
                        loop {
                            types.push(self.parse_type());
                            if self.eat(&TokenKind::Comma) {
                                if self.at(&TokenKind::RParen) {
                                    break;
                                }
                                continue;
                            }
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "`)`");
                    VariantPayload::Tuple(types)
                } else {
                    VariantPayload::Unit
                };
                variants.push(EnumVariant {
                    name: variant_name,
                    name_span: variant_name_span,
                    payload,
                    span: self.span_from(variant_start.start),
                });
                if self.eat(&TokenKind::Comma) {
                    continue;
                }
                if !self.at_brace_boundary() {
                    self.expected("`,` or `}`");
                }
                break;
            }
            self.close_brace(open);
        }
        let end = self.consumed_end();
        Item {
            exported: false,
            kind: ItemKind::Enum(EnumDef {
                name,
                name_span,
                generics,
                variants,
                span: Span::new(self.file, start.start, end),
            }),
            span: Span::new(self.file, start.start, end),
        }
    }

    fn parse_foreign_item(&mut self) -> Item {
        let start = self.bump().span;
        if matches!(&self.current().kind, TokenKind::Str(abi) if abi.value == b"C") {
            self.bump();
        } else {
            self.unexpected("expected the C ABI string after `extern`");
            if matches!(self.current().kind, TokenKind::Str(_)) {
                self.bump();
            }
        }
        if self.at_keyword(Keyword::Struct) {
            let mut item = self.parse_struct(true);
            item.span.start = start.start;
            return item;
        }
        if self.at_keyword(Keyword::Fn) {
            return self.parse_fn(Keyword::Fn, true);
        }
        if matches!(&self.current().kind, TokenKind::Ident(word) if word == "type") {
            self.bump();
            let (name, name_span) = self.expect_ident("an opaque handle type name");
            self.expect(&TokenKind::Semi, "`;` after the opaque handle type name");
            let span = Span::new(self.file, start.start, self.consumed_end());
            return Item {
                kind: ItemKind::Struct(StructDef {
                    name,
                    name_span,
                    opaque: true,
                    c_name: None,
                    generics: Vec::new(),
                    fields: Vec::new(),
                    span,
                }),
                span,
                exported: false,
            };
        }
        self.unexpected("expected `fn`, `struct` or `type` in an external declaration");
        self.recover_to_item();
        Item {
            kind: ItemKind::Invalid,
            span: start,
            exported: false,
        }
    }

    fn parse_fn(&mut self, keyword: Keyword, foreign: bool) -> Item {
        let start = self.bump().span;
        let (name, name_span) = match keyword {
            Keyword::Drop => (
                format!("<drop@{}:{}>", start.file.index(), start.start),
                start,
            ),
            Keyword::Gen => self.expect_ident("a generator name"),
            _ => self.expect_ident("a function name"),
        };
        let generics = self.parse_generics();
        let params = self.parse_parameters();
        let result = if keyword == Keyword::Drop {
            Type {
                kind: TypeKind::Primitive(super::token::PrimitiveType::Void),
                span: start,
                vacant: false,
            }
        } else {
            self.expect(&TokenKind::Arrow, "`->`");
            self.parse_type()
        };
        let mut no_park = false;
        let mut no_affinity = false;
        while let TokenKind::Ident(word) = &self.current().kind {
            let flag = match word.as_str() {
                "no_park" => &mut no_park,
                "no_affinity" => &mut no_affinity,
                _ => break,
            };
            if !foreign {
                self.unexpected(format!(
                    "`{word}` is only available on an external function"
                ));
            } else if *flag {
                self.unexpected(format!("duplicate external function modifier `{word}`"));
            }
            *flag = true;
            self.bump();
        }
        let selector = if matches!(keyword, Keyword::Fn | Keyword::Gen) && !foreign {
            self.parse_receiver_selector(&params, false)
        } else {
            None
        };
        let default_model = foreign && self.at(&TokenKind::Semi);
        let body = if self.prelude || default_model {
            let span = self.current().span;
            self.expect(&TokenKind::Semi, "`;` after a function signature");
            Block {
                stmts: Vec::new(),
                span,
                invalid: false,
            }
        } else {
            if foreign {
                if matches!(&self.current().kind, TokenKind::Ident(word) if word == "model") {
                    self.bump();
                } else {
                    self.unexpected("expected `;` or a `model` block after the external signature");
                }
            }
            self.parse_callable_body(keyword == Keyword::Fn && !foreign)
        };
        let span = Span::new(self.file, start.start, body.span.end);
        let kind = if keyword == Keyword::Gen {
            ItemKind::Gen(GenDef {
                name,
                selector,
                name_span,
                generics,
                params,
                yielded: result,
                body,
                span,
            })
        } else {
            let function = FnDef {
                selector,
                foreign: foreign.then(|| super::ast::ForeignBinding {
                    runtime: false,
                    symbol: name.clone(),
                    no_park,
                    no_affinity,
                    default_model,
                }),
                name,
                name_span,
                generics,
                params,
                result,
                body,
                span,
            };
            if keyword == Keyword::Drop {
                ItemKind::Destructor(function)
            } else {
                ItemKind::Fn(function)
            }
        };
        Item {
            kind,
            span,
            exported: false,
        }
    }

    fn parse_parameters(&mut self) -> Vec<Parameter> {
        let mut params = Vec::new();
        if !self.expect(&TokenKind::LParen, "`(`") {
            return params;
        }
        if self.eat(&TokenKind::RParen) {
            return params;
        }
        loop {
            let start = self.current().span;
            let (mutable, vacant) = self.parse_binding_qualifiers();
            let (name, name_span) = self.expect_binding("a parameter name");
            self.expect(&TokenKind::Colon, "`:`");
            let ty = self.parse_type();
            let span = Span::new(self.file, start.start, ty.span.end);
            params.push(Parameter {
                name,
                name_span,
                mutable,
                vacant,
                ty,
                span,
            });
            if self.eat(&TokenKind::Comma) {
                if self.at(&TokenKind::RParen) {
                    break;
                }
                continue;
            }
            break;
        }
        self.expect(&TokenKind::RParen, "`)`");
        params
    }

    fn parse_binding_qualifiers(&mut self) -> (bool, bool) {
        let mut mutable = false;
        let mut vacant = false;
        loop {
            if !mutable && self.eat(&TokenKind::At) {
                mutable = true;
                continue;
            }
            if !vacant && self.eat_keyword(Keyword::Vacant) {
                vacant = true;
                continue;
            }
            break;
        }
        (mutable, vacant)
    }

    /// These keywords introduce statements but cannot start expressions.
    fn starts_statement_only(&self) -> bool {
        self.at(&TokenKind::Hash)
            || matches!(
                self.current().kind,
                TokenKind::Keyword(
                    Keyword::Let
                        | Keyword::Drop
                        | Keyword::Yield
                        | Keyword::Return
                        | Keyword::Break
                        | Keyword::Continue
                )
            ) && !self.at_declaration()
    }

    fn recover_statement_separator(&mut self) {
        while !self.at_brace_boundary() && !self.starts_statement_only() {
            if self.bump().kind == TokenKind::Semi {
                break;
            }
        }
    }

    // ------------------------------------------------------------------
    // Types
    // ------------------------------------------------------------------

    fn parse_type(&mut self) -> Type {
        let span = self.current().span;
        if !self.enter_nesting() {
            return Type {
                vacant: false,
                kind: TypeKind::Invalid,
                span,
            };
        }
        let ty = self.parse_type_inner();
        self.leave_nesting();
        ty
    }

    fn parse_type_inner(&mut self) -> Type {
        if self.at_site() {
            return Type {
                vacant: false,
                kind: TypeKind::Invalid,
                span: self.parse_site(Category::Type),
            };
        }
        let start = self.current().span;
        match self.current().kind.clone() {
            TokenKind::Amp | TokenKind::AmpAmp => {
                let mutable = if self.at(&TokenKind::AmpAmp) {
                    self.tokens[self.pos] = Token::new(
                        TokenKind::Amp,
                        Span::new(start.file, start.start + 1, start.end),
                    );
                    false
                } else {
                    self.bump();
                    self.eat_keyword(Keyword::Mut)
                };
                let target = self.parse_type();
                let span = Span::new(self.file, start.start, target.span.end);
                Type {
                    vacant: false,
                    kind: TypeKind::Reference {
                        mutable,
                        target: Box::new(target),
                    },
                    span,
                }
            }
            TokenKind::LBracket => {
                self.bump();
                let element = self.parse_type();
                if self.eat(&TokenKind::Semi) {
                    let length_span = self.current().span;
                    let length = if let TokenKind::Int(literal) = &self.current().kind {
                        let literal = literal.clone();
                        self.bump();
                        literal
                    } else {
                        self.expected("an integer array length");
                        IntLiteral::synthesized()
                    };
                    self.expect(&TokenKind::RBracket, "`]`");
                    let end = self.consumed_end();
                    Type {
                        vacant: false,
                        kind: TypeKind::InlineArray {
                            element: Box::new(element),
                            length,
                            length_span,
                        },
                        span: Span::new(self.file, start.start, end),
                    }
                } else {
                    self.expect(&TokenKind::RBracket, "`]`");
                    let end = self.consumed_end();
                    Type {
                        vacant: false,
                        kind: TypeKind::Slice(Box::new(element)),
                        span: Span::new(self.file, start.start, end),
                    }
                }
            }
            TokenKind::LParen => self.parse_tuple_type(start),
            TokenKind::Keyword(Keyword::Dyn) => {
                self.bump();
                let mut ty = self.parse_path_type();
                let TypeKind::Path(path) = ty.kind else {
                    unreachable!()
                };
                ty.kind = TypeKind::Dyn(path);
                ty.span.start = start.start;
                ty
            }
            TokenKind::Keyword(Keyword::Fn) if !self.at_declaration() => {
                self.parse_function_type(start)
            }
            TokenKind::Primitive(primitive) => {
                self.bump();
                let end = self.consumed_end();
                Type {
                    vacant: false,
                    kind: TypeKind::Primitive(primitive),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Ident(_) => self.parse_path_type(),
            _ => Type {
                vacant: false,
                kind: TypeKind::Invalid,
                span: self.recover_node(
                    "a type",
                    &[
                        TokenKind::Comma,
                        TokenKind::Semi,
                        TokenKind::RParen,
                        TokenKind::RBracket,
                    ],
                ),
            },
        }
    }

    fn parse_tuple_type(&mut self, start: Span) -> Type {
        self.bump();
        let mut elements = Vec::new();
        if self.eat(&TokenKind::RParen) {
            let end = self.consumed_end();
            return Type {
                vacant: false,
                kind: TypeKind::Tuple(elements),
                span: Span::new(self.file, start.start, end),
            };
        }
        elements.push(self.parse_type());
        if self.eat(&TokenKind::Comma) {
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                elements.push(self.parse_type());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            Type {
                vacant: false,
                kind: TypeKind::Tuple(elements),
                span: Span::new(self.file, start.start, end),
            }
        } else {
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            let mut inner = elements.remove(0);
            inner.span = Span::new(self.file, start.start, end);
            inner
        }
    }

    fn parse_function_type(&mut self, start: Span) -> Type {
        self.bump();
        let mut params = Vec::new();
        if self.expect(&TokenKind::LParen, "`(`") {
            if !self.at(&TokenKind::RParen) {
                loop {
                    let vacant = self.eat_keyword(Keyword::Vacant);
                    let mut parameter = self.parse_type();
                    if vacant {
                        parameter.vacant = true;
                    }
                    params.push(parameter);
                    if self.eat(&TokenKind::Comma) {
                        if self.at(&TokenKind::RParen) {
                            break;
                        }
                        continue;
                    }
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`");
        }
        self.expect(&TokenKind::Arrow, "`->`");
        let result = self.parse_type();
        let span = Span::new(self.file, start.start, result.span.end);
        Type {
            vacant: false,
            kind: TypeKind::Function {
                params,
                result: Box::new(result),
            },
            span,
        }
    }

    fn parse_path_type(&mut self) -> Type {
        let start = self.current().span;
        let mut segments = Vec::new();
        loop {
            let (name, name_span) = self.expect_ident("a type name");
            let (args, args_span) = if self.at(&TokenKind::Lt) {
                self.parse_type_args()
            } else {
                (Vec::new(), None)
            };
            segments.push(TypePathSegment {
                name,
                name_span,
                args,
                args_span,
            });
            if self.at(&TokenKind::ColonColon) && self.peek(1).kind.is_ident() {
                self.bump();
                continue;
            }
            break;
        }
        let span = self.span_from(start.start);
        Type {
            vacant: false,
            kind: TypeKind::Path(PathType { segments, span }),
            span,
        }
    }

    fn parse_type_args(&mut self) -> (Vec<Type>, Option<Span>) {
        let open = self.bump().span;
        let mut args = Vec::new();
        if self.eat_gt_in_type_list() {
            self.unexpected_at(open, "an explicit type argument list requires a type");
            let end = self.consumed_end();
            return (args, Some(Span::new(self.file, open.start, end)));
        }
        loop {
            args.push(self.parse_type());
            if self.eat(&TokenKind::Comma) {
                if self.eat_gt_in_type_list() {
                    break;
                }
                continue;
            }
            let _ = self.expect_gt_in_type_list();
            break;
        }
        let end = self.consumed_end();
        (args, Some(Span::new(self.file, open.start, end)))
    }

    fn eat_gt_in_type_list(&mut self) -> bool {
        self.eat_delimiter(TokenKind::Gt)
    }

    fn expect_gt_in_type_list(&mut self) -> bool {
        if self.eat_gt_in_type_list() {
            true
        } else {
            self.expected("`>` closing a type argument list");
            false
        }
    }

    /// A type list ends at one `>`. A selector starts at one `=`. Preserve
    /// longest match for adjacent punctuation, including `T>=x` and `T===;`.
    fn eat_delimiter(&mut self, delimiter: TokenKind) -> bool {
        use TokenKind::*;
        if self.eat(&delimiter) {
            return true;
        }
        let remaining = match (&delimiter, &self.current().kind) {
            (Gt, Shr) | (Eq, FatArrow) => Gt,
            (Gt, GtEq) | (Eq, EqEq) => Eq,
            (Gt, ShrEq) => GtEq,
            _ => return false,
        };
        let span = self.current().span;
        let next = self.peek(1);
        let joined = match (&remaining, &next.kind) {
            (Eq, Eq) => Some(EqEq),
            (Eq, Gt) => Some(FatArrow),
            (Gt, Eq) => Some(GtEq),
            (Gt, Gt) => Some(Shr),
            (Gt, GtEq) => Some(ShrEq),
            _ => None,
        };
        let split = span.start + 1;
        if let Some(kind) = joined.filter(|_| span.end == next.span.start) {
            let tail = Span::new(self.file, split, next.span.end);
            self.tokens[self.pos + 1] = Token::new(kind, tail);
        } else {
            let tail = Span::new(self.file, split, span.end);
            self.tokens
                .insert(self.pos + 1, Token::new(remaining, tail));
        }
        self.tokens[self.pos] = Token::new(delimiter, Span::new(self.file, span.start, split));
        self.pos += 1;
        true
    }

    // ------------------------------------------------------------------
    // Statements and blocks
    // ------------------------------------------------------------------

    fn lexical_errors_in(&self, span: Span) -> usize {
        let before = |point| self.lex_errors.partition_point(|&offset| offset < point);
        before(span.end) - before(span.start)
    }

    // Count errors at the grammar boundary, independent of where a diagnostic
    // points. A missing token can point at the next declaration or at EOF.
    fn parse_callable_body(&mut self, allow_requires: bool) -> Block {
        let before = self.diagnostics.len();
        let first_marker = self.markers.len();
        // A requirement runs in parameter scope before the first written
        // statement. Keep its own span for diagnostics and proof templates.
        let mut requirements = Vec::new();
        while self.at_keyword(Keyword::Requires) {
            if !allow_requires {
                self.unexpected("`requires` needs an ordinary function body");
            }
            let start = self.bump().span.start;
            let condition = self.parse_condition();
            let expr = Expr {
                kind: ExprKind::Proof(ProofKind::Requires, Some(Box::new(condition))),
                span: self.span_from(start),
            };
            requirements.push(Stmt {
                span: expr.span,
                kind: StmtKind::Expr {
                    expr,
                    semicolon: true,
                },
            });
        }
        let mut body = self.parse_block();
        self.check_marker_names(first_marker);
        if !requirements.is_empty() {
            body.stmts.splice(..0, requirements);
        }
        let errors =
            self.diagnostics.len() - before + self.lexical_errors_in(body.parameter_scope());
        body.invalid |= errors > 0;
        self.body_errors += errors;
        body
    }

    fn parse_block(&mut self) -> Block {
        let span = self.current().span;
        if !self.enter_nesting() {
            return Block {
                stmts: Vec::new(),
                span,
                invalid: true,
            };
        }
        let block = self.parse_block_inner();
        self.leave_nesting();
        block
    }

    fn parse_block_inner(&mut self) -> Block {
        let open = self.current().span;
        let diagnostics_before = self.diagnostics.len();
        let mut stmts = Vec::new();
        let opened = self.expect(&TokenKind::LBrace, "`{`");
        if opened || self.starts_statement_only() {
            while !self.at_brace_boundary() {
                let before = self.pos;
                let errors = self.diagnostics.len();
                stmts.push(self.parse_stmt());
                // A damaged list can leave separators in statement position.
                // Resume at the next statement instead of parsing each element.
                if self.pos == before
                    || self.diagnostics.len() != errors
                        && matches!(
                            self.current().kind,
                            TokenKind::Comma
                                | TokenKind::Colon
                                | TokenKind::RParen
                                | TokenKind::RBracket
                        )
                {
                    self.recover_statement_separator();
                }
            }
            if opened {
                self.close_brace(open);
            } else {
                self.eat(&TokenKind::RBrace);
            }
        }
        let span = self.span_from(open.start);
        let invalid =
            self.diagnostics.len() > diagnostics_before || self.lexical_errors_in(span) > 0;
        Block {
            stmts,
            span,
            invalid,
        }
    }

    fn parse_stmt(&mut self) -> Stmt {
        let start = self.current().span;
        match self.current().kind {
            TokenKind::Hash => self.parse_marker(),
            TokenKind::Keyword(Keyword::Let) => {
                let kind = self.parse_let_stmt();
                let span = let_kind_span(&kind).unwrap_or(start);
                Stmt { kind, span }
            }
            TokenKind::Keyword(Keyword::Drop) => {
                self.bump();
                let expr = self.parse_expr();
                self.expect(&TokenKind::Semi, "`;`");
                let end = self.consumed_end();
                Stmt {
                    kind: StmtKind::Drop(expr),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::Yield) => {
                self.bump();
                let expr = if self.at(&TokenKind::Semi) || self.at(&TokenKind::RBrace) {
                    None
                } else {
                    Some(self.parse_expr())
                };
                self.expect(&TokenKind::Semi, "`;`");
                let end = self.consumed_end();
                Stmt {
                    kind: StmtKind::Yield(expr),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::Return) => {
                self.bump();
                let expr = if self.at(&TokenKind::Semi) || self.at(&TokenKind::RBrace) {
                    None
                } else {
                    Some(self.parse_expr())
                };
                self.expect(&TokenKind::Semi, "`;`");
                let end = self.consumed_end();
                Stmt {
                    kind: StmtKind::Return(expr),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::Break) => {
                self.bump();
                self.expect(&TokenKind::Semi, "`;`");
                let end = self.consumed_end();
                Stmt {
                    kind: StmtKind::Break,
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::Continue) => {
                self.bump();
                self.expect(&TokenKind::Semi, "`;`");
                let end = self.consumed_end();
                Stmt {
                    kind: StmtKind::Continue,
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::LBrace => {
                let block = self.parse_block();
                let span = block.span;
                if self.eat(&TokenKind::Semi) {
                    let end = self.consumed_end();
                    Stmt {
                        kind: StmtKind::Expr {
                            expr: Expr {
                                kind: ExprKind::Block(block),
                                span,
                            },
                            semicolon: true,
                        },
                        span: Span::new(self.file, start.start, end),
                    }
                } else {
                    Stmt {
                        kind: StmtKind::Block(block),
                        span,
                    }
                }
            }
            TokenKind::RBrace | TokenKind::Eof => {
                self.unexpected("expected a statement");
                Stmt {
                    kind: StmtKind::Invalid,
                    span: start,
                }
            }
            _ => self.parse_expr_or_assign_stmt(),
        }
    }

    fn parse_let_stmt(&mut self) -> StmtKind {
        let start = self.bump().span;
        let pattern = self.parse_pattern();
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type())
        } else {
            None
        };
        let init = if self.eat(&TokenKind::Eq) {
            Some(self.parse_expr())
        } else {
            None
        };
        self.expect(&TokenKind::Semi, "`;`");
        let end = self.consumed_end();
        StmtKind::Let(LetStmt {
            pattern,
            ty,
            init,
            span: Span::new(self.file, start.start, end),
        })
    }

    fn parse_expr_or_assign_stmt(&mut self) -> Stmt {
        let start = self.current().span;
        // Per the statement grammar, a block-like control-flow construct may
        // stand as a statement without `;`. Do not let a following `(` or `*`
        // be consumed as a postfix call/operator on the construct: the next
        // token already belongs to the next statement.
        let block_like_stmt = self.starts_block_like_stmt();
        let expr = if block_like_stmt {
            self.parse_primary()
        } else {
            self.parse_expr()
        };
        let op = compound_op(&self.current().kind);
        if !block_like_stmt && (self.at(&TokenKind::Eq) || op.is_some()) {
            let op_span = self.bump().span;
            let value = self.parse_expr();
            self.expect(&TokenKind::Semi, "`;`");
            let span = self.span_from(start.start);
            return Stmt {
                span,
                kind: StmtKind::Assign(AssignStmt {
                    target: expr,
                    op,
                    op_span,
                    value,
                    span,
                }),
            };
        }

        let semicolon = if self.eat(&TokenKind::Semi) {
            true
        } else if self.at_brace_boundary() || is_block_like(&expr.kind) {
            false
        } else {
            self.expected("`;`");
            false
        };
        Stmt {
            span: self.span_from(start.start),
            kind: StmtKind::Expr { expr, semicolon },
        }
    }

    fn starts_block_like_stmt(&self) -> bool {
        matches!(
            self.current().kind,
            TokenKind::LBrace
                | TokenKind::Keyword(Keyword::Unsafe)
                | TokenKind::Keyword(Keyword::If)
                | TokenKind::Keyword(Keyword::Match)
                | TokenKind::Keyword(Keyword::While)
                | TokenKind::Keyword(Keyword::For)
        )
    }

    // ------------------------------------------------------------------
    // Patterns
    // ------------------------------------------------------------------

    fn parse_pattern(&mut self) -> Pattern {
        let span = self.current().span;
        if !self.enter_nesting() {
            return Pattern {
                kind: PatternKind::Invalid,
                span,
            };
        }
        let pattern = self.parse_pattern_inner();
        self.leave_nesting();
        pattern
    }

    fn parse_pattern_inner(&mut self) -> Pattern {
        if self.at_site() {
            return Pattern {
                kind: PatternKind::Invalid,
                span: self.parse_site(Category::Pattern),
            };
        }
        let start = self.current().span;
        match self.current().kind.clone() {
            TokenKind::At => {
                self.bump();
                let (name, name_span) = self.expect_binding("a binding name");
                let end = self.consumed_end();
                let kind = if name == "_" {
                    PatternKind::Wildcard
                } else {
                    PatternKind::Binding {
                        name,
                        mutable: true,
                        name_span,
                    }
                };
                Pattern {
                    kind,
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Ident(_) => self.parse_path_pattern(),
            TokenKind::Int(literal) => {
                self.bump();
                let end = self.consumed_end();
                Pattern {
                    kind: PatternKind::Literal(PatternLiteral::Int {
                        negative: false,
                        literal,
                    }),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Float(literal) => {
                self.bump();
                let end = self.consumed_end();
                Pattern {
                    kind: PatternKind::Literal(PatternLiteral::Float {
                        negative: false,
                        literal,
                    }),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Str(literal) => {
                self.bump();
                let end = self.consumed_end();
                Pattern {
                    kind: PatternKind::Literal(PatternLiteral::String(literal)),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::True) => {
                self.bump();
                let end = self.consumed_end();
                Pattern {
                    kind: PatternKind::Literal(PatternLiteral::Bool(true)),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::False) => {
                self.bump();
                let end = self.consumed_end();
                Pattern {
                    kind: PatternKind::Literal(PatternLiteral::Bool(false)),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Minus => {
                self.bump();
                let negative_start = start;
                match self.current().kind.clone() {
                    TokenKind::Int(literal) => {
                        self.bump();
                        let end = self.consumed_end();
                        Pattern {
                            kind: PatternKind::Literal(PatternLiteral::Int {
                                negative: true,
                                literal,
                            }),
                            span: Span::new(self.file, negative_start.start, end),
                        }
                    }
                    TokenKind::Float(literal) => {
                        self.bump();
                        let end = self.consumed_end();
                        Pattern {
                            kind: PatternKind::Literal(PatternLiteral::Float {
                                negative: true,
                                literal,
                            }),
                            span: Span::new(self.file, negative_start.start, end),
                        }
                    }
                    _ => {
                        self.expected("a numeric literal pattern");
                        Pattern {
                            kind: PatternKind::Invalid,
                            span: negative_start,
                        }
                    }
                }
            }
            TokenKind::LParen => self.parse_tuple_pattern(start),
            _ => Pattern {
                kind: PatternKind::Invalid,
                span: self.recover_node(
                    "a pattern",
                    &[
                        TokenKind::Comma,
                        TokenKind::RParen,
                        TokenKind::FatArrow,
                        TokenKind::Eq,
                        TokenKind::Colon,
                    ],
                ),
            },
        }
    }

    fn parse_tuple_pattern(&mut self, start: Span) -> Pattern {
        self.bump();
        let mut elements = Vec::new();
        if self.eat(&TokenKind::RParen) {
            let end = self.consumed_end();
            return Pattern {
                kind: PatternKind::Tuple(elements),
                span: Span::new(self.file, start.start, end),
            };
        }
        elements.push(self.parse_pattern());
        if self.eat(&TokenKind::Comma) {
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                elements.push(self.parse_pattern());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            Pattern {
                kind: PatternKind::Tuple(elements),
                span: Span::new(self.file, start.start, end),
            }
        } else {
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            let mut inner = elements.remove(0);
            inner.span = Span::new(self.file, start.start, end);
            inner
        }
    }

    fn parse_path_pattern(&mut self) -> Pattern {
        let start = self.current().span;
        if self.at(&TokenKind::Ident("_".into())) {
            self.bump();
            return Pattern {
                kind: PatternKind::Wildcard,
                span: start,
            };
        }
        let path = self.parse_expr_path();
        let qualified = path.segments.len() > 1;

        if self.at(&TokenKind::LBrace) {
            let fields = self.parse_struct_pattern_fields();
            let end = self.consumed_end();
            Pattern {
                kind: PatternKind::Struct { path, fields },
                span: Span::new(self.file, start.start, end),
            }
        } else if self.at(&TokenKind::LParen) {
            self.bump();
            let mut payload = Vec::new();
            if self.at(&TokenKind::RParen) {
                self.unexpected("unit variant patterns omit parentheses");
            }
            if !self.at(&TokenKind::RParen) {
                loop {
                    payload.push(self.parse_pattern());
                    if self.eat(&TokenKind::Comma) {
                        if self.at(&TokenKind::RParen) {
                            break;
                        }
                        continue;
                    }
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            Pattern {
                kind: PatternKind::Variant {
                    path,
                    payload: Some(payload),
                },
                span: Span::new(self.file, start.start, end),
            }
        } else if qualified {
            let end = self.consumed_end();
            Pattern {
                kind: PatternKind::Variant {
                    path,
                    payload: None,
                },
                span: Span::new(self.file, start.start, end),
            }
        } else {
            let (name, name_span) = {
                let segment = &path.segments[0];
                (segment.name.clone(), segment.name_span)
            };
            let end = self.consumed_end();
            Pattern {
                kind: PatternKind::Binding {
                    name,
                    mutable: false,
                    name_span,
                },
                span: Span::new(self.file, start.start, end),
            }
        }
    }

    fn parse_struct_pattern_fields(&mut self) -> Vec<PatternField> {
        let mut fields = Vec::new();
        let open = self.current().span;
        self.expect(&TokenKind::LBrace, "`{`");
        while !self.at_brace_boundary() {
            let start = self.current().span;
            let (name, name_span) = self.expect_ident("a field pattern name");
            let pattern = if self.eat(&TokenKind::Colon) {
                self.parse_pattern()
            } else {
                Pattern {
                    kind: PatternKind::Binding {
                        name: name.clone(),
                        mutable: false,
                        name_span,
                    },
                    span: name_span,
                }
            };
            let span = Span::new(self.file, start.start, pattern.span.end);
            fields.push(PatternField {
                name,
                name_span,
                pattern,
                span,
            });
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            break;
        }
        self.close_brace(open);
        fields
    }

    // ------------------------------------------------------------------
    // Expressions
    // ------------------------------------------------------------------

    fn parse_expr(&mut self) -> Expr {
        self.parse_expr_bp(0)
    }

    fn parse_expr_bp(&mut self, min_bp: u8) -> Expr {
        let span = self.current().span;
        if !self.enter_nesting() {
            return Expr {
                kind: ExprKind::Invalid,
                span,
            };
        }
        // Count all branches, including chains in parentheses, call
        // arguments and right operands. A sibling contributes its height
        // only if it becomes the deepest path through the parent.
        let siblings = std::mem::take(&mut self.expression_depth);
        let expr = self.parse_expr_bp_inner(min_bp);
        if self.expression_depth > MAX_EXPRESSION_DEPTH {
            self.abort_limit("expression chain exceeds the syntax tree depth limit");
        }
        self.expression_depth = siblings.max(self.expression_depth + 1);
        self.leave_nesting();
        expr
    }

    fn parse_expr_bp_inner(&mut self, min_bp: u8) -> Expr {
        let prefix = self.parse_prefix();
        let mut lhs = self.parse_postfix(prefix);
        let mut seen_comparison = false;
        let mut seen_range = false;
        while let Some(infix) = infix_op(&self.current().kind) {
            let (lbp, rbp) = infix.binding_power();
            if lbp < min_bp {
                break;
            }
            if !self.extend_expression() {
                return Expr {
                    kind: ExprKind::Invalid,
                    span: lhs.span,
                };
            }
            let token = self.bump();
            match infix {
                Infix::Named => {
                    lhs = self.parse_infix_call(lhs, rbp);
                }
                Infix::Cast => {
                    lhs = self.parse_cast(lhs);
                }
                Infix::Binary(op, non_chain) => {
                    if non_chain {
                        if op == BinOp::Range {
                            if seen_range {
                                self.unexpected_at(
                                    token.span,
                                    "range expressions cannot be chained; parenthesize the inner range",
                                );
                            }
                            seen_range = true;
                        } else {
                            if seen_comparison {
                                self.unexpected_at(
                                    token.span,
                                    "comparison operators cannot be chained; parenthesize the inner comparison",
                                );
                            }
                            seen_comparison = true;
                        }
                    }
                    let rhs = self.parse_expr_bp(rbp);
                    let span = Span::new(self.file, lhs.span.start, rhs.span.end);
                    lhs = Expr {
                        kind: ExprKind::Binary(BinaryExpr {
                            op,
                            op_span: token.span,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                        }),
                        span,
                    };
                }
            }
        }
        lhs
    }

    /// A backtick path calls an ordinary function with the two operands in source order.
    fn parse_infix_call(&mut self, lhs: Expr, rbp: u8) -> Expr {
        let errors = self.diagnostics.len();
        let callee = if self.current().kind.is_ident() {
            let path = self.parse_expr_path();
            if path.segments[0].name == "_" {
                self.unexpected_at(path.span, "an infix call requires a function name");
            }
            let expr = Expr {
                span: path.span,
                kind: ExprKind::Path(path),
            };
            if self.at(&TokenKind::ColonColon) && self.peek(1).kind == TokenKind::Lt {
                self.parse_specialization(expr)
            } else {
                expr
            }
        } else {
            self.expected("a function path after the opening backtick");
            Expr {
                span: self.current().span,
                kind: ExprKind::Invalid,
            }
        };
        if !self.at(&TokenKind::Backtick) && self.diagnostics.len() == errors {
            self.expected("a closing backtick after the function path");
        }
        // Keep a damaged path inside its delimiters. Leave outer list and
        // statement boundaries for their own grammar.
        while !self.eat(&TokenKind::Backtick) {
            if self.at_brace_boundary()
                || self.starts_statement_only()
                || matches!(
                    self.current().kind,
                    TokenKind::Semi
                        | TokenKind::Comma
                        | TokenKind::RParen
                        | TokenKind::RBracket
                        | TokenKind::LBrace
                )
            {
                return Expr {
                    span: self.span_from(lhs.span.start),
                    kind: ExprKind::Invalid,
                };
            }
            self.bump();
        }
        let rhs = self.parse_expr_bp(rbp);
        let span = Span::new(self.file, lhs.span.start, rhs.span.end);
        let arg = |expr: Expr| CallArg {
            span: expr.span,
            vacant: false,
            expr,
        };
        Expr {
            kind: ExprKind::Call(CallExpr {
                callee: Box::new(callee),
                args: vec![arg(lhs), arg(rhs)],
                span,
            }),
            span,
        }
    }

    fn parse_cast(&mut self, expr: Expr) -> Expr {
        let (target, target_span) = if self.at_site() {
            (None, self.parse_site(Category::Type))
        } else {
            let token = self.bump();
            let target = match token.kind {
                TokenKind::Primitive(primitive) if primitive.is_numeric() => Some(primitive),
                _ => {
                    self.diagnostics.push(Diagnostic::new(
                        DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
                        "`as` requires exactly one numeric primitive type name",
                        token.span,
                    ));
                    None
                }
            };
            (target, token.span)
        };
        let span = Span::new(self.file, expr.span.start, target_span.end);
        Expr {
            kind: ExprKind::Cast(CastExpr {
                expr: Box::new(expr),
                target,
                target_span,
                span,
            }),
            span,
        }
    }

    fn parse_prefix(&mut self) -> Expr {
        let start = self.current().span;
        let unary = match self.current().kind {
            TokenKind::Keyword(Keyword::Move) => Some(UnaryOp::Move),
            TokenKind::Amp => {
                self.bump();
                let op = if self.eat_keyword(Keyword::Mut) {
                    UnaryOp::RefMut
                } else {
                    UnaryOp::Ref
                };
                let expr = self.parse_expr_bp(BP_PREFIX_OPERAND);
                let span = Span::new(self.file, start.start, expr.span.end);
                return Expr {
                    kind: ExprKind::Unary(UnaryExpr {
                        op,
                        op_span: start,
                        expr: Box::new(expr),
                    }),
                    span,
                };
            }
            TokenKind::Star => Some(UnaryOp::Deref),
            TokenKind::Bang => Some(UnaryOp::Not),
            TokenKind::Tilde => Some(UnaryOp::BitNot),
            TokenKind::Minus => Some(UnaryOp::Neg),
            TokenKind::Plus => Some(UnaryOp::Pos),
            _ => None,
        };
        if let Some(op) = unary {
            let token = self.bump();
            let expr = self.parse_expr_bp(BP_PREFIX_OPERAND);
            let span = Span::new(self.file, start.start, expr.span.end);
            let value = Expr {
                kind: ExprKind::Unary(UnaryExpr {
                    op,
                    op_span: token.span,
                    expr: Box::new(expr),
                }),
                span,
            };
            return value;
        }

        if self.at(&TokenKind::Pipe) || self.at(&TokenKind::PipePipe) {
            return self.parse_closure();
        }

        self.parse_primary()
    }

    fn parse_closure(&mut self) -> Expr {
        let open = self.bump();
        let start = open.span;
        let mut params = Vec::new();
        if matches!(open.kind, TokenKind::Pipe) {
            if self.eat(&TokenKind::Pipe) {
                // `| |` spelled with separate pipe tokens.
            } else {
                loop {
                    let param_start = self.current().span;
                    let (mutable, vacant) = self.parse_binding_qualifiers();
                    let (name, name_span) = self.expect_binding("a closure parameter name");
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(self.parse_type())
                    } else {
                        None
                    };
                    params.push(ClosureParam {
                        name,
                        name_span,
                        mutable,
                        vacant,
                        ty,
                        span: self.span_from(param_start.start),
                    });
                    if self.eat(&TokenKind::Comma) {
                        if self.at(&TokenKind::Pipe) {
                            self.bump();
                            break;
                        }
                        continue;
                    }
                    self.expect(&TokenKind::Pipe, "`|`");
                    break;
                }
            }
        }

        let mut captures = Vec::new();
        if self.eat_keyword(Keyword::With) && self.expect(&TokenKind::LParen, "`(`") {
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                let capture_start = self.current().span;
                let (name, name_span) = self.expect_ident("a capture name");
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "`=`");
                let init = self.parse_expr();
                let span = Span::new(self.file, capture_start.start, init.span.end);
                captures.push(Capture {
                    name,
                    name_span,
                    ty,
                    init,
                    span,
                });
                if self.eat(&TokenKind::Comma) {
                    continue;
                }
                break;
            }
            self.expect(&TokenKind::RParen, "`)`");
        }

        let body = if self.at(&TokenKind::LBrace) || self.starts_statement_only() {
            self.parse_block_expr()
        } else {
            self.parse_expr()
        };
        let span = Span::new(self.file, start.start, body.span.end);
        Expr {
            kind: ExprKind::Closure(Box::new(ClosureExpr {
                params,
                captures,
                body,
                span,
            })),
            span,
        }
    }

    fn parse_postfix(&mut self, mut expr: Expr) -> Expr {
        loop {
            let postfix = matches!(
                self.current().kind,
                TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Question
            ) || (self.at(&TokenKind::ColonColon)
                && self.peek(1).kind == TokenKind::Lt)
                || (self.at(&TokenKind::LBrace) && expr_is_path_like(&expr.kind));
            if postfix && !self.extend_expression() {
                return Expr {
                    kind: ExprKind::Invalid,
                    span: expr.span,
                };
            }
            match self.current().kind {
                TokenKind::LParen => {
                    expr = self.parse_call(expr);
                }
                TokenKind::Dot => {
                    expr = self.parse_field(expr);
                }
                TokenKind::LBracket => {
                    expr = self.parse_index_or_slice(expr);
                }
                TokenKind::Question => {
                    let token = self.bump();
                    let span = Span::new(self.file, expr.span.start, token.span.end);
                    expr = Expr {
                        kind: ExprKind::Try(Box::new(expr)),
                        span,
                    };
                }
                TokenKind::ColonColon if matches!(self.peek(1).kind, TokenKind::Lt) => {
                    expr = self.parse_specialization(expr);
                }
                TokenKind::LBrace if expr_is_path_like(&expr.kind) => {
                    expr = self.parse_record(expr);
                }
                _ => break,
            }
        }
        expr
    }

    fn parse_specialization(&mut self, base: Expr) -> Expr {
        self.bump();
        let (args, args_span) = self.parse_type_args();
        if matches!(&base.kind, ExprKind::Field(field) if !field.qualifier.is_empty())
            && !self.at(&TokenKind::LParen)
        {
            self.expected("a qualified selector call");
        }
        let span = self.span_from(base.span.start);
        Expr {
            kind: ExprKind::Generic(GenericExpr {
                base: Box::new(base),
                args,
                args_span: args_span.unwrap_or(span),
                span,
            }),
            span,
        }
    }

    fn parse_call(&mut self, callee: Expr) -> Expr {
        self.bump();
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
            let vacant = self.eat_keyword(Keyword::Vacant);
            let start = self.current().span;
            let expr = self.parse_expr();
            let span = Span::new(self.file, start.start, expr.span.end);
            args.push(CallArg { vacant, expr, span });
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            break;
        }
        self.expect(&TokenKind::RParen, "`)`");
        let end = self.consumed_end();
        let span = Span::new(self.file, callee.span.start, end);
        Expr {
            kind: ExprKind::Call(CallExpr {
                callee: Box::new(callee),
                args,
                span,
            }),
            span,
        }
    }

    fn parse_field(&mut self, base: Expr) -> Expr {
        let dot = self.bump().span;
        let mut qualifier = Vec::new();
        let field = match self.current().kind.clone() {
            TokenKind::Ident(_) => {
                let (mut name, mut span) = self.expect_ident("a field name");
                while self.at(&TokenKind::ColonColon) && self.peek(1).kind.is_ident() {
                    qualifier.push(PathExprSegment {
                        name,
                        name_span: span,
                    });
                    self.bump();
                    (name, span) = self.expect_ident("a selector name");
                }
                if !qualifier.is_empty()
                    && !self.at(&TokenKind::LParen)
                    && !(self.at(&TokenKind::ColonColon) && self.peek(1).kind == TokenKind::Lt)
                {
                    self.expected("a qualified selector call");
                }
                FieldName::Named { name, span }
            }
            TokenKind::Int(literal) => {
                let span = self.bump().span;
                let index = if literal.base != IntBase::Decimal {
                    self.error_malformed("tuple field index must be a decimal integer", span);
                    0
                } else if let Some(index) =
                    literal.value.and_then(|value| u32::try_from(value).ok())
                {
                    index
                } else {
                    self.error_malformed(
                        "tuple field index exceeds the maximum of 4294967295",
                        span,
                    );
                    0
                };
                FieldName::Index { index, span }
            }
            _ => {
                self.expected("a field name or tuple index");
                FieldName::Named {
                    name: String::new(),
                    span: Span::empty(self.file, dot.end),
                }
            }
        };
        let span = Span::new(self.file, base.span.start, field.span().end);
        Expr {
            kind: ExprKind::Field(FieldExpr {
                base: Box::new(base),
                field,
                qualifier,
                candidates: None,
                span,
            }),
            span,
        }
    }

    fn parse_index_or_slice(&mut self, base: Expr) -> Expr {
        self.bump();
        if self.at(&TokenKind::DotDot) {
            self.bump();
            let end = if self.at(&TokenKind::RBracket) {
                None
            } else {
                Some(Box::new(self.parse_expr_bp(BP_RANGE + 1)))
            };
            let close = self.current().span;
            self.expect(&TokenKind::RBracket, "`]`");
            let span = Span::new(self.file, base.span.start, close.end);
            return Expr {
                kind: ExprKind::Slice(SliceExpr {
                    base: Box::new(base),
                    start: None,
                    end,
                    span,
                }),
                span,
            };
        }

        let first = self.parse_expr_bp(BP_RANGE + 1);
        if self.at(&TokenKind::DotDot) {
            self.bump();
            let end = if self.at(&TokenKind::RBracket) {
                None
            } else {
                Some(Box::new(self.parse_expr_bp(BP_RANGE + 1)))
            };
            let close = self.current().span;
            self.expect(&TokenKind::RBracket, "`]`");
            let span = Span::new(self.file, base.span.start, close.end);
            Expr {
                kind: ExprKind::Slice(SliceExpr {
                    base: Box::new(base),
                    start: Some(Box::new(first)),
                    end,
                    span,
                }),
                span,
            }
        } else {
            let close = self.current().span;
            self.expect(&TokenKind::RBracket, "`]`");
            let span = Span::new(self.file, base.span.start, close.end);
            Expr {
                kind: ExprKind::Index(IndexExpr {
                    base: Box::new(base),
                    index: Box::new(first),
                    span,
                }),
                span,
            }
        }
    }

    fn parse_record(&mut self, path: Expr) -> Expr {
        let open = self.bump().span;
        let mut fields = Vec::new();
        while !self.at_brace_boundary() {
            let start = self.current().span;
            let (name, name_span) = self.expect_ident("a record field name");
            self.expect(&TokenKind::Colon, "`:`");
            let value = self.parse_expr();
            let span = Span::new(self.file, start.start, value.span.end);
            fields.push(RecordField {
                name,
                name_span,
                value,
                span,
            });
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            break;
        }
        self.close_brace(open);
        let end = self.consumed_end();
        let span = Span::new(self.file, path.span.start, end);
        Expr {
            kind: ExprKind::Record(RecordExpr {
                path: Box::new(path),
                fields,
                span,
            }),
            span,
        }
    }

    fn parse_block_expr(&mut self) -> Expr {
        let block = self.parse_block();
        Expr {
            span: block.span,
            kind: ExprKind::Block(block),
        }
    }

    fn parse_primary(&mut self) -> Expr {
        if self.at_site() {
            return Expr {
                kind: ExprKind::Invalid,
                span: self.parse_site(Category::Expr),
            };
        }
        let start = self.current().span;
        match self.current().kind.clone() {
            TokenKind::Int(literal) => {
                self.bump();
                let end = self.consumed_end();
                Expr {
                    kind: ExprKind::Int(literal),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Float(literal) => {
                self.bump();
                let end = self.consumed_end();
                Expr {
                    kind: ExprKind::Float(literal),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Str(literal) => {
                self.bump();
                let end = self.consumed_end();
                Expr {
                    kind: ExprKind::String(literal),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::True) => {
                self.bump();
                let end = self.consumed_end();
                Expr {
                    kind: ExprKind::Bool(true),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Keyword(Keyword::False) => {
                self.bump();
                let end = self.consumed_end();
                Expr {
                    kind: ExprKind::Bool(false),
                    span: Span::new(self.file, start.start, end),
                }
            }
            TokenKind::Ident(_) => {
                let path = self.parse_expr_path();
                let span = path.span;
                Expr {
                    kind: ExprKind::Path(path),
                    span,
                }
            }
            TokenKind::LParen => self.parse_tuple_or_paren_expr(start),
            TokenKind::Keyword(Keyword::Unsafe) => {
                self.bump();
                let block = self.parse_block();
                let span = Span::new(self.file, start.start, block.span.end);
                Expr {
                    kind: ExprKind::UnsafeBlock(block),
                    span,
                }
            }
            TokenKind::LBracket => self.parse_array_expr(start),
            TokenKind::LBrace => self.parse_block_expr(),
            TokenKind::Keyword(Keyword::If) => {
                let if_expr = self.parse_if();
                let span = if_expr.span;
                Expr {
                    kind: ExprKind::If(Box::new(if_expr)),
                    span,
                }
            }
            TokenKind::Keyword(Keyword::Match) => {
                let match_expr = self.parse_match();
                let span = match_expr.span;
                Expr {
                    kind: ExprKind::Match(Box::new(match_expr)),
                    span,
                }
            }
            TokenKind::Keyword(Keyword::While) => {
                let while_expr = self.parse_while();
                let span = while_expr.span;
                Expr {
                    kind: ExprKind::While(Box::new(while_expr)),
                    span,
                }
            }
            TokenKind::Keyword(Keyword::For) => {
                let for_expr = self.parse_for();
                let span = for_expr.span;
                Expr {
                    kind: ExprKind::For(Box::new(for_expr)),
                    span,
                }
            }
            _ => Expr {
                kind: ExprKind::Invalid,
                span: self.recover_node(
                    "an expression",
                    &[
                        TokenKind::Semi,
                        TokenKind::RParen,
                        TokenKind::RBracket,
                        TokenKind::Comma,
                    ],
                ),
            },
        }
    }

    fn parse_expr_path(&mut self) -> PathExpr {
        let start = self.current().span;
        let (name, name_span) = self.expect_binding("a path name");
        let mut segments = vec![PathExprSegment { name, name_span }];
        while self.at(&TokenKind::ColonColon) && self.peek(1).kind != TokenKind::Lt {
            let separator = self.bump().span;
            if !self.current().kind.is_ident() {
                let name_span = Span::empty(self.file, separator.end);
                self.unexpected_at(name_span, "expected a path segment after `::`");
                segments.push(PathExprSegment {
                    name: String::new(),
                    name_span,
                });
                break;
            }
            let (name, name_span) = self.expect_ident("a path segment");
            segments.push(PathExprSegment { name, name_span });
        }
        PathExpr {
            segments,
            span: self.span_from(start.start),
        }
    }

    fn parse_tuple_or_paren_expr(&mut self, start: Span) -> Expr {
        self.bump();
        if self.eat(&TokenKind::RParen) {
            let end = self.consumed_end();
            return Expr {
                kind: ExprKind::Tuple(Vec::new()),
                span: Span::new(self.file, start.start, end),
            };
        }
        let first = self.parse_expr();
        if self.eat(&TokenKind::Comma) {
            let mut elements = vec![first];
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                elements.push(self.parse_expr());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            Expr {
                kind: ExprKind::Tuple(elements),
                span: Span::new(self.file, start.start, end),
            }
        } else {
            self.expect(&TokenKind::RParen, "`)`");
            let end = self.consumed_end();
            let span = Span::new(self.file, start.start, end);
            Expr {
                kind: ExprKind::Paren(Box::new(first)),
                span,
            }
        }
    }

    fn parse_array_expr(&mut self, start: Span) -> Expr {
        self.bump();
        let mut elements = Vec::new();
        while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
            elements.push(self.parse_expr());
            if self.eat(&TokenKind::Comma) {
                continue;
            }
            break;
        }
        self.expect(&TokenKind::RBracket, "`]`");
        let end = self.consumed_end();
        Expr {
            kind: ExprKind::Array(elements),
            span: Span::new(self.file, start.start, end),
        }
    }

    fn parse_condition(&mut self) -> Expr {
        self.expect(&TokenKind::LParen, "`(`");
        let condition = self.parse_expr();
        self.expect(&TokenKind::RParen, "`)`");
        condition
    }

    fn parse_if(&mut self) -> IfExpr {
        let start = self.bump().span;
        if !self.enter_nesting() {
            return IfExpr {
                condition: Box::new(Expr {
                    kind: ExprKind::Invalid,
                    span: start,
                }),
                then_branch: Block {
                    stmts: Vec::new(),
                    span: start,
                    invalid: true,
                },
                else_branch: None,
                span: start,
            };
        }
        let condition = self.parse_condition();
        let then_branch = self.parse_block();
        let else_branch = if self.eat_keyword(Keyword::Else) {
            if self.at_keyword(Keyword::If) {
                Some(ElseBranch::If(Box::new(self.parse_if())))
            } else {
                Some(ElseBranch::Block(self.parse_block()))
            }
        } else {
            None
        };
        let end = else_branch
            .as_ref()
            .map_or(then_branch.span, ElseBranch::span);
        self.leave_nesting();
        IfExpr {
            condition: Box::new(condition),
            then_branch,
            else_branch,
            span: Span::new(self.file, start.start, end.end),
        }
    }

    fn parse_match(&mut self) -> MatchExpr {
        let start = self.bump().span;
        let operand = self.parse_condition();
        let mut arms = Vec::new();
        let open = self.current().span;
        if self.expect(&TokenKind::LBrace, "`{`") {
            while !self.at_brace_boundary() {
                let arm_start = self.current().span;
                let pattern = self.parse_pattern();
                self.expect(&TokenKind::FatArrow, "`=>`");
                let body = if self.starts_statement_only() {
                    self.parse_block_expr()
                } else {
                    self.parse_expr()
                };
                let span = Span::new(self.file, arm_start.start, body.span.end);
                arms.push(MatchArm {
                    pattern,
                    body,
                    span,
                });
                if self.eat(&TokenKind::Comma) {
                    continue;
                }
                if !self.at_brace_boundary() {
                    self.expected("`,` or `}`");
                }
                break;
            }
            self.close_brace(open);
        }
        let end = self.consumed_end();
        MatchExpr {
            operand: Box::new(operand),
            arms,
            span: Span::new(self.file, start.start, end),
        }
    }

    fn parse_while(&mut self) -> WhileExpr {
        let start = self.bump().span;
        let condition = self.parse_condition();
        let body = self.parse_block();
        WhileExpr {
            condition: Box::new(condition),
            span: Span::new(self.file, start.start, body.span.end),
            body,
        }
    }

    fn parse_for(&mut self) -> ForExpr {
        let start = self.bump().span;
        self.expect(&TokenKind::LParen, "`(`");
        let pattern = self.parse_pattern();
        self.expect_keyword(Keyword::In);
        let iter = self.parse_expr();
        self.expect(&TokenKind::RParen, "`)`");
        let body = self.parse_block();
        ForExpr {
            pattern,
            iter: Box::new(iter),
            span: Span::new(self.file, start.start, body.span.end),
            body,
        }
    }
}

fn let_kind_span(kind: &StmtKind) -> Option<Span> {
    match kind {
        StmtKind::Let(stmt) => Some(stmt.span),
        _ => None,
    }
}

fn is_block_like(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Block(_)
            | ExprKind::UnsafeBlock(_)
            | ExprKind::If(_)
            | ExprKind::Match(_)
            | ExprKind::While(_)
            | ExprKind::For(_)
    )
}

fn expr_is_path_like(kind: &ExprKind) -> bool {
    matches!(kind, ExprKind::Path(_) | ExprKind::Generic(_))
}

fn compound_op(kind: &TokenKind) -> Option<CompoundOp> {
    match kind {
        TokenKind::PlusEq => Some(CompoundOp::Add),
        TokenKind::MinusEq => Some(CompoundOp::Sub),
        TokenKind::StarEq => Some(CompoundOp::Mul),
        TokenKind::SlashEq => Some(CompoundOp::Div),
        TokenKind::PercentEq => Some(CompoundOp::Rem),
        TokenKind::AmpEq => Some(CompoundOp::BitAnd),
        TokenKind::PipeEq => Some(CompoundOp::BitOr),
        TokenKind::CaretEq => Some(CompoundOp::BitXor),
        TokenKind::ShlEq => Some(CompoundOp::Shl),
        TokenKind::ShrEq => Some(CompoundOp::Shr),
        _ => None,
    }
}

enum Infix {
    Cast,
    Named,
    Binary(BinOp, bool),
}

impl Infix {
    fn binding_power(&self) -> (u8, u8) {
        match self {
            Infix::Cast => (BP_CAST, BP_CAST + 1),
            Infix::Named => (BP_NAMED, BP_NAMED + 1),
            Infix::Binary(op, _) => match op {
                BinOp::Mul | BinOp::Div | BinOp::Rem => (BP_PRODUCT, BP_PRODUCT + 1),
                BinOp::Add | BinOp::Sub => (BP_SUM, BP_SUM + 1),
                BinOp::Shl | BinOp::Shr => (BP_SHIFT, BP_SHIFT + 1),
                BinOp::BitAnd => (BP_BITAND, BP_BITAND + 1),
                BinOp::BitXor => (BP_BITXOR, BP_BITXOR + 1),
                BinOp::BitOr => (BP_BITOR, BP_BITOR + 1),
                BinOp::Range => (BP_RANGE, BP_RANGE + 1),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    (BP_COMPARISON, BP_COMPARISON + 1)
                }
                BinOp::And => (BP_AND, BP_AND + 1),
                BinOp::Or => (BP_OR, BP_OR + 1),
            },
        }
    }
}

fn infix_op(kind: &TokenKind) -> Option<Infix> {
    let binary = match kind {
        TokenKind::Keyword(Keyword::As) => return Some(Infix::Cast),
        TokenKind::Backtick => return Some(Infix::Named),
        TokenKind::Star => (BinOp::Mul, false),
        TokenKind::Slash => (BinOp::Div, false),
        TokenKind::Percent => (BinOp::Rem, false),
        TokenKind::Plus => (BinOp::Add, false),
        TokenKind::Minus => (BinOp::Sub, false),
        TokenKind::Shl => (BinOp::Shl, false),
        TokenKind::Shr => (BinOp::Shr, false),
        TokenKind::Amp => (BinOp::BitAnd, false),
        TokenKind::Caret => (BinOp::BitXor, false),
        TokenKind::Pipe => (BinOp::BitOr, false),
        TokenKind::DotDot => (BinOp::Range, true),
        TokenKind::EqEq => (BinOp::Eq, true),
        TokenKind::NotEq => (BinOp::Ne, true),
        TokenKind::Lt => (BinOp::Lt, true),
        TokenKind::LtEq => (BinOp::Le, true),
        TokenKind::Gt => (BinOp::Gt, true),
        TokenKind::GtEq => (BinOp::Ge, true),
        TokenKind::AmpAmp => (BinOp::And, false),
        TokenKind::PipePipe => (BinOp::Or, false),
        _ => return None,
    };
    Some(Infix::Binary(binary.0, binary.1))
}
