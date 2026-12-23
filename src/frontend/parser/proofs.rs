//! Proof syntax is restricted to declarations and named statements. No law
//! argument can evaluate an expression or alter a runtime overload decision.

use super::*;
use crate::frontend::ast::{
    LawCall, LawDef, LawParam, LawParamKind, ProofBinding, ProofBlock, ProofDecl, ProofDeclKind,
    ProofGoal, ProofMarker, ProofName,
};
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

/// A Lean module exports a list of parameter declarations in source syntax.
/// Parse it with the same grammar as the parameters of a composite law.
pub(crate) fn parse_law_params(text: &str) -> Result<Vec<LawParam>, String> {
    let mut parser = Parser::new(FileId::INVALID, lexer::lex(FileId::INVALID, text));
    let mut params = Vec::new();
    parser.law_parameters(&mut params, TokenKind::Eof);
    parser.expect(&TokenKind::Eof, "end of law signature");
    if let Some(error) = parser.diagnostics.into_iter().next() {
        return Err(error.message);
    }
    if !parser.sites.is_empty() {
        return Err("a Lean law signature cannot contain a source transformation".into());
    }
    Ok(params)
}

impl Parser {
    fn proof_ident(&mut self, what: &str) -> ProofName {
        let (name, span) = self.expect_ident(what);
        ProofName { name, span }
    }

    fn proof_path(&mut self) -> ProofName {
        let mut path = self.proof_ident("a name");
        while self.eat(&TokenKind::ColonColon) {
            let (segment, span) = self.expect_ident("a path segment after `::`");
            path.name.push_str("::");
            path.name.push_str(&segment);
            path.span.end = span.end;
        }
        path
    }

    fn proof_argument(&mut self) -> ProofName {
        if let TokenKind::Primitive(ty) = self.current().kind {
            ProofName {
                name: ty.as_str().to_owned(),
                span: self.bump().span,
            }
        } else {
            self.proof_path()
        }
    }

    fn law_parameters(&mut self, params: &mut Vec<LawParam>, end: TokenKind) {
        while !self.at(&end) && !self.at(&TokenKind::Eof) {
            let name = self.proof_ident("a law parameter name");
            let kind = if !self.eat(&TokenKind::Colon) {
                LawParamKind::Type(Vec::new())
            } else if self.at_keyword(Keyword::Fn) {
                LawParamKind::Callable(self.parse_type())
            } else if self.at_word("type") {
                self.bump();
                LawParamKind::Type(Vec::new())
            } else {
                LawParamKind::Type(self.constraint_expr(false))
            };
            params.push(LawParam {
                span: self.span_from(name.span.start),
                name,
                kind,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let mut names = BTreeMap::new();
        for param in params {
            if let Some(first) = names.insert(&param.name.name, param.name.span) {
                self.duplicate_proof_name(
                    "law parameter",
                    &param.name.name,
                    param.name.span,
                    first,
                );
            }
        }
    }

    fn duplicate_proof_name(&mut self, kind: &str, name: &str, span: Span, first: Span) {
        self.diagnostics.push(
            Diagnostic::new(
                DiagnosticCode::Syntax(SyntaxCode::UnexpectedToken),
                format!("duplicate {kind} `{name}`"),
                span,
            )
            .with_related(first, "first declaration here"),
        );
    }

    fn law_call(&mut self, law: ProofName) -> LawCall {
        let mut args = Vec::new();
        if self.expect(&TokenKind::LParen, "`(` after the law name") {
            while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof) {
                args.push(self.proof_argument());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)` after the law arguments");
        }
        LawCall {
            span: self.span_from(law.span.start),
            law,
            args,
        }
    }

    pub(super) fn parse_law(&mut self, exported: bool) -> LawDef {
        let start = self.bump().span.start;
        let name = self.proof_ident("a law name");
        let mut params = Vec::new();
        self.expect(&TokenKind::LParen, "`(` after the law name");
        self.law_parameters(&mut params, TokenKind::RParen);
        self.expect(&TokenKind::RParen, "`)`");
        let mut members = Vec::new();
        if self.expect(&TokenKind::Eq, "`=` and the law definitions to combine") {
            loop {
                let member = self.proof_path();
                members.push(self.law_call(member));
                if !self.eat(&TokenKind::Plus) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::Semi, "`;`");
        LawDef {
            name,
            exported,
            params,
            members,
            span: self.span_from(start),
        }
    }

    fn proof_bindings(&mut self) -> Vec<ProofBinding> {
        let mut bindings = Vec::new();
        if !self.eat(&TokenKind::LBracket) {
            return bindings;
        }
        let mut seen = BTreeMap::new();
        if self.at(&TokenKind::RBracket) {
            self.expected("a parameter binding");
        }
        while !self.at(&TokenKind::RBracket) && !self.at(&TokenKind::Eof) {
            let parameter = self.proof_ident("a parameter to specialize");
            if let Some(first) = seen.insert(parameter.name.clone(), parameter.span) {
                self.duplicate_proof_name("proof binding", &parameter.name, parameter.span, first);
            }
            self.expect(&TokenKind::Eq, "`=`");
            let value = self.proof_argument();
            bindings.push(ProofBinding { parameter, value });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBracket, "`]` after the proof bindings");
        bindings
    }

    pub(super) fn parse_proof_decl(&mut self) -> ProofDecl {
        let start = self.bump().span.start;
        let root = if self.at(&TokenKind::LBrace) {
            None
        } else {
            if self.at_keyword(Keyword::Fn) {
                self.unexpected("write the function name directly after `prove`");
                self.bump();
            }
            let name = self.proof_path();
            if self.at(&TokenKind::LParen) {
                let call = self.law_call(name);
                self.expect(&TokenKind::Semi, "`;`");
                return ProofDecl {
                    kind: ProofDeclKind::Law(call),
                    span: self.span_from(start),
                };
            }
            Some(name)
        };
        let bindings = self.proof_bindings();
        let mut block = ProofBlock {
            root,
            bindings,
            given: Vec::new(),
            goals: Vec::new(),
        };
        let open = self.current().span;
        if self.expect(&TokenKind::LBrace, "`{` to start the proof goals") {
            while !self.at_brace_boundary() {
                if self.at_word("given") {
                    if block.root.is_none() {
                        self.unexpected("a program proof cannot assume a law");
                    } else if !block.goals.is_empty() {
                        self.unexpected("write all `given` premises before the first proof goal");
                    }
                    self.bump();
                    let name = self.proof_path();
                    block.given.push(self.law_call(name));
                } else if self.at_word("reach") || self.at_word("holds") {
                    let reach = self.at_word("reach");
                    let start = self.bump().span.start;
                    let function = if block.root.is_none() {
                        Some(self.proof_path())
                    } else {
                        None
                    };
                    self.expect(&TokenKind::Hash, "`#` before the marker name");
                    let marker = self.proof_ident("a marker name");
                    block.goals.push(ProofGoal {
                        reach,
                        function,
                        marker,
                        span: self.span_from(start),
                    });
                } else {
                    self.expected("a `given`, `reach` or `holds` clause");
                    while !self.at_brace_boundary() && !self.at(&TokenKind::Semi) {
                        self.bump();
                    }
                }
                self.expect(&TokenKind::Semi, "`;`");
            }
            if block.goals.is_empty() {
                self.unexpected("a proof block needs a `reach` or `holds` goal");
            }
            self.close_brace(open);
        }
        ProofDecl {
            kind: ProofDeclKind::Block(block),
            span: self.span_from(start),
        }
    }

    pub(super) fn parse_marker(&mut self) -> Stmt {
        let start = self.bump().span.start;
        let (name, name_span) = self.expect_ident("a marker name after `#`");
        let assertion = self.at_word("assert");
        let index = self.markers.len();
        self.markers.push(ProofMarker {
            name,
            name_span,
            assertion,
            span: name_span,
        });
        let kind = if assertion {
            self.bump();
            ExprKind::Proof(ProofKind::Assert, Some(Box::new(self.parse_expr())))
        } else {
            ExprKind::Proof(ProofKind::Marker, None)
        };
        let span = self.span_from(start);
        self.markers[index].span = span;
        self.expect(&TokenKind::Semi, "`;` after the marker");
        Stmt {
            kind: StmtKind::Expr {
                expr: Expr { kind, span },
                semicolon: true,
            },
            span: self.span_from(start),
        }
    }

    pub(super) fn check_marker_names(&mut self, first: usize) {
        let mut names = BTreeMap::new();
        for index in first..self.markers.len() {
            let marker = &self.markers[index];
            if let Some(previous) = names.insert(marker.name.clone(), marker.name_span) {
                let name = format!("#{}", marker.name);
                self.duplicate_proof_name("marker", &name, marker.name_span, previous);
            }
        }
    }
}
