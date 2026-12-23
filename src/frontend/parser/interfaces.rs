use super::*;
use crate::frontend::ast::{
    ConstraintArg, ConstraintKind, ConstraintTerm, ImplDef, InterfaceAlias, InterfaceDef,
    MarkerDef, MarkerImpl, Operator, ReceiverSelector,
};

impl Parser {
    pub(super) fn generic_parameters(
        &mut self,
        allow_dependency: bool,
    ) -> (Vec<GenericParam>, Option<usize>) {
        let mut parameters = Vec::new();
        let mut determined_from = None;
        if self.eat(&TokenKind::Lt) {
            if self.eat_gt_in_type_list() {
                self.unexpected_at(
                    self.tokens[self.pos - 1].span,
                    "a generic parameter list requires a name",
                );
                return (parameters, None);
            }
            loop {
                let (name, span) = self.expect_ident("a generic parameter name");
                let bounds = if self.eat(&TokenKind::Colon) {
                    self.constraint_expr(true)
                } else {
                    Vec::new()
                };
                parameters.push(GenericParam { name, span, bounds });
                if self.eat_gt_in_type_list() {
                    break;
                }
                if self.eat(&TokenKind::Arrow) {
                    if !allow_dependency || determined_from.replace(parameters.len()).is_some() {
                        self.unexpected_at(
                            self.tokens[self.pos - 1].span,
                            "only one dependency arrow is allowed in an interface parameter list",
                        );
                    }
                } else if self.eat(&TokenKind::Comma) {
                    if self.eat_gt_in_type_list() {
                        break;
                    }
                } else {
                    self.expected("a comma or closing angle bracket");
                    break;
                }
            }
        }
        (parameters, determined_from)
    }

    pub(super) fn constraint_expr(&mut self, allow_hidden: bool) -> Vec<ConstraintTerm> {
        if !self.enter_nesting() {
            return Vec::new();
        }
        let mut terms = Vec::new();
        let mut op = ConstraintKind::Require;
        loop {
            let start = self.current().span;
            if self.eat(&TokenKind::Bang) {
                if op == ConstraintKind::Remove {
                    self.unexpected_at(start, "cannot remove a negative constraint");
                }
                op = ConstraintKind::Exclude;
            }
            let path = self.parse_expr_path();
            let mut args = Vec::new();
            if self.eat(&TokenKind::Lt) {
                loop {
                    if self.current().kind.is_ident() && self.peek(1).kind == TokenKind::Eq {
                        let (name, span) = self.expect_ident("a hidden type name");
                        self.bump();
                        if !allow_hidden || op != ConstraintKind::Require {
                            self.unexpected_at(
                                span,
                                "hidden parameters require a positive generic constraint",
                            );
                        }
                        if matches!(&self.current().kind, TokenKind::Ident(s) if s == "_") {
                            self.bump();
                        } else {
                            self.expected("`_` in a hidden type binding");
                        }
                        let bounds = if self.eat(&TokenKind::Colon) {
                            self.constraint_expr(true)
                        } else {
                            Vec::new()
                        };
                        args.push(ConstraintArg::Hidden(GenericParam { name, span, bounds }));
                    } else {
                        args.push(ConstraintArg::Type(self.parse_type()));
                    }
                    if self.eat(&TokenKind::Comma) {
                        if self.eat_gt_in_type_list() {
                            break;
                        }
                    } else {
                        self.expect_gt_in_type_list();
                        break;
                    }
                }
            }
            terms.push(ConstraintTerm {
                kind: op,
                path,
                args,
                span: self.span_from(start.start),
            });
            if self.eat(&TokenKind::Plus) {
                op = ConstraintKind::Require;
            } else if self.eat(&TokenKind::Minus) {
                op = ConstraintKind::Remove;
            } else {
                break;
            }
        }
        self.leave_nesting();
        terms
    }

    pub(super) fn parse_receiver_selector(
        &mut self,
        params: &[Parameter],
        interface: bool,
    ) -> Option<ReceiverSelector> {
        if !self.eat_delimiter(TokenKind::Eq) {
            return None;
        }
        let start = self.tokens[self.pos - 1].span;
        if !self.at(&TokenKind::Dot) && !self.current().kind.is_ident() {
            return self.parse_operator_selector(start, params.len(), interface);
        }
        let parameter = if self.at(&TokenKind::Dot) {
            if params.is_empty() {
                self.unexpected_at(start, "a receiver selector needs a receiver parameter");
            }
            0
        } else {
            let (name, span) = self.expect_ident("a receiver parameter name");
            params
                .iter()
                .position(|p| p.name == name)
                .unwrap_or_else(|| {
                    self.unexpected_at(span, format!("unknown receiver parameter `{name}`"));
                    0
                })
        };
        self.expect(&TokenKind::Dot, "`.` before the receiver selector");
        let (name, end) = self.expect_ident("a selector name");
        Some(ReceiverSelector {
            parameter,
            operator: None,
            name,
            name_span: end,
            span: Span::new(self.file, start.start, end.end),
        })
    }

    fn parse_operator_selector(
        &mut self,
        start: Span,
        arity: usize,
        interface: bool,
    ) -> Option<ReceiverSelector> {
        let quoted = self.eat(&TokenKind::Backtick);
        let name_span = self.current().span;
        let op = match (&self.current().kind, arity) {
            (TokenKind::Minus, 1) => Some(Operator::Unary(UnaryOp::Neg)),
            (TokenKind::Plus, 1) => Some(Operator::Unary(UnaryOp::Pos)),
            (TokenKind::Bang, 1) => Some(Operator::Unary(UnaryOp::Not)),
            (TokenKind::Tilde, 1) => Some(Operator::Unary(UnaryOp::BitNot)),
            (kind, 2) => match infix_op(kind) {
                Some(Infix::Binary(op, _)) if op != BinOp::Range => Some(Operator::Binary(op)),
                _ => compound_op(kind).map(Operator::Compound),
            },
            _ => None,
        };
        if !interface {
            self.unexpected("only interface operations can declare an operator selector");
        } else if op.is_none() {
            match arity {
                1 => self.expected("a unary operator selector"),
                2 => self.expected("a binary or compound assignment operator selector"),
                _ => self.unexpected("an operator selector requires one or two parameters"),
            }
        }
        if !matches!(
            self.current().kind,
            TokenKind::Semi | TokenKind::LBrace | TokenKind::Backtick
        ) && !self.at_brace_boundary()
        {
            self.bump();
        }
        if quoted {
            self.expect(
                &TokenKind::Backtick,
                "a closing backtick after the operator",
            );
        }
        op.map(|operator| ReceiverSelector {
            parameter: 0,
            operator: Some(operator),
            name: operator.spelling().to_owned(),
            name_span,
            span: self.span_from(start.start),
        })
    }

    pub(super) fn parse_interface_item(&mut self) -> Item {
        let start = self.current().span;
        let unsafe_ = self.eat_keyword(Keyword::Unsafe);
        let owned = self.at_owned_interface();
        if owned {
            self.bump();
        }
        let kind = if self.eat_keyword(Keyword::Impl) {
            let generics = self.parse_generics();
            let negative = self.eat(&TokenKind::Bang);
            let interface = self.parse_expr_path();
            if self.eat_keyword(Keyword::For) {
                let receiver = self.parse_type();
                self.expect(&TokenKind::Semi, "`;` after the marker implementation");
                return Item {
                    kind: ItemKind::MarkerImpl(MarkerImpl {
                        interface,
                        receiver,
                        generics,
                        negative,
                        unsafe_,
                    }),
                    exported: false,
                    span: self.span_from(start.start),
                };
            }
            if negative {
                self.unexpected_at(
                    interface.span,
                    "a negative implementation requires a marker and a receiver after `for`",
                );
            }
            let arguments = if self.at(&TokenKind::Lt) {
                self.parse_type_args().0
            } else {
                Vec::new()
            };
            let params = self.parse_parameters();
            let result = if self.eat(&TokenKind::Arrow) {
                self.parse_type()
            } else {
                Type {
                    kind: TypeKind::Invalid,
                    vacant: false,
                    span: self.current().span,
                }
            };
            let body = if self.prelude && self.at(&TokenKind::Semi) {
                let span = self.bump().span;
                Block {
                    stmts: vec![],
                    span,
                    invalid: false,
                }
            } else {
                self.parse_callable_body(true)
            };
            let span = Span::new(self.file, start.start, body.span.end);
            let name = format!("<impl@{}:{}>", self.file.index(), start.start);
            let function = FnDef {
                selector: None,
                name,
                name_span: interface.span,
                generics,
                params,
                result,
                body,
                foreign: None,
                span,
            };
            ItemKind::Impl(ImplDef {
                function,
                interface,
                arguments,
                unsafe_,
            })
        } else if self.eat_keyword(Keyword::Interface) {
            if self.at(&TokenKind::Lt) {
                let (generics, determined_from) = self.generic_parameters(true);
                self.expect_keyword(Keyword::Fn);
                let (name, name_span) = self.expect_ident("an interface function name");
                let params = self.parse_parameters();
                self.expect(&TokenKind::Arrow, "`->`");
                let result = self.parse_type();
                let selector = self.parse_receiver_selector(&params, true);
                let end = self.current().span;
                self.expect(&TokenKind::Semi, "`;` after the interface signature");
                let span = self.span_from(start.start);
                let function = FnDef {
                    name,
                    name_span,
                    generics,
                    params,
                    result,
                    selector,
                    foreign: None,
                    span,
                    body: Block {
                        stmts: Vec::new(),
                        span: end,
                        invalid: false,
                    },
                };
                ItemKind::Interface(InterfaceDef {
                    function,
                    determined_from,
                    unsafe_,
                    owned,
                })
            } else {
                let (name, name_span) = self.expect_ident("an interface alias name");
                if self.eat(&TokenKind::Semi) {
                    if owned {
                        self.unexpected_at(
                            start,
                            "marker implementations already belong to the receiver's package",
                        );
                    }
                    return Item {
                        kind: ItemKind::Marker(MarkerDef {
                            name,
                            name_span,
                            unsafe_,
                        }),
                        exported: false,
                        span: self.span_from(start.start),
                    };
                }
                if unsafe_ {
                    self.unexpected_at(start, "an interface alias cannot be declared unsafe");
                }
                if owned {
                    self.unexpected_at(
                        start,
                        "an interface alias cannot restrict implementation ownership",
                    );
                }
                let generics = self.parse_generics();
                self.expect(&TokenKind::Eq, "`=` after the interface alias name");
                let terms = self.constraint_expr(false);
                self.expect(&TokenKind::Semi, "`;` after the interface alias");
                let span = self.span_from(start.start);
                ItemKind::InterfaceAlias(InterfaceAlias {
                    name,
                    name_span,
                    generics,
                    terms,
                    span,
                })
            }
        } else {
            self.expected("`interface` or `impl` after `unsafe`");
            self.recover_to_item();
            ItemKind::Invalid
        };
        Item {
            kind,
            exported: false,
            span: self.span_from(start.start),
        }
    }
}
