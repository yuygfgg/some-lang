//! AST constructors for generated interface calls and control flow.
use crate::frontend::ast::*;
use crate::ids::Span;

pub(super) fn binding(name: &str, span: Span) -> Pattern {
    Pattern {
        kind: PatternKind::Binding {
            name: name.into(),
            mutable: false,
            name_span: span,
        },
        span,
    }
}

pub(super) fn path(parts: &[&str], span: Span) -> PathExpr {
    PathExpr {
        segments: parts
            .iter()
            .map(|s| PathExprSegment {
                name: (*s).into(),
                name_span: span,
            })
            .collect(),
        span,
    }
}

pub(super) fn marker_impl(
    marker: &str,
    receiver: Type,
    generics: Vec<GenericParam>,
    unsafe_: bool,
    negative: bool,
) -> Item {
    let span = receiver.span;
    Item {
        exported: false,
        kind: ItemKind::MarkerImpl(MarkerImpl {
            interface: path(&[marker], span),
            receiver,
            generics,
            unsafe_,
            negative,
        }),
        span,
    }
}

pub(super) fn unary(op: UnaryOp, expr: Expr) -> Expr {
    let span = expr.span;
    Expr {
        kind: ExprKind::Unary(UnaryExpr {
            op,
            op_span: span,
            expr: Box::new(expr),
        }),
        span,
    }
}

pub(super) fn argument(expr: Expr, vacant: bool) -> CallArg {
    CallArg {
        vacant,
        span: expr.span,
        expr,
    }
}

pub(super) fn call(callee: Expr, args: Vec<CallArg>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Call(CallExpr {
            callee: Box::new(callee),
            args,
            span,
        }),
        span,
    }
}

pub(super) fn take(expr: &mut Expr) -> Expr {
    std::mem::replace(
        expr,
        Expr {
            kind: ExprKind::Invalid,
            span: expr.span,
        },
    )
}

/// Bind evaluated operands in source order. The generated block is also
/// the cleanup scope for any owner that the call only borrows.
#[derive(Default)]
pub(super) struct Temporaries(Vec<Stmt>);

impl Temporaries {
    pub(super) fn bind(&mut self, name: &str, ty: Option<Type>, init: Expr) -> Expr {
        let span = init.span;
        self.0.push(Stmt {
            span,
            kind: StmtKind::Let(LetStmt {
                pattern: binding(name, span),
                ty,
                init: Some(init),
                span,
            }),
        });
        super::expr_path(name, span)
    }

    pub(super) fn place(&mut self, name: &str, value: Expr) -> Expr {
        if crate::frontend::check::is_place_expr(&value) {
            value
        } else {
            self.bind(name, None, value)
        }
    }

    pub(super) fn finish(mut self, expr: Expr) -> Expr {
        if self.0.is_empty() {
            return expr;
        }
        let span = expr.span;
        self.0.push(Stmt {
            span,
            kind: StmtKind::Expr {
                expr,
                semicolon: false,
            },
        });
        Expr {
            span,
            kind: ExprKind::Block(Block {
                stmts: self.0,
                span,
                invalid: false,
            }),
        }
    }
}
