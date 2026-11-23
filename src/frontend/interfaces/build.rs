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
