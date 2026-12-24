//! Build the ownership model for a C declaration that ends with a semicolon.
//! The signature has passed ABI checking. Ordinary lowering and analysis
//! handle these operations exactly as they handle a written model.

use super::ast::*;
use super::build::{argument, binding, block, call, expr_path, expression, statement, unary};
use crate::ids::Span;

pub(crate) fn default_model(
    params: &[Parameter],
    returns_value: bool,
    span: Span,
) -> (Vec<Parameter>, Block) {
    let mut params = params.to_vec();
    let mut body = Vec::new();
    let mut callbacks = Vec::new();
    for (index, param) in params.iter_mut().enumerate() {
        // The shim can use even an unnamed argument. Internal names also
        // keep a parameter named `model_unknown` from hiding the intrinsic.
        param.name = format!("<ffi:{index}>");
        let arg = expr_path(&param.name, param.name_span);
        match &param.ty.kind {
            TypeKind::Reference {
                mutable: true,
                target,
            } => {
                if matches!(target.kind, TypeKind::Slice(_)) {
                    body.push(write_slice(arg, param));
                } else {
                    body.push(write_value(arg, param));
                }
            }
            TypeKind::Function { params, .. } => callbacks.push(maybe_call(arg, params)),
            _ => {}
        }
    }
    // An iteration can select any one callback. Repeating this choice
    // covers every order, including alternating calls to distinct closures.
    if !callbacks.is_empty() {
        let repeat = WhileExpr {
            condition: Box::new(unknown(span)),
            body: block(callbacks, span),
            span,
        };
        body.push(effect(ExprKind::While(Box::new(repeat)), span));
    }
    if returns_value {
        body.push(statement(
            StmtKind::Expr {
                expr: unknown(span),
                semicolon: false,
            },
            span,
        ));
    }
    (params, block(body, span))
}

fn unknown(span: Span) -> Expr {
    call(expr_path("model_unknown", span), Vec::new(), span)
}

fn effect(kind: ExprKind, span: Span) -> Stmt {
    statement(
        StmtKind::Expr {
            expr: expression(kind, span),
            semicolon: true,
        },
        span,
    )
}

fn write_value(arg: Expr, param: &Parameter) -> Stmt {
    let span = param.span;
    let assign = AssignStmt {
        target: unary(UnaryOp::Deref, arg),
        op: None,
        op_span: span,
        value: unknown(param.ty.span),
        span,
    };
    statement(StmtKind::Assign(assign), span)
}

// The exclusive borrow excludes access through other arguments or callbacks.
fn write_slice(arg: Expr, param: &Parameter) -> Stmt {
    let span = param.span;
    let element = "<ffi:element>";
    let write = ForExpr {
        pattern: binding(element, span),
        iter: Box::new(unary(UnaryOp::RefMut, unary(UnaryOp::Deref, arg))),
        body: block(
            vec![write_value(expr_path(element, param.name_span), param)],
            span,
        ),
        span,
    };
    effect(ExprKind::For(Box::new(write)), span)
}

fn maybe_call(arg: Expr, params: &[Type]) -> Stmt {
    let span = arg.span;
    let args = params
        .iter()
        .map(|ty| argument(unknown(ty.span), false))
        .collect();
    let invoke = LetStmt {
        pattern: Pattern {
            kind: PatternKind::Wildcard,
            span,
        },
        ty: None,
        init: Some(call(arg, args, span)),
        span,
    };
    let branch = IfExpr {
        condition: Box::new(unknown(span)),
        then_branch: block(vec![statement(StmtKind::Let(invoke), span)], span),
        else_branch: None,
        span,
    };
    effect(ExprKind::If(Box::new(branch)), span)
}
