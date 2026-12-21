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
            TypeKind::Reference { mutable: true, .. } => body.push(write_bytes(arg, param)),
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

// Each byte of an exclusive slice can keep its old value or take any new
// value. The borrow excludes access through other arguments or callbacks.
fn write_bytes(arg: Expr, param: &Parameter) -> Stmt {
    let span = param.span;
    let byte = "<ffi:byte>";
    let assign = AssignStmt {
        target: unary(UnaryOp::Deref, expr_path(byte, param.name_span)),
        op: None,
        op_span: span,
        value: unknown(param.ty.span),
        span,
    };
    let write = ForExpr {
        pattern: binding(byte, span),
        iter: Box::new(unary(UnaryOp::RefMut, unary(UnaryOp::Deref, arg))),
        body: block(vec![statement(StmtKind::Assign(assign), span)], span),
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
