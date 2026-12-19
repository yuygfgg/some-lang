//! Supply evidence for primitive operator bounds. The normal scalar lowering
//! path handles syntax. A function item can use the same operation in a body.
use super::*;

pub(super) fn supports(op: Operator, ty: PrimitiveType) -> bool {
    use PrimitiveType::*;
    if ty == Bool {
        return matches!(
            op,
            Operator::Unary(UnaryOp::Not)
                | Operator::Binary(BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne)
        );
    }
    if !ty.is_numeric() {
        return false;
    }
    match op {
        Operator::Binary(b) if comparison(b) => true,
        Operator::Unary(UnaryOp::Neg) => matches!(ty, I8 | I16 | I32 | I64 | F32 | F64),
        Operator::Unary(UnaryOp::Pos)
        | Operator::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
        | Operator::Compound(
            CompoundOp::Add | CompoundOp::Sub | CompoundOp::Mul | CompoundOp::Div,
        ) => true,
        Operator::Binary(BinOp::And | BinOp::Or) | Operator::Unary(UnaryOp::Not) => false,
        _ => !matches!(ty, F32 | F64),
    }
}

/// The scalar and function spellings prefer a matching pair if the
/// literal families, fixed operands and known result all permit it.
pub(in crate::frontend::interfaces) fn direct(
    op: Operator,
    inputs: &[Option<Type>],
    literals: &[Option<Literal>],
    expected: Option<&Type>,
) -> Option<PrimitiveType> {
    let mut common = None;
    for (ty, literal) in inputs.iter().zip(literals) {
        if literal.is_some() {
            continue;
        }
        let TypeKind::Primitive(p) = ty.as_ref()?.kind else {
            return None;
        };
        if common.replace(p).is_some_and(|old| old != p) {
            return None;
        }
    }
    let compare = matches!(op, Operator::Binary(b) if comparison(b));
    if let Some(result) = expected.filter(|_| literals.iter().any(Option::is_some)) {
        let TypeKind::Primitive(p) = result.kind else {
            return None;
        };
        if compare {
            if p != PrimitiveType::Bool {
                return None;
            }
        } else if common.replace(p).is_some_and(|old| old != p) {
            return None;
        }
    }
    let common = common.or_else(|| literals[0].map(Literal::default_type))?;
    (supports(op, common) && literals.iter().flatten().all(|l| l.accepts(common))).then_some(common)
}

fn value(op: Operator, span: Span, mut operand: impl FnMut(usize) -> Expr) -> Expr {
    let kind = match op {
        Operator::Unary(op) => ExprKind::Unary(UnaryExpr {
            op,
            op_span: span,
            expr: Box::new(operand(0)),
        }),
        Operator::Binary(op) => ExprKind::Binary(BinaryExpr {
            op,
            op_span: span,
            lhs: Box::new(operand(0)),
            rhs: Box::new(operand(1)),
        }),
        Operator::Compound(_) => unreachable!(),
    };
    Expr { kind, span }
}

/// Materialize arguments before the primitive operation. This preserves
/// eager calls to logical_and and logical_or. Only an explicit type argument
/// fixes the width here. The scalar checker infers other widths at each use.
pub(in crate::frontend::interfaces) fn inline_call(
    f: &FnDef,
    call: &mut CallExpr,
    env: &Bindings,
    explicit: bool,
) -> Option<Expr> {
    let op = f.selector.as_ref()?.operator?;
    if matches!(op, Operator::Compound(_))
        || call.args.len() != f.params.len()
        || call.args.iter().any(|a| a.vacant)
    {
        return None;
    }
    let mut temps = Temporaries::default();
    let raw = value(op, call.span, |i| {
        let ty = explicit.then(|| substitute(&f.params[i].ty, env));
        temps.bind(["<left>", "<right>"][i], ty, take(&mut call.args[i].expr))
    });
    Some(temps.finish(raw))
}

pub(super) fn signatures(op: Operator, f: &FnDef, out: &mut Vec<Item>) {
    // The ordering interfaces in /ops supply the comparison witnesses.
    if matches!(op, Operator::Binary(b) if comparison(b)) {
        return;
    }
    for &kind in PrimitiveType::ALL {
        if !supports(op, kind) {
            continue;
        }
        let span = f.name_span;
        let input = primitive(kind, span);
        let mut fun = f.clone();
        fun.name = format!("<builtin:{}:{}>", f.name, kind.as_str());
        fun.generics.clear();
        for param in &mut fun.params {
            param.ty = input.clone();
        }
        if matches!(op, Operator::Compound(_)) {
            fun.params[0].ty = reference(true, input);
        } else {
            fun.result = input;
        }
        out.push(Item {
            exported: false,
            span,
            kind: ItemKind::Impl(ImplDef {
                interface: build::path(&[&f.name], span),
                arguments: vec![],
                function: fun,
                unsafe_: false,
            }),
        });
    }
}

/// Build a body from the registered signature only when it needs an address.
pub(in crate::frontend::interfaces) fn wrapper(mut fun: FnDef) -> FnDef {
    let span = fun.name_span;
    let op = fun
        .selector
        .take()
        .and_then(|s| s.operator)
        .expect("built-in operator signature");
    let operand = |i: usize| expr_path(&fun.params[i].name, span);
    let kind = match op {
        Operator::Compound(op) => StmtKind::Assign(AssignStmt {
            target: build::unary(UnaryOp::Deref, operand(0)),
            op: Some(op),
            op_span: span,
            value: operand(1),
            span,
        }),
        _ => StmtKind::Expr {
            expr: value(op, span, operand),
            semicolon: false,
        },
    };
    fun.body.stmts.push(Stmt { kind, span });
    fun
}
