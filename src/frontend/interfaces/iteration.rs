use super::build::{argument, binding, call, path, unary};
use super::*;

fn block(stmts: Vec<Stmt>, span: Span) -> Block {
    Block {
        stmts,
        span,
        invalid: false,
    }
}

fn statement(kind: StmtKind, span: Span) -> Stmt {
    Stmt { kind, span }
}

fn expression(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

impl Elaborator {
    /// Evaluate the source once. Match Some into a fresh local so the user's
    /// pattern retains the ordinary irrefutable let-pattern check.
    pub(super) fn cursor_loop(
        &mut self,
        f: &mut ForExpr,
        source: Type,
        outer: &Scope,
    ) -> Outcome<Block> {
        let span = f.span;
        let temp = "<for:cursor>";
        let item = "<for:item>";
        let mut scope = outer.clone();
        scope.locals.remove("next");
        scope
            .locals
            .insert(temp.into(), Local::new(Some(source.clone())));
        let dynamic = matches!(&source.kind, TypeKind::Reference {target, ..} if matches!(target.kind, TypeKind::Dyn(_)));
        let mut receiver = expr_path(temp, span);
        if !dynamic {
            receiver = unary(UnaryOp::RefMut, unary(UnaryOp::Deref, receiver));
        }
        let mut step = call(
            expr_path("next", span),
            vec![argument(receiver, false)],
            span,
        );
        let option = self.expr(&mut step, &mut scope, None)?;
        let element = option.and_then(|t| match t.kind {
            TypeKind::Path(p) => p.segments.into_iter().next()?.args.into_iter().next(),
            _ => None,
        });
        let mut scope = outer.clone();
        self.bind_pattern(&mut f.pattern, element, &mut scope)?;
        self.block(&mut f.body, &mut scope, None)?;
        let bind = |pattern, value| {
            statement(
                StmtKind::Let(LetStmt {
                    pattern,
                    ty: None,
                    init: Some(value),
                    span,
                }),
                span,
            )
        };
        let mut body = std::mem::take(&mut f.body.stmts);
        body.insert(
            0,
            bind(
                f.pattern.clone(),
                unary(UnaryOp::Move, expr_path(item, span)),
            ),
        );
        let arm = |tag, payload, stmts| MatchArm {
            pattern: Pattern {
                kind: PatternKind::Variant {
                    path: path(&["Option", tag], span),
                    payload,
                },
                span,
            },
            body: expression(ExprKind::Block(block(stmts, span)), span),
            span,
        };
        let arms = vec![
            arm("Some", Some(vec![binding(item, span)]), body),
            arm("None", None, vec![statement(StmtKind::Break, span)]),
        ];
        let match_step = expression(
            ExprKind::Match(Box::new(MatchExpr {
                operand: Box::new(step),
                arms,
                span,
            })),
            span,
        );
        let effect = |expr| {
            statement(
                StmtKind::Expr {
                    expr,
                    semicolon: true,
                },
                span,
            )
        };
        let repeat = expression(
            ExprKind::While(Box::new(WhileExpr {
                condition: Box::new(expression(ExprKind::Bool(true), span)),
                body: block(vec![effect(match_step)], span),
                span,
            })),
            span,
        );
        Ok(block(
            vec![bind(binding(temp, span), (*f.iter).clone()), effect(repeat)],
            span,
        ))
    }
}
