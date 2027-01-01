//! Local assumptions use call syntax. A declared value with the same
//! name remains an ordinary callee, including in closure capture analysis.

use std::collections::BTreeMap;

use super::ast::{CallExpr, Expr, ExprKind, PathExprSegment, UnaryExpr, UnaryOp};
use super::check::strip_parens;
use crate::diagnostic::{Diagnostic, DiagnosticCode, TypeCode};
use crate::ids::Span;

/// The question that a local unsafe assumption answers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssumptionKind {
    /// An access is separate from each named borrow.
    Disjoint,
    /// A reborrow uses a particular candidate source.
    Target,
    /// The selected element still contains a value.
    Initialized,
}

/// Only the final argument performs an access. Preserve its mode during
/// inference, lowering and the check of a diagnostic replacement.
pub(crate) enum AssumptionAccess<'a> {
    Borrow(&'a UnaryExpr),
    Move(&'a UnaryExpr),
    Copy(&'a Expr),
}

pub(crate) struct SourceAssumption<'a> {
    pub kind: AssumptionKind,
    pub bindings: Vec<&'a PathExprSegment>,
    pub span: Span,
}

/// Nested claims describe one access. No intermediate call produces a value.
pub(crate) struct AssumedAccess<'a> {
    pub claims: Vec<SourceAssumption<'a>>,
    pub expression: &'a Expr,
    pub access: AssumptionAccess<'a>,
}

impl AssumptionKind {
    pub(crate) const ALL: [Self; 3] = [Self::Disjoint, Self::Target, Self::Initialized];

    /// Unqualified spelling in source expressions and diagnostics.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Disjoint => "assume_disjoint",
            Self::Target => "assume_target",
            Self::Initialized => "assume_initialized",
        }
    }

    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.name() == name)
    }

    pub(crate) fn for_call(call: &CallExpr, bound: impl FnOnce(&str) -> bool) -> Option<Self> {
        // Recognize malformed uses before closure capture discovery. Only
        // an unadorned path can pass the operand checks below.
        let mut callee = strip_parens(&call.callee);
        if let ExprKind::Generic(generic) = &callee.kind {
            callee = strip_parens(&generic.base);
        }
        let ExprKind::Path(path) = &callee.kind else {
            return None;
        };
        let [callee] = path.segments.as_slice() else {
            return None;
        };
        let kind = Self::from_name(&callee.name)?;
        (!bound(&callee.name)).then_some(kind)
    }

    pub(crate) fn needs_direct_call(self, span: Span) -> Diagnostic {
        Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            format!(
                "`{}` requires a direct call without type arguments",
                self.name()
            ),
            span,
        )
    }

    pub(crate) fn needs_unsafe(self, span: Span) -> Diagnostic {
        Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            format!(
                "`{}` requires an `unsafe` block in this function or closure",
                self.name()
            ),
            span,
        )
    }

    pub(crate) fn needs_binding(self, span: Span) -> Diagnostic {
        Diagnostic::new(
            DiagnosticCode::Type(TypeCode::Mismatch),
            format!("each leading argument of `{}` must name a local binding or parameter of this function or closure", self.name()),
            span,
        )
    }

    /// Separation applies to either an owned array or a slice. The other
    /// two claims require different sources and cannot describe one access.
    pub(crate) fn compatible_with(self, other: Self) -> Result<(), &'static str> {
        match (self, other) {
            (a, b) if a == b => Err("an access cannot repeat the same assumption"),
            (Self::Disjoint, _) | (_, Self::Disjoint) => Ok(()),
            _ => Err("`assume_initialized` and `assume_target` cannot apply to the same access"),
        }
    }

    /// Resolve each nested callee in the caller's scope. Only the final
    /// expression is evaluated. Keep the claims in innermost-first order.
    pub(crate) fn operands<'a>(
        self,
        mut call: &'a CallExpr,
        resolve: impl Fn(&CallExpr) -> Option<Self>,
    ) -> Result<AssumedAccess<'a>, Diagnostic> {
        let mut claims: Vec<SourceAssumption<'a>> = Vec::new();
        let mut kind = self;
        let expression = loop {
            let (bindings, operand) = kind.arguments(call)?;
            for outer in &claims {
                if let Err(message) = kind.compatible_with(outer.kind) {
                    return Err(Diagnostic::new(
                        DiagnosticCode::Type(TypeCode::Mismatch),
                        message,
                        call.callee.span,
                    )
                    .with_related(outer.span, "enclosing assumption"));
                }
            }
            claims.push(SourceAssumption {
                kind,
                bindings,
                span: call.span,
            });
            if let ExprKind::Call(inner) = &strip_parens(operand).kind {
                if let Some(nested) = resolve(inner) {
                    kind = nested;
                    call = inner;
                    continue;
                }
            }
            break operand;
        };
        claims.reverse();
        let access = kind.require_access(expression)?;
        for outer in claims.iter().skip(1) {
            outer.kind.require_access(expression)?;
        }
        Ok(AssumedAccess {
            claims,
            expression,
            access,
        })
    }

    fn arguments(self, call: &CallExpr) -> Result<(Vec<&PathExprSegment>, &Expr), Diagnostic> {
        if !matches!(call.callee.kind, ExprKind::Path(_)) {
            return Err(self.needs_direct_call(call.callee.span));
        }
        let name = self.name();
        let (operand, anchors) = call
            .args
            .split_last()
            .filter(|(_, anchors)| match self {
                Self::Disjoint => !anchors.is_empty(),
                Self::Target => anchors.len() == 1,
                Self::Initialized => anchors.is_empty(),
            })
            .ok_or_else(|| {
                let expected = match self {
                    Self::Disjoint => "one or more bindings followed by an access",
                    Self::Target => "exactly one binding and one borrow",
                    Self::Initialized => "exactly one indexed access",
                };
                Diagnostic::new(
                    DiagnosticCode::Type(TypeCode::ArityMismatch),
                    format!("`{name}` expects {expected}"),
                    call.span,
                )
            })?;
        let error = |message, span| {
            Diagnostic::new(DiagnosticCode::Type(TypeCode::Mismatch), message, span)
        };
        if let Some(arg) = call.args.iter().find(|arg| arg.vacant) {
            return Err(error(
                format!("`{name}` does not take vacant arguments"),
                arg.span,
            ));
        }
        let mut bindings = Vec::with_capacity(anchors.len());
        let mut seen = BTreeMap::new();
        for anchor in anchors {
            let binding = match &anchor.expr.kind {
                ExprKind::Path(path) if path.segments.len() == 1 => &path.segments[0],
                _ => return Err(self.needs_binding(anchor.span)),
            };
            if let Some(previous) = seen.insert(&binding.name, binding.name_span) {
                return Err(error(
                    format!("duplicate binding `{}` in `{name}`", binding.name),
                    binding.name_span,
                )
                .with_related(previous, "first named here"));
            }
            bindings.push(binding);
        }
        Ok((bindings, &operand.expr))
    }

    fn require_access(self, expression: &Expr) -> Result<AssumptionAccess<'_>, Diagnostic> {
        self.access(expression).ok_or_else(|| {
            let name = self.name();
            let selection = match self {
                Self::Disjoint => "read, move, or borrow an element, or borrow a subslice",
                Self::Target => "borrow an element or subslice of a slice",
                Self::Initialized => "read, move, or borrow an element of an owned array",
            };
            Diagnostic::new(
                DiagnosticCode::Type(TypeCode::Mismatch),
                format!("the last argument of `{name}` must directly {selection}"),
                expression.span,
            )
            .with_note("select from a local binding or parameter")
        })
    }

    pub(crate) fn access(self, expr: &Expr) -> Option<AssumptionAccess<'_>> {
        use AssumptionAccess::*;
        let expr = strip_parens(expr);
        let (access, place) = match &expr.kind {
            ExprKind::Unary(u) if matches!(u.op, UnaryOp::Ref | UnaryOp::RefMut) => {
                (Borrow(u), strip_parens(&u.expr))
            }
            ExprKind::Unary(u) if u.op == UnaryOp::Move && self != Self::Target => {
                (Move(u), strip_parens(&u.expr))
            }
            ExprKind::Index(_) if self != Self::Target => (Copy(expr), expr),
            _ => return None,
        };
        let base = match &place.kind {
            ExprKind::Index(index) => &index.base,
            ExprKind::Slice(slice) if self != Self::Initialized && matches!(access, Borrow(_)) => {
                &slice.base
            }
            _ => return None,
        };
        let base = strip_parens(base);
        let base = match &base.kind {
            ExprKind::Unary(deref) if deref.op == UnaryOp::Deref && self != Self::Initialized => {
                strip_parens(&deref.expr)
            }
            _ => base,
        };
        matches!(&base.kind, ExprKind::Path(path) if path.segments.len() == 1).then_some(access)
    }
}
