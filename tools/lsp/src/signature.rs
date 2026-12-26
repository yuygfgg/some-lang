//! A recovered call still has a callee and argument spans. Count separators
//! between those spans so commas in closures, tuples and nested calls are local.

use lsp_types::{
    ParameterInformation, ParameterLabel, Position, SignatureHelp, SignatureInformation,
};
use some_lang::{
    frontend::{
        ast::{CallExpr, ExprKind, LawCall},
        token::{Token, TokenKind},
    },
    ids::Span,
    source::SourceMap,
};

use crate::{features::Snapshot, positions, symbols::Kind};

#[derive(Debug)]
pub struct CallSite {
    name: Span,
    callee: Span,
    span: Span,
    arguments: Vec<Span>,
}

impl From<&CallExpr> for CallSite {
    fn from(call: &CallExpr) -> Self {
        let mut callee = &*call.callee;
        if let ExprKind::Generic(generic) = &callee.kind {
            callee = &generic.base;
        }
        let name = match &callee.kind {
            ExprKind::Field(field) => field.field.span(),
            ExprKind::Path(path) => path.segments.last().map_or(path.span, |s| s.name_span),
            _ => Span::synthetic(),
        };
        Self {
            name,
            callee: call.callee.span,
            span: call.span,
            arguments: call.args.iter().map(|arg| arg.span).collect(),
        }
    }
}

impl From<&LawCall> for CallSite {
    fn from(call: &LawCall) -> Self {
        let callee = call.law.span;
        let segment = call.law.name.rsplit("::").next().unwrap_or_default();
        Self {
            name: Span {
                start: callee.end.saturating_sub(segment.len() as u32),
                ..callee
            },
            callee,
            span: call.span,
            arguments: call.args.iter().map(|arg| arg.span).collect(),
        }
    }
}

impl CallSite {
    /// For `make().field`, identify the closing parenthesis and the callee.
    pub fn receiver(&self, tokens: &[Token]) -> Option<(Span, usize)> {
        let next = tokens.partition_point(|token| token.span.start < self.span.end);
        if tokens.get(next)?.kind != TokenKind::Dot {
            return None;
        }
        let close = tokens.get(next.checked_sub(1)?)?;
        if close.kind != TokenKind::RParen || close.span.end != self.span.end {
            return None;
        }
        let callee = tokens.partition_point(|token| token.span.start < self.name.start);
        (tokens.get(callee)?.span == self.name)
            .then_some((Span::empty(close.span.file, close.span.end), callee))
    }

    pub fn map_to_source(&mut self, sources: &SourceMap) -> bool {
        let name = sources.original_span(self.name);
        // Calls synthesized by a transformation have no editable callee.
        if name.is_synthetic() || sources.span_text(name) != sources.span_text(self.name) {
            return false;
        }
        self.name = name;
        self.callee = sources.original_range(self.callee);
        self.span = sources.original_range(self.span);
        for argument in &mut self.arguments {
            *argument = sources.original_range(*argument);
        }
        self.callee.end < self.span.end
    }
}

impl Snapshot {
    pub fn signature_help(&self, position: Position) -> Option<SignatureHelp> {
        let byte = positions::offset(self.file(), position)?;
        let cursor = self.tokens.partition_point(|t| t.span.start < byte);
        let previous = self.tokens.get(cursor.checked_sub(1)?)?;
        let call = self
            .index
            .references
            .calls
            .iter()
            .filter(|call| {
                call.callee.end <= previous.span.start
                    && (byte < call.span.end
                        || (previous.span.end == call.span.end
                            && previous.kind != TokenKind::RParen))
            })
            .max_by_key(|call| call.callee.end)?;
        let index = self
            .tokens
            .partition_point(|t| t.span.start < call.name.start);
        let symbol = self.index.resolve(&self.tokens, index)?;
        if !matches!(
            symbol.kind,
            Kind::Function | Kind::Method | Kind::Interface | Kind::Law
        ) {
            return None;
        }
        // An expansion can map an argument to its header and leave the input
        // fragment after that range. Only an outer comma starts a new slot.
        let started = call.arguments.partition_point(|arg| arg.start < byte);
        let active = match call.arguments[..started].last() {
            // The left operand of an infix call precedes its callee.
            Some(arg) if arg.end <= call.callee.start => 1,
            Some(arg) if previous.kind == TokenKind::Comma && arg.end <= previous.span.start => {
                started
            }
            _ => started.saturating_sub(1),
        };
        let parameters = symbol
            .parameters
            .iter()
            .map(|label| ParameterInformation {
                label: ParameterLabel::Simple(label.clone()),
                documentation: None,
            })
            .collect();
        Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: symbol.detail.clone(),
                parameters: Some(parameters),
                documentation: None,
                active_parameter: None,
            }],
            active_signature: Some(0),
            active_parameter: (active < symbol.parameters.len()).then_some(active as u32),
        })
    }
}
