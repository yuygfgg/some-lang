//! LSP semantic tokens must be ordered, non-overlapping, and delta encoded.

use lsp_types::{
    SemanticToken, SemanticTokenModifier as Modifier, SemanticTokenType as Type, SemanticTokens,
    SemanticTokensLegend,
};
use some_lang::{frontend::token::TokenKind, ids::Span, source::SourceFile};

use crate::{features::Snapshot, symbols::Kind};

const TYPES: &[Type] = &[
    Type::NAMESPACE,
    Type::FUNCTION,
    Type::METHOD,
    Type::STRUCT,
    Type::ENUM,
    Type::ENUM_MEMBER,
    Type::INTERFACE,
    Type::PROPERTY,
    Type::TYPE_PARAMETER,
    Type::PARAMETER,
    Type::VARIABLE,
    Type::KEYWORD,
    Type::TYPE,
    Type::NUMBER,
    Type::STRING,
    Type::COMMENT,
    Type::OPERATOR,
];

const DECLARATION: u32 = 1;
const BUILTIN: u32 = 2;

pub fn legend() -> SemanticTokensLegend {
    SemanticTokensLegend {
        token_types: TYPES.to_vec(),
        token_modifiers: vec![Modifier::DECLARATION, Modifier::DEFAULT_LIBRARY],
    }
}

impl Kind {
    fn semantic(self) -> Type {
        match self {
            Self::Namespace | Self::LawNamespace => Type::NAMESPACE,
            Self::Law => Type::INTERFACE,
            Self::Marker { .. } => Type::PROPERTY,
            Self::Function => Type::FUNCTION,
            Self::Method => Type::METHOD,
            Self::Struct => Type::STRUCT,
            Self::Enum => Type::ENUM,
            Self::EnumMember => Type::ENUM_MEMBER,
            Self::Interface => Type::INTERFACE,
            Self::Property => Type::PROPERTY,
            Self::TypeParameter => Type::TYPE_PARAMETER,
            Self::Parameter => Type::PARAMETER,
            Self::Variable => Type::VARIABLE,
        }
    }
}

impl Snapshot {
    pub fn semantic_tokens(&self) -> SemanticTokens {
        use TokenKind::*;
        let mut output = Encoder::default();
        let mut comments = self.comments.iter().peekable();
        for (i, token) in self.tokens.iter().enumerate() {
            while let Some(span) = comments.next_if(|s| s.end <= token.span.start) {
                output.push(self.file(), *span, Type::COMMENT, 0);
            }
            let mut flags = 0;
            let ty = match &token.kind {
                Ident(name) => {
                    if self.index.proofs.keyword(&self.tokens, i) {
                        Type::KEYWORD
                    } else if let Some(s) = self.index.resolve(&self.tokens, i) {
                        if token.span == s.name_span {
                            flags |= DECLARATION;
                        }
                        if !s.module.is_valid() {
                            flags |= BUILTIN;
                        }
                        s.kind.semantic()
                    } else if self.index.import_at(token.span.start).is_some() {
                        Type::NAMESPACE
                    } else {
                        // Preserve useful colors in a partially written expression.
                        match (name.as_str(), self.tokens.get(i + 1).map(|t| &t.kind)) {
                            ("private" | "type", Some(Ident(_)))
                            | (
                                "owned",
                                Some(Keyword(some_lang::frontend::token::Keyword::Interface)),
                            )
                            | ("model", Some(LBrace))
                            | ("no_park" | "no_affinity", Some(Semi)) => Type::KEYWORD,
                            ("no_park" | "no_affinity", Some(Ident(next)))
                                if matches!(next.as_str(), "model" | "no_affinity" | "no_park") =>
                            {
                                Type::KEYWORD
                            }
                            (_, Some(LParen)) => Type::FUNCTION,
                            (_, Some(ColonColon)) => Type::NAMESPACE,
                            _ if i > 0 && self.tokens[i - 1].kind == Dot => Type::PROPERTY,
                            _ => Type::VARIABLE,
                        }
                    }
                }
                Keyword(_) => Type::KEYWORD,
                Primitive(_) => {
                    flags |= BUILTIN;
                    Type::TYPE
                }
                Int(_) | Float(_) => Type::NUMBER,
                Str(_) => Type::STRING,
                Fragment(inner) if inner.start > token.span.start + 1 => Type::STRING,
                // An opaque transformation input can contain a DSL or a
                // declaration. Preserve the client's grammar in those gaps.
                Fragment(_) => continue,
                LParen | RParen | LBrace | RBrace | LBracket | RBracket | Comma | Semi | Colon
                | Eof => continue,
                _ => Type::OPERATOR,
            };
            output.push(self.file(), token.span, ty, flags);
        }
        SemanticTokens {
            result_id: None,
            data: output.tokens,
        }
    }
}

#[derive(Default)]
struct Encoder {
    tokens: Vec<SemanticToken>,
    previous_line: u32,
    previous_byte: u32,
}

impl Encoder {
    fn push(&mut self, file: &SourceFile, span: Span, ty: Type, flags: u32) {
        let token_type = TYPES
            .iter()
            .position(|t| *t == ty)
            .expect("semantic token legend") as u32;
        let first = file.line_col(span.start).unwrap().line;
        let last = file.line_col(span.end).unwrap().line;
        for line in first..=last {
            let line_start = file.line_start(line).unwrap();
            let start = span.start.max(line_start);
            let end = span
                .end
                .min(line_start + file.line_text(line).unwrap().len() as u32);
            if start >= end {
                continue;
            }
            let delta_line = line - self.previous_line;
            let anchor = if delta_line == 0 {
                self.previous_byte
            } else {
                line_start
            };
            let units =
                |a: u32, b: u32| file.text()[a as usize..b as usize].encode_utf16().count() as u32;
            self.tokens.push(SemanticToken {
                delta_line,
                delta_start: units(anchor, start),
                length: units(start, end),
                token_type,
                token_modifiers_bitset: flags,
            });
            self.previous_line = line;
            self.previous_byte = start;
        }
    }
}
