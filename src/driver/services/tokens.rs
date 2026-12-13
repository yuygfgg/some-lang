//! Compact lexical snapshots of fragments. Token spellings and trivia stay
//! in the input, so the library can reassemble unedited ranges exactly.
use super::{schema::TokenKind, MAX_PACKET};
use crate::frontend::{lexer::lex_fragment, token::TokenKind as Lexeme};
use crate::ids::FileId;

pub(super) fn lex(text: &str) -> Result<Vec<u8>, String> {
    let output = lex_fragment(FileId::from_u32(0), text);
    if let Some(error) = output.diagnostics.first() {
        let mut bytes = vec![1];
        bytes.extend(error.primary.start.to_le_bytes());
        bytes.extend(error.primary.end.to_le_bytes());
        bytes.extend(error.message.as_bytes());
        return Ok(bytes);
    }

    // The final EOF sentinel has no spelling and is never part of the view.
    let count = output.tokens.len() - 1;
    let size = 5 + count * 9;
    if size > MAX_PACKET {
        return Err("token snapshot exceeds compiler service byte limit".into());
    }
    let mut bytes = Vec::with_capacity(size);
    bytes.push(0);
    bytes.extend((count as u32).to_le_bytes());
    for token in output.tokens.into_iter().take(count) {
        let kind = match token.kind {
            Lexeme::Ident(_) => TokenKind::Ident,
            Lexeme::Keyword(_) => TokenKind::Keyword,
            Lexeme::Primitive(_) => TokenKind::Primitive,
            Lexeme::Int(_) => TokenKind::Int,
            Lexeme::Float(_) => TokenKind::Float,
            Lexeme::Str(_) => TokenKind::String,
            Lexeme::Fragment(_) => TokenKind::Fragment,
            _ => TokenKind::Punct,
        };
        bytes.extend(token.span.start.to_le_bytes());
        bytes.extend(token.span.end.to_le_bytes());
        bytes.push(kind as u8);
    }
    Ok(bytes)
}
