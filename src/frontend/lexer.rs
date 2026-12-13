//! UTF-8 lexer with local recovery.
//!
//! The lexer never panics. Invalid input produces a structured diagnostic and
//! a best-effort token so the parser can continue and report further errors.

use crate::diagnostic::{Diagnostic, DiagnosticCode, SyntaxCode};
use crate::ids::{FileId, Span};

use super::token::{
    FloatLiteral, IntBase, IntLiteral, Keyword, PrimitiveType, StringLiteral, Token, TokenKind,
};
mod capture;

/// The result of lexing one file.
#[derive(Debug, Clone)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Lex `text` belonging to `file`.
pub fn lex(file: FileId, text: &str) -> LexOutput {
    lex_with_mode(file, text, false)
}

/// Tokenize a source fragment for a library-defined DSL. Preserve additional
/// ASCII punctuation as tokens while keeping the language's literal rules.
pub(crate) fn lex_fragment(file: FileId, text: &str) -> LexOutput {
    lex_with_mode(file, text, true)
}

fn lex_with_mode(file: FileId, text: &str, extra_punctuation: bool) -> LexOutput {
    if !crate::source::source_length_fits(text.len() as u64) {
        let span = Span::empty(file, 0);
        return LexOutput {
            tokens: vec![Token::new(TokenKind::Eof, span)],
            diagnostics: vec![Diagnostic::new(
                DiagnosticCode::ResourceLimit(crate::diagnostic::ResourceLimitCode::Preparation),
                "source exceeds the 32-bit span limit",
                span,
            )],
        };
    }
    Lexer::new(file, text).run(extra_punctuation)
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    fn new(file: FileId, text: &'a str) -> Self {
        Self {
            file,
            text,
            bytes: text.as_bytes(),
            pos: if text.starts_with('\u{feff}') {
                '\u{feff}'.len_utf8()
            } else {
                0
            },
            tokens: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    fn run(mut self, extra_punctuation: bool) -> LexOutput {
        // A header is ordinary code, including any nested transformation.
        // After its closing parenthesis switch modes before lexing the input.
        let mut parentheses = Vec::new();
        while self.pos < self.bytes.len() {
            self.skip_trivia();
            if self.pos >= self.bytes.len() {
                break;
            }
            let start = self.pos;
            let byte = self.bytes[self.pos];
            match byte {
                b'(' => {
                    let header = self.tokens.last().is_some_and(|t| t.kind == TokenKind::At);
                    parentheses.push(header);
                    self.pos += 1;
                    self.push(TokenKind::LParen, start);
                }
                b')' => {
                    self.pos += 1;
                    self.push(TokenKind::RParen, start);
                    if parentheses.pop() == Some(true) {
                        self.skip_trivia();
                        self.capture_input();
                    }
                }
                b'"' => self.lex_string(),
                b'r' => {
                    if let Some(inner) = self.raw_string() {
                        let spelling = self.text[start..self.pos].to_owned();
                        let value = self.bytes[inner.start as usize..inner.end as usize].to_vec();
                        self.push(TokenKind::Str(StringLiteral { spelling, value }), start);
                    } else {
                        self.lex_ident();
                    }
                }
                b'0'..=b'9' => self.lex_number(),
                b'A'..=b'Z' | b'a'..=b'z' | b'_' => self.lex_ident(),
                _ => self.lex_operator_or_unknown(extra_punctuation),
            }
            if self.pos == start {
                // Defensive progress: every branch above must advance.
                self.pos = start + byte_len_at(self.text, start);
            }
        }
        let eof = Span::empty(self.file, self.pos as u32);
        self.tokens.push(Token::new(TokenKind::Eof, eof));
        LexOutput {
            tokens: self.tokens,
            diagnostics: self.diagnostics,
        }
    }

    fn skip_trivia(&mut self) {
        while self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte == b'/' {
                match self.peek_byte(1) {
                    Some(b'/') => self.skip_line_comment(),
                    Some(b'*') => self.lex_block_comment(),
                    _ => break,
                }
                continue;
            }
            if matches!(byte, b' ' | b'\t' | b'\r' | b'\n' | b'\x0b' | b'\x0c') {
                self.pos += 1;
                continue;
            }
            if byte >= 0x80 {
                if let Some(ch) = self.char_at(self.pos) {
                    if ch.is_whitespace() {
                        self.pos += ch.len_utf8();
                        continue;
                    }
                }
            }
            break;
        }
    }

    fn skip_line_comment(&mut self) {
        self.pos += 2;
        while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\n' | b'\r') {
            self.pos += 1;
        }
    }

    fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn char_at(&self, at: usize) -> Option<char> {
        self.text.get(at..)?.chars().next()
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.file, start as u32, end as u32)
    }

    fn push_diagnostic(&mut self, code: SyntaxCode, message: impl Into<String>, span: Span) {
        self.diagnostics
            .push(Diagnostic::new(DiagnosticCode::Syntax(code), message, span));
    }

    fn lex_block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        while self.pos < self.bytes.len() {
            if self.bytes[self.pos] == b'*' && self.peek_byte(1) == Some(b'/') {
                self.pos += 2;
                return;
            }
            self.pos += 1;
        }
        self.push_diagnostic(
            SyntaxCode::UnterminatedComment,
            "unterminated block comment",
            self.span(start, self.pos),
        );
    }

    fn lex_ident(&mut self) {
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte.is_ascii_alphanumeric() || byte == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let word = &self.text[start..self.pos];
        let kind = keyword_or_ident(word);
        self.tokens
            .push(Token::new(kind, self.span(start, self.pos)));
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        match self.peek_byte(1) {
            Some(b'x') if self.bytes[self.pos] == b'0' => {
                self.lex_radix_integer(start, IntBase::Hex, 16);
                return;
            }
            Some(b'b') if self.bytes[self.pos] == b'0' => {
                self.lex_radix_integer(start, IntBase::Binary, 2);
                return;
            }
            _ => {}
        }

        let mut valid = true;
        let (saw, digits_valid) = self.scan_digits(10);
        valid &= saw && digits_valid;
        let mut is_float = false;

        if self.pos < self.bytes.len()
            && self.bytes[self.pos] == b'.'
            && !matches!(
                self.tokens.last().map(|token| &token.kind),
                Some(TokenKind::Dot)
            )
            && matches!(self.peek_byte(1), Some(b'0'..=b'9'))
        {
            is_float = true;
            self.pos += 1;
            let (fraction_saw, fraction_valid) = self.scan_digits(10);
            valid &= fraction_saw && fraction_valid;
        }

        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'e' | b'E') {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek_byte(0), Some(b'+') | Some(b'-')) {
                self.pos += 1;
            }
            let (exp_saw, exp_valid) = self.scan_digits(10);
            valid &= exp_saw && exp_valid;
        }

        if self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte.is_ascii_alphabetic() || byte == b'_' {
                valid = false;
                while self.pos < self.bytes.len()
                    && (self.bytes[self.pos].is_ascii_alphanumeric()
                        || self.bytes[self.pos] == b'_')
                {
                    self.pos += 1;
                }
            }
        }

        let spelling = self.text[start..self.pos].to_owned();
        if is_float {
            let cleaned = strip_underscores(&spelling);
            let value = cleaned.parse::<f64>().ok();
            if !valid || value.is_none() {
                self.push_diagnostic(
                    SyntaxCode::MalformedLiteral,
                    "malformed floating-point literal",
                    self.span(start, self.pos),
                );
            }
            self.tokens.push(Token::new(
                TokenKind::Float(FloatLiteral { spelling, value }),
                self.span(start, self.pos),
            ));
        } else {
            let value = if valid { cleaned_u128(&spelling) } else { None };
            if !valid || value.is_none() {
                self.push_diagnostic(
                    SyntaxCode::MalformedLiteral,
                    "malformed integer literal",
                    self.span(start, self.pos),
                );
            }
            self.tokens.push(Token::new(
                TokenKind::Int(IntLiteral {
                    spelling,
                    value,
                    base: IntBase::Decimal,
                }),
                self.span(start, self.pos),
            ));
        }
    }

    fn lex_radix_integer(&mut self, start: usize, base: IntBase, radix: u32) {
        self.pos += 2;
        let (saw_digit, separator_valid) = self.scan_digits(radix);
        let mut valid = saw_digit && separator_valid;
        if self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte.is_ascii_alphanumeric() || byte == b'_' {
                valid = false;
                while self.pos < self.bytes.len()
                    && (self.bytes[self.pos].is_ascii_alphanumeric()
                        || self.bytes[self.pos] == b'_')
                {
                    self.pos += 1;
                }
            }
        }
        let spelling = self.text[start..self.pos].to_owned();
        let value = if valid {
            let body = &spelling[2..];
            let cleaned = strip_underscores(body);
            u128::from_str_radix(&cleaned, radix).ok()
        } else {
            None
        };
        if !valid || value.is_none() {
            self.push_diagnostic(
                SyntaxCode::MalformedLiteral,
                "malformed integer literal",
                self.span(start, self.pos),
            );
        }
        self.tokens.push(Token::new(
            TokenKind::Int(IntLiteral {
                spelling,
                value,
                base,
            }),
            self.span(start, self.pos),
        ));
    }

    /// Consume digits of `radix`, allowing underscores only between digits.
    /// Returns `(saw_digit, separators_valid)`.
    fn scan_digits(&mut self, radix: u32) -> (bool, bool) {
        let mut saw_digit = false;
        let mut previous_was_digit = false;
        let mut valid = true;
        while self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte == b'_' {
                if !previous_was_digit {
                    valid = false;
                }
                previous_was_digit = false;
                self.pos += 1;
            } else if digit_value(byte, radix).is_some() {
                saw_digit = true;
                previous_was_digit = true;
                self.pos += 1;
            } else {
                break;
            }
        }
        if saw_digit && !previous_was_digit {
            valid = false;
        }
        (saw_digit, valid)
    }

    fn lex_string(&mut self) {
        let start = self.pos;
        self.pos += 1;
        let mut value = Vec::new();
        let mut terminated = false;
        while self.pos < self.bytes.len() {
            let byte = self.bytes[self.pos];
            if byte == b'"' {
                self.pos += 1;
                terminated = true;
                break;
            }
            if byte == b'\n' || byte == b'\r' {
                break;
            }
            if byte == b'\\' {
                let escape_start = self.pos;
                self.pos += 1;
                let Some(escaped) = self.char_at(self.pos) else {
                    self.push_diagnostic(
                        SyntaxCode::InvalidEscape,
                        "incomplete escape sequence",
                        self.span(escape_start, self.pos),
                    );
                    break;
                };
                match escaped {
                    'n' => value.push(b'\n'),
                    'r' => value.push(b'\r'),
                    't' => value.push(b'\t'),
                    '0' => value.push(0),
                    '"' => value.push(b'"'),
                    '\\' => value.push(b'\\'),
                    _ => {
                        let end = self.pos + escaped.len_utf8();
                        self.push_diagnostic(
                            SyntaxCode::InvalidEscape,
                            format!("invalid escape sequence `\\{escaped}`"),
                            self.span(escape_start, end),
                        );
                    }
                }
                self.pos += escaped.len_utf8();
            } else {
                let Some(ch) = self.char_at(self.pos) else {
                    break;
                };
                let end = self.pos + ch.len_utf8();
                value.extend_from_slice(&self.bytes[self.pos..end]);
                self.pos = end;
            }
        }
        if !terminated {
            self.push_diagnostic(
                SyntaxCode::UnexpectedToken,
                "unterminated string literal",
                self.span(start, self.pos),
            );
        }
        let spelling = self.text[start..self.pos].to_owned();
        self.tokens.push(Token::new(
            TokenKind::Str(StringLiteral { spelling, value }),
            self.span(start, self.pos),
        ));
    }

    fn lex_operator_or_unknown(&mut self, extra_punctuation: bool) {
        let start = self.pos;
        let bytes = self.bytes;
        let len = bytes.len();

        if self.starts_with(b"<<=") {
            self.pos += 3;
            self.push(TokenKind::ShlEq, start);
            return;
        }
        if self.starts_with(b">>=") {
            self.pos += 3;
            self.push(TokenKind::ShrEq, start);
            return;
        }

        let pair = if self.pos + 1 < len {
            Some((bytes[self.pos], bytes[self.pos + 1]))
        } else {
            None
        };
        let three_pair = |a: u8, b: u8| pair == Some((a, b));
        let single = bytes[self.pos];

        let kind = if three_pair(b':', b':') {
            self.pos += 2;
            Some(TokenKind::ColonColon)
        } else if three_pair(b'-', b'>') {
            self.pos += 2;
            Some(TokenKind::Arrow)
        } else if three_pair(b'=', b'>') {
            self.pos += 2;
            Some(TokenKind::FatArrow)
        } else if three_pair(b'.', b'.') {
            self.pos += 2;
            Some(TokenKind::DotDot)
        } else if three_pair(b'=', b'=') {
            self.pos += 2;
            Some(TokenKind::EqEq)
        } else if three_pair(b'!', b'=') {
            self.pos += 2;
            Some(TokenKind::NotEq)
        } else if three_pair(b'<', b'=') {
            self.pos += 2;
            Some(TokenKind::LtEq)
        } else if three_pair(b'>', b'=') {
            self.pos += 2;
            Some(TokenKind::GtEq)
        } else if three_pair(b'&', b'&') {
            self.pos += 2;
            Some(TokenKind::AmpAmp)
        } else if three_pair(b'|', b'|') {
            self.pos += 2;
            Some(TokenKind::PipePipe)
        } else if three_pair(b'<', b'<') {
            self.pos += 2;
            Some(TokenKind::Shl)
        } else if three_pair(b'>', b'>') {
            self.pos += 2;
            Some(TokenKind::Shr)
        } else if three_pair(b'+', b'=') {
            self.pos += 2;
            Some(TokenKind::PlusEq)
        } else if three_pair(b'-', b'=') {
            self.pos += 2;
            Some(TokenKind::MinusEq)
        } else if three_pair(b'*', b'=') {
            self.pos += 2;
            Some(TokenKind::StarEq)
        } else if three_pair(b'/', b'=') {
            self.pos += 2;
            Some(TokenKind::SlashEq)
        } else if three_pair(b'%', b'=') {
            self.pos += 2;
            Some(TokenKind::PercentEq)
        } else if three_pair(b'&', b'=') {
            self.pos += 2;
            Some(TokenKind::AmpEq)
        } else if three_pair(b'|', b'=') {
            self.pos += 2;
            Some(TokenKind::PipeEq)
        } else if three_pair(b'^', b'=') {
            self.pos += 2;
            Some(TokenKind::CaretEq)
        } else {
            self.pos += 1;
            match single {
                b'{' => Some(TokenKind::LBrace),
                b'}' => Some(TokenKind::RBrace),
                b'[' => Some(TokenKind::LBracket),
                b']' => Some(TokenKind::RBracket),
                b',' => Some(TokenKind::Comma),
                b';' => Some(TokenKind::Semi),
                b':' => Some(TokenKind::Colon),
                b'.' => Some(TokenKind::Dot),
                b'=' => Some(TokenKind::Eq),
                b'<' => Some(TokenKind::Lt),
                b'>' => Some(TokenKind::Gt),
                b'+' => Some(TokenKind::Plus),
                b'-' => Some(TokenKind::Minus),
                b'*' => Some(TokenKind::Star),
                b'/' => Some(TokenKind::Slash),
                b'%' => Some(TokenKind::Percent),
                b'&' => Some(TokenKind::Amp),
                b'|' => Some(TokenKind::Pipe),
                b'^' => Some(TokenKind::Caret),
                b'!' => Some(TokenKind::Bang),
                b'~' => Some(TokenKind::Tilde),
                b'?' => Some(TokenKind::Question),
                b'@' => Some(TokenKind::At),
                b if extra_punctuation && b.is_ascii_punctuation() => Some(TokenKind::Punct(b)),
                _ => None,
            }
        };

        if let Some(kind) = kind {
            self.push(kind, start);
        } else {
            // Recover by consuming one complete character.
            self.pos = start;
            let width = byte_len_at(self.text, start);
            let end = start + width;
            self.push_diagnostic(
                SyntaxCode::UnexpectedToken,
                "unexpected character",
                self.span(start, end),
            );
            self.pos = end;
        }
    }

    fn starts_with(&self, needle: &[u8]) -> bool {
        self.bytes
            .get(self.pos..self.pos + needle.len())
            .is_some_and(|slice| slice == needle)
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        let span = self.span(start, self.pos);
        self.tokens.push(Token::new(kind, span));
    }
}

fn keyword_or_ident(word: &str) -> TokenKind {
    let keyword = match word {
        "interface" => Some(Keyword::Interface),
        "impl" => Some(Keyword::Impl),
        "dyn" => Some(Keyword::Dyn),
        "as" => Some(Keyword::As),
        "export" => Some(Keyword::Export),
        "extern" => Some(Keyword::Extern),
        "unsafe" => Some(Keyword::Unsafe),
        "import" => Some(Keyword::Import),
        "break" => Some(Keyword::Break),
        "continue" => Some(Keyword::Continue),
        "drop" => Some(Keyword::Drop),
        "else" => Some(Keyword::Else),
        "enum" => Some(Keyword::Enum),
        "false" => Some(Keyword::False),
        "fn" => Some(Keyword::Fn),
        "for" => Some(Keyword::For),
        "gen" => Some(Keyword::Gen),
        "if" => Some(Keyword::If),
        "in" => Some(Keyword::In),
        "let" => Some(Keyword::Let),
        "match" => Some(Keyword::Match),
        "move" => Some(Keyword::Move),
        "mut" => Some(Keyword::Mut),
        "return" => Some(Keyword::Return),
        "struct" => Some(Keyword::Struct),
        "true" => Some(Keyword::True),
        "vacant" => Some(Keyword::Vacant),
        "while" => Some(Keyword::While),
        "with" => Some(Keyword::With),
        "yield" => Some(Keyword::Yield),
        _ => None,
    };
    if let Some(keyword) = keyword {
        return TokenKind::Keyword(keyword);
    }
    let primitive = match word {
        "bool" => Some(PrimitiveType::Bool),
        "void" => Some(PrimitiveType::Void),
        "never" => Some(PrimitiveType::Never),
        "i8" => Some(PrimitiveType::I8),
        "i16" => Some(PrimitiveType::I16),
        "i32" => Some(PrimitiveType::I32),
        "i64" => Some(PrimitiveType::I64),
        "u8" => Some(PrimitiveType::U8),
        "u16" => Some(PrimitiveType::U16),
        "u32" => Some(PrimitiveType::U32),
        "u64" => Some(PrimitiveType::U64),
        "usize" => Some(PrimitiveType::Usize),
        "f32" => Some(PrimitiveType::F32),
        "f64" => Some(PrimitiveType::F64),
        _ => None,
    };
    if let Some(primitive) = primitive {
        return TokenKind::Primitive(primitive);
    }
    TokenKind::Ident(word.to_owned())
}

fn digit_value(byte: u8, radix: u32) -> Option<u32> {
    let value = if byte.is_ascii_digit() {
        u32::from(byte - b'0')
    } else if (b'a'..=b'f').contains(&byte) {
        u32::from(byte - b'a') + 10
    } else if (b'A'..=b'F').contains(&byte) {
        u32::from(byte - b'A') + 10
    } else {
        return None;
    };
    (value < radix).then_some(value)
}

fn strip_underscores(text: &str) -> String {
    text.chars().filter(|ch| *ch != '_').collect()
}

fn cleaned_u128(spelling: &str) -> Option<u128> {
    strip_underscores(spelling).parse::<u128>().ok()
}

fn byte_len_at(text: &str, at: usize) -> usize {
    text.get(at..)
        .and_then(|rest| rest.chars().next())
        .map_or(1, char::len_utf8)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::FileId;

    fn kinds(text: &str) -> Vec<TokenKind> {
        let file = FileId::from_u32(0);
        let output = lex(file, text);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        output.tokens.into_iter().map(|token| token.kind).collect()
    }

    #[test]
    fn lexes_keywords_and_primitives() {
        let output = kinds("struct fn gen true false i64 usize");
        assert_eq!(output[0], TokenKind::Keyword(Keyword::Struct));
        assert_eq!(output[1], TokenKind::Keyword(Keyword::Fn));
        assert_eq!(output[2], TokenKind::Keyword(Keyword::Gen));
        assert_eq!(output[3], TokenKind::Keyword(Keyword::True));
        assert_eq!(output[4], TokenKind::Keyword(Keyword::False));
        assert_eq!(output[5], TokenKind::Primitive(PrimitiveType::I64));
        assert_eq!(output[6], TokenKind::Primitive(PrimitiveType::Usize));
    }
}
