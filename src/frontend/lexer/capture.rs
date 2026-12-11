//! Delimiter scanning for opaque source fragments and raw string literals.

use super::{Lexer, Span, SyntaxCode, TokenKind};

impl Lexer<'_> {
    /// A raw string uses matching fences with zero or more hashes. Return
    /// the interior range, leaving the cursor unchanged for an identifier.
    pub(super) fn raw_string(&mut self) -> Option<Span> {
        let start = self.pos;
        if self.peek_byte(0) != Some(b'r') {
            return None;
        }
        let mut quote = start + 1;
        while self.bytes.get(quote) == Some(&b'#') {
            quote += 1;
        }
        if self.bytes.get(quote) != Some(&b'"') {
            return None;
        }
        let hashes = &self.bytes[start + 1..quote];
        let content = quote + 1;
        self.pos = content;
        while self.pos < self.bytes.len() {
            let next = self.pos + 1;
            if self.bytes[self.pos] == b'"' && self.bytes[next..].starts_with(hashes) {
                let inner = self.span(content, self.pos);
                self.pos = next + hashes.len();
                return Some(inner);
            }
            self.pos = next;
        }
        self.push_diagnostic(
            SyntaxCode::UnexpectedToken,
            "unterminated raw string literal",
            self.span(start, self.pos),
        );
        Some(self.span(content, self.pos))
    }

    pub(super) fn capture_input(&mut self) {
        let start = self.pos;
        let inner = if self.peek_byte(0) == Some(b'{') {
            self.braced_input()
        } else if let Some(inner) = self.raw_string() {
            inner
        } else {
            // Another header or the start of an attached declaration.
            return;
        };
        self.push(TokenKind::Fragment(inner), start);
    }

    /// Only braces, strings and comments control the boundary. In particular
    /// no token or escape diagnostics are produced for the embedded language.
    fn braced_input(&mut self) -> Span {
        let start = self.pos;
        self.pos += 1;
        let mut depth = 1usize;
        while let Some(byte) = self.peek_byte(0) {
            match byte {
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        self.pos += 1;
                        return self.span(start + 1, self.pos - 1);
                    }
                }
                b'/' if self.peek_byte(1) == Some(b'/') => {
                    self.skip_line_comment();
                    continue;
                }
                b'/' if self.peek_byte(1) == Some(b'*') => {
                    self.lex_block_comment();
                    continue;
                }
                b'"' => {
                    self.pos += 1;
                    while let Some(ch) = self.peek_byte(0) {
                        self.pos += 1;
                        match ch {
                            b'"' | b'\n' | b'\r' => break,
                            b'\\' if self.pos < self.bytes.len() => self.pos += 1,
                            _ => {}
                        }
                    }
                    continue;
                }
                b'r' if self.raw_string().is_some() => continue,
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    // An r at the end of an identifier cannot open a fence.
                    while matches!(
                        self.peek_byte(1),
                        Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_')
                    ) {
                        self.pos += 1;
                    }
                }
                _ => {}
            }
            self.pos += 1;
        }
        self.push_diagnostic(
            SyntaxCode::UnexpectedToken,
            "unterminated braced transformation input",
            self.span(start, self.pos),
        );
        self.span(start + 1, self.pos)
    }
}
