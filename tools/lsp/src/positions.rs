//! The compiler uses UTF-8 byte offsets. LSP uses UTF-16 code units per line.

use lsp_types::{Position, Range};
use some_lang::{ids::Span, source::SourceFile};

pub fn offset(file: &SourceFile, position: Position) -> Option<u32> {
    let line = file.line_text(position.line)?;
    let mut units = position.character;
    let mut offset = file.line_start(position.line)?;
    for ch in line.chars() {
        if units == 0 {
            break;
        }
        units = units.checked_sub(ch.len_utf16() as u32)?;
        offset += ch.len_utf8() as u32;
    }
    // Positions beyond the last code unit denote the end of the line.
    Some(offset)
}

pub fn position(file: &SourceFile, offset: u32) -> Option<Position> {
    let line = file.line_col(offset)?.line;
    let start = file.line_start(line)?;
    let prefix = file.text().get(start as usize..offset as usize)?;
    let character = prefix.trim_end_matches('\r').encode_utf16().count() as u32;
    Some(Position::new(line, character))
}

pub fn range(file: &SourceFile, span: Span) -> Option<Range> {
    Some(Range::new(
        position(file, span.start)?,
        position(file, span.end)?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use some_lang::source::SourceMap;

    #[test]
    fn handles_surrogates_line_breaks_and_eof() {
        let mut map = SourceMap::new();
        let id = map.add_file("unicode.lang", "λ🦀!\r\n\rA\n").unwrap();
        let file = map.file(id).unwrap();
        for (byte, line, column) in [
            (0, 0, 0),
            (2, 0, 1),
            (6, 0, 3),
            (7, 0, 4),
            (9, 1, 0),
            (10, 2, 0),
            (12, 3, 0),
        ] {
            let pos = Position::new(line, column);
            assert_eq!(position(file, byte), Some(pos));
            assert_eq!(offset(file, pos), Some(byte));
        }
        assert_eq!(offset(file, Position::new(0, 2)), None);
        assert_eq!(offset(file, Position::new(0, 99)), Some(7));
        assert_eq!(offset(file, Position::new(4, 0)), None);
    }
}
