//! Parser invariants shared by runtime compilation and literal expansion.

#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

#[test]
fn relative_jumps_widths_and_pattern_diagnostics() {
    let checked = program::checked(
        "pattern.lang",
        r##"
        import /fmt/raw as out;
        import /regex/parse as parser;
        import /regex/code;
        import /unwrap;

        // Wrapping an already emitted group in a repeat or an alternative
        // must preserve every inner jump, including empty branches.
        fn validate(p: &Program) -> void {
            let ops = &(*p).ops[..];
            let @next: usize = 0;
            for (pc in 0..len(ops)) {
                match (ops[pc]) {
                    Op::Set(i, end, _, _) => {
                        if (i != next || i >= end || end > len(&(*p).terms[..])) { abort(); }
                        next = end;
                    },
                    Op::Split(d) => { if (d == 0 || pc + d >= len(ops)) { abort(); } },
                    Op::Jump(d) => { if (d == 0 || pc + d >= len(ops)) { abort(); } },
                    Op::IfUnset(_, d) => { if (d == 0 || pc + d >= len(ops)) { abort(); } },
                    Op::Repeat(_, _, _, after) => {
                        match (ops[pc+after-1]) {
                            Op::Again(d) => { if (d + 1 != after) { abort(); } },
                            _ => abort(),
                        }
                    },
                    Op::Atomic(after) => {
                        match (ops[pc+after-1]) { Op::End => {}, _ => abort(), }
                    },
                    Op::Assert(_, _, after) => {
                        match (ops[pc+after-1]) { Op::End => {}, _ => abort(), }
                    },
                    Op::Accept => { if (pc + 1 != len(ops)) { abort(); } },
                    _ => {},
                }
            }
            if (next != len(&(*p).terms[..])) { abort(); }
        }

        fn parsed(pattern: &[u8]) -> Program {
            let p = parser::compile(pattern, 0, false).unwrap();
            validate(&p);
            move p
        }

        // Each alternative starts with "aba". The remainder is a single
        // ordered set. Repeated literals disappear, a-a is still a range.
        fn folded() -> void {
            let p = parsed(r"aba[xyx]|aba\w|aba[a-ab]|aba[xx]");
            if (len(&p.prefix[..]) != 3 || p.prefix[2].1 != 1 ||
                len(&p.ops[..]) != 2 || len(&p.terms[..]) != 5) { abort(); }
            match (p.ops[0]) { Op::Set(0, 5, false, 32) => {}, _ => abort(), }
            match (p.terms[2]) { Term::Class(Category::Word, false) => {}, _ => abort(), }
            match (p.terms[3]) { Term::Range(97, 97) => {}, _ => abort(), }
        }

        fn common_prefix() -> void {
            let p = parsed("head|header|head(ing|s)+|headache");
            if (len(&p.prefix[..]) != 4 || p.minimum != 4) { abort(); }
            // The first alternative accepts immediately after the prefix.
            match (p.ops[0]) { Op::Split(2) => {}, _ => abort(), }
            match (p.ops[1]) {
                Op::Jump(skip) => {
                    match (p.ops[1+skip]) { Op::Accept => {}, _ => abort(), }
                },
                _ => abort(),
            }
        }

        fn common_tokens() -> void {
            // A shared prefix can leave a single set where a Split would
            // otherwise provide a capture rollback point inside a repeat.
            let p = parsed(r"(?P<t>)(?:\B\1.[^b][^xy]\wa|\B(?P=t).[^b][^xy][\w][bd]|\B\1.[^b][^xy]\wc)");
            if (len(&p.ops[..]) != 10) { abort(); }
            match (p.ops[2]) { Op::At(Anchor::NonBoundary, 32) => {}, _ => abort(), }
            match (p.ops[3]) { Op::Ref(1, 32) => {}, _ => abort(), }
            match (p.ops[4]) { Op::Any(32) => {}, _ => abort(), }
            match (p.ops[5]) { Op::NotChar(98, 32) => {}, _ => abort(), }
            match (p.ops[6]) { Op::Set(0, 2, true, 32) => {}, _ => abort(), }
            match (p.ops[7]) { Op::Set(2, 3, false, 32) => {}, _ => abort(), }
            match (p.ops[8]) { Op::Set(3, 7, false, 32) => {}, _ => abort(), }
            match (p.terms[5]) { Term::Literal(100) => {}, _ => abort(), }

            // Compact discarded prefix terms even if suffixes remain
            // separate, with sets before, inside and after the choice.
            let q = parsed(r"[ef](?:[ab][pq]x|(?:a|b)[rs]y|[ab][tu]z)\s");
            match (q.ops[2]) { Op::Split(4) => {}, _ => abort(), }
            match (q.terms[6]) { Term::Literal(114) => {}, _ => abort(), }
            match (q.terms[9]) { Term::Literal(117) => {}, _ => abort(), }

            let r = parsed("a(?i:b)|a(?i:c)");
            if (len(&r.prefix[..]) != 1) { abort(); }
            match (r.ops[0]) { Op::Split(3) => {}, _ => abort(), }
            for (pattern in [
                r"[ab]a|[ba]b", r"[ab]a|[^ab]b", r"[a-a]a|ab", r"^a|\Ab",
                r"(?-i:a)b|(?-i:a)c", r"(?:(?u:a))b|ac", r"a(?i:)|b",
                r"(?=a)b|(?=a)c", r"(?>a)b|(?>a)c", r"a?b|a?c"
            ]) {
                let choice = parsed(pattern);
                if (len(&choice.prefix[..]) != 0) { abort(); }
                match (choice.ops[0]) { Op::Split(_) => {}, _ => abort(), }
            }
        }

        fn inspect(pattern: &[u8], bytes: bool) -> void {
            match (parser::compile(pattern, 0, bytes)) {
                Result::Ok(p) => {
                    validate(&p);
                    out::write_i64(p.flags as i64);
                    out::write_bytes(" ");
                    out::write_i64(p.groups as i64);
                    out::write_bytes(" ");
                    out::write_i64(p.minimum as i64);
                },
                Result::Err(e) => {
                    out::write_i64(e.offset as i64);
                    out::write_bytes(" ");
                    out::write_bytes(e.message);
                },
            }
            out::write_bytes("\n");
        }
        fn main() -> void {
            folded();
            common_prefix();
            common_tokens();
            for (p in [
                r"(?ix)(?P<π>[xX]) (?:ab|c){2,3}+(?<=\1)\1",
                r"(?x)(?-x:# )\N{EM DASH}",
                r"(?(1)a|b)()",
                r"(?:(?>(a|b)??|)(?=c)){,3}d",
                r"(?<=(?:(?:a{4294967294}){2}){0})",
                r"(?<=(?:x{4294967294}){2})",
                r"(?<=a|bb)z",
                r"(?<=a*)[x",
                r"(?<=([ab])\1)",
                r"(?P<π>.)\2",
                r"(?P<x>)(?P<x>)",
                r"[a-\10]",
                r"a{4294967295}",
                r"a{9,2}",
                r"(?=(?P<x>x))(?<=\1)",
                r"(?iⅩ:a)", // Roman numeral X is an identifier start but not alphabetic
                r"(?iμ:a)",
                r"(?P<x>a)(?(x)b|c|d)",
                r"(?(1073741823x)a|b)",
                r"(?(1073741823)a|b)",
                r"(?(1)a|b)(?i)",
                r"(?i-i:a)",
                r"\x0",
                r"[\8]",
                r"\U00110000",
                r"\N{KEYCAP NUMBER SIGN}",
                "\\1\\"
            ]) { inspect(p, false); }
            inspect(r"(?Li)[^aa]", true);
            inspect(r"(?P<π>.)", true);
            inspect(&[97, 255], false);
            inspect(&[97, 255], true);
        }
        "##,
    );
    native::expect(
        &checked,
        &[false, true],
        0,
        b"98 1 4\n\
          96 0 3\n\
          32 1 1\n\
          32 1 1\n\
          32 0 0\n\
          0 looks too much behind\n\
          0 look-behind requires fixed-width pattern\n\
          7 unterminated character set\n\
          12 cannot refer to group defined in the same lookbehind subpattern\n\
          10 invalid group reference\n\
          11 redefinition of group name\n\
          2 bad character range\n\
          2 the repetition number is too large\n\
          2 min repeat greater than max repeat\n\
          32 1 0\n\
          3 missing -, : or )\n\
          3 unknown flag\n\
          16 conditional backref with more than two branches\n\
          3 bad character in group name\n\
          3 invalid group reference\n\
          9 global flags not at the start of the expression\n\
          5 bad inline flags: flag turned on and off\n\
          0 incomplete escape \\x\n\
          1 bad escape \\8\n\
          0 bad escape \\U\n\
          0 undefined character name\n\
          2 bad escape (end of pattern)\n\
          6 0 1\n\
          4 bad character in group name\n\
          1 invalid UTF-8 pattern\n\
          0 0 2\n",
    );
}
