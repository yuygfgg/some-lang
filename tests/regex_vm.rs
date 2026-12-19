//! CPython 3.14 match order, capture restoration and search windows.

#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

#[test]
fn match_order_lastindex_and_group_spans() {
    let checked = program::checked(
        "match.lang",
        r##"
        import /fmt/raw as out;
        import /regex as re;
        import /unwrap;

        enum Mode { All, Prefix, Full }

        // Each match prints [lastindex span(0) span(1) ...]. A dash is
        // distinct from a participating group whose capture is empty.
        fn show(m: &re::Match) -> void {
            out::write_bytes("[");
            out::write_i64(re::lastindex(m).unwrap_or(0) as i64);
            for (g in 0..re::group_count(re::pattern(m))+1) {
                out::write_bytes(" ");
                match (re::span(m, g)) {
                    Option::Some((a, b)) => {
                        out::write_i64(a as i64);
                        out::write_bytes(":");
                        out::write_i64(b as i64);
                    },
                    Option::None => out::write_bytes("-"),
                }
            }
            out::write_bytes("]");
        }

        fn inspect(pattern: &[u8], text: &[u8], bytes: bool, mode: Mode,
                   pos: usize, endpos: usize) -> Result<void, re::Error> {
            let p = if (bytes) { re::compile_bytes(pattern)? } else { re::compile(pattern)? };
            let @found = false;
            match (mode) {
                Mode::All => {
                    let @it = re::finditer_in(&p, text, pos, endpos)?;
                    for (m in &mut it) { show(&m); found = true; }
                },
                _ => {
                    let result = match (mode) {
                        Mode::Prefix => re::match_in(&p, text, pos, endpos)?,
                        _ => re::fullmatch_in(&p, text, pos, endpos)?,
                    };
                    match (move result) {
                        Option::Some(m) => { show(&m); found = true; },
                        Option::None => {},
                    }
                },
            }
            if (!found) { out::write_bytes("-"); }
            out::write_bytes("\n");
            Result::Ok(())
        }

        fn test() -> Result<void, re::Error> {
            for ((pattern, text, bytes, mode, pos, endpos) in [
                // Empty matches, capture rollback and positive/negative assertions.
                (r"(|a)", "aa", false, Mode::All, 0, 9),
                (r"((a)|(b))+a", "aba", false, Mode::All, 0, 9),
                (r"(a*?)(a)", "aaa", false, Mode::All, 0, 9),
                (r"(?=(a|aa))\1b", "aab", false, Mode::All, 0, 9),
                (r"(?P<name>a)?(?(name)b|c)", "abc", false, Mode::All, 0, 9),
                (r"(?<=(.))\1", "汉汉aa", false, Mode::All, 1, 9),
                (r"(?!(a)b)(a|b)", "acb", false, Mode::All, 0, 9),
                (r"((?(1)a|))+", "aaa", false, Mode::Prefix, 0, 9),
                // On retry a condition can inspect the end mark of its
                // own group. A surrounding repeat restores that mark.
                (r"((a?)(?(1)b|a))\1", "aa", false, Mode::Full, 0, 9),
                (r"((a?)(?(1)b|a)){1}\1", "aa", false, Mode::Full, 0, 9),
                (r"(a?(?(1)b|a))\1", "aa", false, Mode::Full, 0, 9),
                // Even the last failing alternative and final repeat count
                // have to restore marks before an outer retry. A folded
                // character set has no such branch checkpoint.
                (r"((a?)(?:a|.){1}(?(1)b|a))\1", "aaaa", false, Mode::Full, 0, 9),
                (r"((a?)(?:a|b){1}(?(1)b|a))\1", "aaaa", false, Mode::Full, 0, 9),
                (r"((a?)(?:a?){1}(?(1)b|a))\1", "aa", false, Mode::Full, 0, 9),
                (r"((a?)(?:a{1}?){1}(?(1)b|a))\1", "aaaa", false, Mode::Full, 0, 9),
                (r"(()(?:)??(?(1)a|))", "a", false, Mode::Full, 0, 9),
                (r"(()(?:){1}?(?(1)a|))", "a", false, Mode::Full, 0, 9),
                // Identical continuations must not double the work at
                // each input unit. These fit the interpreter step budget.
                (r"(?i)^([^a]|[\s\S])+?b", "😀😀é水水a😀水", true, Mode::Prefix, 0, 99),
                (r"(a|a|a)+b", "aaaaaaaaaaaaaaaaaaaa", false, Mode::Full, 0, 99),
                // A possessive repeat commits each iteration. An atomic
                // group can backtrack until the entire group has matched.
                (r"(aa|a){2}+", "aa", false, Mode::Full, 0, 9),
                (r"(?>(aa|a){2})", "aa", false, Mode::Full, 0, 9),
                (r"(a|ab)b", "abb", false, Mode::Full, 0, 9),
                (r"(?>a|ab)b", "abb", false, Mode::Full, 0, 9),
                // Case-insensitive literals, backreferences and C locale sets.
                (r"(?i)(.)\1", "ΣςIiıi", false, Mode::All, 0, 9),
                (r"(?i)[σ]", "Σς", false, Mode::All, 0, 9),
                (r"(?Li)[^a-z]", "Aa", true, Mode::All, 0, 9),
                (r"(?Li)[^aa]", "Aa", true, Mode::All, 0, 9),
                // Prefix matching can report a zero-width match beyond endpos.
                (r"\b", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"(a)?", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"a?", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"(?:a|b)?", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"(?:a|a)?", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"(?:(?u:a)|b)?", "ab汉d", false, Mode::Prefix, 3, 1),
                (r"(?m)^", "ab\nd", false, Mode::Prefix, 3, 1),
                (r"()", "ab汉d", false, Mode::All, 3, 1),
                (r"()", "ab汉d", false, Mode::Full, 3, 1),
                // Overlapping literal prefixes with and without a regex tail.
                (r"aaa(?!a)", "aaaaaa", false, Mode::All, 0, 9),
                (r"abab(ba|c)", "ababababc!", false, Mode::All, 0, 9),
                (r"汉汉", "x汉汉汉汉", false, Mode::All, 0, 9),
                (r"abc", "zzabc", false, Mode::Prefix, 1, 9),
                (r"abc", "zzabc", false, Mode::Full, 2, 9),
                (r"abc", "zzabc", false, Mode::All, 2, 4)
            ]) { inspect(pattern, text, bytes, mode, pos as usize, endpos as usize)?; }
            Result::Ok(())
        }

        fn main() -> void {
            test().unwrap();
        }
        "##,
    );
    native::expect_with_limits(
        &checked,
        &Default::default(),
        some_lang::runtime::ExecutionLimits::with_instruction_limit(2_000_000),
        &[false, true],
        0,
        b"[1 0:0 0:0][1 0:1 0:1][1 1:1 1:1][1 1:2 1:2][1 2:2 2:2]\n\
          [1 0:3 1:2 0:1 1:2]\n\
          [2 0:1 0:0 0:1][2 1:2 1:1 1:2][2 2:3 2:2 2:3]\n\
          [1 1:3 1:2]\n\
          [1 0:2 0:1][0 2:3 -]\n\
          [1 1:2 0:1][1 3:4 2:3]\n\
          [2 0:1 - 0:1][2 2:3 - 2:3]\n\
          [1 0:3 2:3]\n\
          -\n\
          [1 0:2 0:1 0:0]\n\
          [1 0:2 0:1]\n\
          [1 0:4 0:2 0:0]\n\
          -\n\
          [1 0:2 0:1 0:0]\n\
          [1 0:4 0:2 0:0]\n\
          [1 0:1 0:1 0:0]\n\
          -\n\
          -\n\
          -\n\
          -\n\
          [1 0:2 1:2]\n\
          [1 0:3 0:2]\n\
          -\n\
          [1 2:4 2:3]\n\
          [0 0:1][0 1:2]\n\
          [0 0:1][0 1:2]\n\
          -\n\
          [0 3:3]\n\
          [0 3:3 -]\n\
          -\n\
          -\n\
          [0 3:3]\n\
          [0 3:3]\n\
          [0 3:3]\n\
          -\n\
          -\n\
          [0 3:6]\n\
          [1 4:9 8:9]\n\
          [0 1:3][0 3:5]\n\
          -\n\
          [0 2:5]\n\
          -\n",
    );
}
