#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

#[test]
fn utf8_decode_checks_one_scalar_and_preserves_error_offsets() {
    let checked = program::checked(
        "utf8.lang",
        r#"
        import /utf8 as u;
        import /string as str;

        fn scalar(data: &[u8], i: usize, value: u32, n: usize) -> void {
            if (u::width(data, i) != n) { abort(); }
            match (u::decode(data, i)) {
                Result::Ok((cp, size)) => { if (cp != value || n != size) { abort(); } },
                Result::Err(_) => abort(),
            }
        }

        fn invalid(data: &[u8], i: usize) -> void {
            if (u::width(data, i) != 0) { abort(); }
            match (u::decode(data, i)) {
                Result::Ok(_) => abort(),
                Result::Err(e) => { if (e.offset != i) { abort(); } },
            }
        }

        fn main() -> void {
            let text = "\0é€𐐀";
            scalar(text, 0, 0, 1);
            scalar(text, 1, 0xe9, 2);
            scalar(text, 3, 0x20ac, 3);
            scalar(text, 6, 0x10400, 4);
            invalid(text, 2);
            invalid(text, len(text));
            invalid(text, 99);
            invalid("", 0);
            invalid(&[0xed, 0xa0, 0x80], 0);
            invalid(&[0xc0, 0x80], 0);
            invalid(&[0xf4, 0x90, 0x80, 0x80], 0);
            invalid(&[0x61, 0xf0, 0x90, 0x80], 1);
            scalar(&[0x61, 0xff], 0, 0x61, 1);
            let validated: Result<void, str::Utf8Error> = u::validate(&[0x61, 0xff]);
            match (validated) {
                Result::Ok(_) => abort(),
                Result::Err(e) => { if (e.offset != 1) { abort(); } },
            }
            let @bytes = array::<u8>();
            if (!u::append_scalar(&mut bytes, 0x10ffff)) { abort(); }
            if (u::append_scalar(&mut bytes, 0xdfff) || len(&bytes[..]) != 4) { abort(); }
            scalar(&bytes[..], 0, 0x10ffff, 4);
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"");
}

#[test]
fn string_does_not_shadow_the_json_decoder() {
    program::checked(
        "string-and-json.lang",
        r#"
        import /string;
        import /json;
        fn main() -> void {
            let @c = cursor("true");
            let value: Result<bool, Error> = decode(&mut c);
        }
        "#,
    );
}

#[test]
fn unicode_properties_equivalence_and_character_names() {
    let checked = program::checked(
        "characters.lang",
        r#"
        import /unicode as u;

        fn named(name: &[u8], cp: u32) -> void {
            match (u::lookup(name)) {
                Option::Some(v) => { if (v != cp) { abort(); } },
                Option::None => abort(),
            }
        }

        fn missing(name: &[u8]) -> void {
            match (u::lookup(name)) {
                Option::Some(_) => abort(),
                Option::None => {},
            }
        }

        fn main() -> void {
            if (!u::is_alnum(0xbc) || u::is_decimal(0xbc) || u::is_alnum(95)) { abort(); }
            if (u::is_alpha(0x2169) || !u::is_identifier_start(0x2169) || !u::is_alpha(0x3c0)) { abort(); }
            if (!u::is_decimal(0x1d7f6) || !u::is_space(0x1c) || !u::is_space(0x2003)) { abort(); }
            if (!u::is_identifier("_α𐐀中1") || !u::is_identifier("á")) { abort(); }
            if (u::is_identifier("") || u::is_identifier("0a") || u::is_identifier(&[255])) { abort(); }
            if (u::is_identifier_start(0x301) || !u::is_identifier_continue(0x301)) { abort(); }
            if (!u::case_equal(0x130, 0x131) || u::lower(0x130) != 105 || u::lower(0x131) != 0x131) { abort(); }
            if (!u::case_equal(0x3c2, 0x3c3) || !u::case_equal(0xb5, 0x39c)) { abort(); }
            if (u::upper_first(0x149) != 0x2bc || u::upper_first(0xdf) != 83) { abort(); }
            if (u::case_equal(0x149, 0x2bc)) { abort(); }
            if (!u::case_in_range(0x212a, 65, 90) || !u::case_in_range(0x17f, 97, 122)) { abort(); }
            if (!u::case_in_range(0x10428, 0x10400, 0x10427) || u::case_in_range(91, 65, 90)) { abort(); }
            if (u::is_space(0x110000) || u::lower(0xffffffff) != 0xffffffff) { abort(); }
            named("Greek small letter pi", 0x3c0);
            named("LINE FEED", 10);
            named("VS256", 0xe01ef);
            named("HANGUL SYLLABLE GGWEOSS", 0xafe8);
            named("cjk unified ideograph-4e00", 0x4e00);
            named("TANGUT IDEOGRAPH-18D08", 0x18d08);
            missing("CJK UNIFIED IDEOGRAPH-2A6E0");
            missing("HANGUL SYLLABLE ");
            missing("LATIN SMALL LETTER A ");
            missing("KEYCAP NUMBER SIGN");
        }
        "#,
    );
    native::expect(&checked, &[false, true], 0, b"");
}
