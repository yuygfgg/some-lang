#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

#[test]
fn strings_own_valid_utf8_and_append_atomically() {
    let checked = program::checked(
        "strings.lang",
        r#"
        import /string;
        import /fmt as fmt;

        fn bad(data: &[u8], offset: usize) -> void {
            match (from(data)) {
                Result::Err(e) => { if (e.offset != offset) { abort(); } },
                Result::Ok(_) => abort(),
            }
        }

        fn test() -> Result<void, Utf8Error> {
            let @s = "café".to_string()?;
            let old = clone(&s);
            s.push_str("☀")?;
            match (s.push_str(&[97, 255])) {
                Result::Ok(()) => abort(),
                Result::Err(e) => { if (e.offset != 1) { abort(); } },
            }
            if (!equal(old.as_bytes(), "café") || !equal(s.as_bytes(), "café☀")) { abort(); }
            if (!starts_with(s.as_bytes(), "") || !ends_with(s.as_bytes(), "☀")) { abort(); }
            if (starts_with("a", "ab") || ends_with("", "a")) { abort(); }
            let size = s.byte_len();
            fmt::println("{} {} {}", &[&s, &size, &old]);
            let @buf = into_bytes(move s);
            if (append_scalar(&mut buf, 0xd800) || append_scalar(&mut buf, 0x110000)) { abort(); }
            if (!append_scalar(&mut buf, 0x1f600)) { abort(); }
            let owned = from_utf8(move buf)?;
            print(owned.as_bytes());
            bad(&[0xc0, 0x80], 0);
            bad(&[97, 0xe0, 0x9f, 0xbf], 1);
            bad(&[0xed, 0xa0, 0x80], 0);
            bad(&[0xf4, 0x90, 0x80, 0x80], 0);
            bad(&[0xf0, 0x90], 0);
            bad(&[0xc2, 97], 0);
            Result::Ok(())
        }
        fn main() -> void {
            match (test()) { Result::Ok(()) => {}, Result::Err(_) => abort(), }
        }
    "#,
    );
    native::expect(
        &checked,
        &[false, true],
        0,
        "café☀ 8 café\ncafé☀😀".as_bytes(),
    );
}

#[test]
fn string_storage_is_private_and_noncopyable() {
    for statement in [
        "let forged = String { bytes: [255] };",
        "let @s = new(); push(&mut s.bytes, 255);",
        "let s = new(); let other = s;",
    ] {
        let source = format!("import /string; fn main() -> void {{ {statement} }}");
        some_lang::driver::compile_source("private.lang", &source).unwrap_err();
    }
}
