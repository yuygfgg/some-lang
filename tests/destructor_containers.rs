use some_lang::driver::{SomeLangDriver, EXIT_SUCCESS};
use some_lang::source::SourceMap;
#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;

/// Distinct digits identify each resource, and "|" marks the chosen cleanup point.
fn run(program: &str, output: &[u8]) {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("program.lang");
    std::fs::write(
        &path,
        format!(
            "
        struct Token {{ id: i64; }}
        drop(t: &mut Token) {{ print_i64((*t).id); }}
        {program}
    "
        ),
    )
    .unwrap();
    let mut sources = SourceMap::new();
    let result = SomeLangDriver::new(
        &mut sources,
        ["run".to_owned(), path.to_str().unwrap().to_owned()],
    )
    .run();
    assert_eq!(result.code, EXIT_SUCCESS, "{}", result.render(&sources));
    assert_eq!(
        String::from_utf8_lossy(&result.output),
        String::from_utf8_lossy(output)
    );
    #[cfg(feature = "native")]
    {
        use some_lang::analysis::AnalysisLimits;
        use some_lang::driver::{check_main, compile_file};
        let program = compile_file(&mut SourceMap::new(), &path, None).unwrap();
        let checked = check_main(program, &AnalysisLimits::default()).unwrap();
        let result = native::run(&checked, false).unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, output);
    }
}

#[test]
fn checking_field_construction_does_not_run_the_destructor_early() {
    run(
        r#"
        struct Pair { a: Token; b: Token; }
        drop(p: &mut Pair) { print("P"); }
        fn main() -> void {
            {
                let @partial: Pair;
                partial.a.id = 1;
            }
            let @complete: Pair;
            complete.a.id = 2;
            complete.b.id = 3;
            let owner = boxed(move complete);
            print("|");
            drop owner;
        }
        "#,
        b"1|P23",
    );
}

#[test]
fn shared_payload_lives_until_its_last_handle_is_released() {
    run(
        "fn main() -> void {
        let a = shared(Token { id: 1 });
        let b = retain(&a);
        release(move a);
        print(\"|\");
        release(move b);
    }",
        b"|1",
    );
}

#[test]
fn publishing_the_last_claim_cleans_the_shared_payload() {
    run(
        "fn main() -> void {
        let a = shared(Token { id: 1 });
        match (try_claim(&a)) {
            Option::Some(c) => { release(move a); print(\"|\"); publish(move c); },
            Option::None => { abort(); },
        }
    }",
        b"|1",
    );
}

#[test]
fn dropping_multiple_handles_together_finds_the_last_handle() {
    run(
        "struct Handles { a: Shared<Token>; b: Shared<Token>; }
    fn main() -> void {
        let a = shared(Token { id: 1 });
        let b = retain(&a);
        let both = Handles { a: move a, b: move b };
        print(\"|\");
        drop both;
    }",
        b"|1",
    );
}

#[test]
fn joined_result_moves_from_the_worker_to_the_parent() {
    run(
        "fn main() -> void {
        let task = spawn(|| Token { id: 1 });
        let result = join(move task);
        print(\"|\");
        drop result;
    }",
        b"|1",
    );
}

#[test]
fn dropping_a_suspended_generator_cleans_its_saved_locals() {
    run(
        "gen values() -> i64 {
        let stored = Token { id: 1 };
        yield 3;
        print_i64(stored.id);
    }
    fn main() -> void {
        let @frame = values();
        let item = next(&mut frame);
        drop item;
        print(\"|\");
        drop frame;
    }",
        b"|1",
    );
}

#[test]
fn array_clear_drops_elements_before_the_next_statement() {
    run(
        "fn main() -> void {
        let @a = array::<Token>();
        push(&mut a, Token { id: 1 });
        clear(&mut a);
        print(\"|\");
        push(&mut a, Token { id: 2 });
    }",
        b"1|2",
    );
}

#[test]
fn replacing_a_field_destroys_the_old_value_once() {
    run(
        "struct Envelope { item: Token; }
    fn main() -> void {
        let @e = Envelope { item: Token { id: 1 } };
        e.item = Token { id: 2 };
        print(\"|\");
    }",
        b"1|2",
    );
}
