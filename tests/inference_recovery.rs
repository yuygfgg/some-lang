use some_lang::compile_source;
use some_lang::frontend::parse_source;
use some_lang::ids::{FileId, Span};
use some_lang::types::definitions::Definitions;
use some_lang::types::infer::{InferenceError, RequestKey, TypeInference, TypeTerm};

#[test]
fn a_bad_condition_does_not_hide_the_type_of_a_later_loop_source() {
    let source = r#"
        struct Token {}
        fn main() -> void {
            let token = Token {};
            if (token) { abort(); }
            let xs = [1, 2];
            for (v in &xs[..]) { let _ = *v; }
        }
    "#;
    let errors = compile_source("condition.lang", source).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = &errors[0];
    let span = error.primary;
    assert_eq!(&source[span.start as usize..span.end as usize], "token");
    assert!(error.message.contains("bool"), "{error:?}");

    let invalid_loop = source.replace("&xs[..]", "42");
    let errors = compile_source("loop.lang", &invalid_loop).unwrap_err();
    assert!(errors
        .iter()
        .any(|error| error.message.contains("not iterable")));
}

#[test]
fn a_failed_request_leaves_independent_requests_and_their_dependents_intact() {
    let file = FileId::from_u32(0);
    let parsed = parse_source(file, "");
    let mut module = Definitions::collect(&parsed.file);
    let types = &mut module.types;
    let mut infer = TypeInference::new(&module.definitions, types);
    let bad = Span::new(file, 0, 1);
    let good = Span::new(file, 2, 3);
    let int = TypeTerm::Resolved(types.i64());
    infer.request_array_literal(
        RequestKey::new(0),
        int.clone(),
        1,
        TypeTerm::Resolved(types.bool()),
        bad,
    );

    // The iterator request has to wait for the next request to bind its source.
    let source = infer.fresh_var(good, "array");
    let item = infer.fresh_var(good, "item");
    let kind = infer.fresh_var(good, "iterator");
    let iter = infer.request_iterate(
        RequestKey::new(1),
        TypeTerm::Var(source),
        TypeTerm::Var(item),
        TypeTerm::Var(kind),
        good,
    );
    let array =
        infer.request_array_literal(RequestKey::new(2), int, 1, TypeTerm::Var(source), good);
    let result = infer.solve(types);
    assert!(matches!(
        result.errors.as_slice(),
        [InferenceError::NotProjectable { span, .. }] if *span == bad
    ));
    assert!(result.resolved_requests.contains_key(&array));
    assert!(result.resolved_requests.contains_key(&iter));
    assert_eq!(result.substitution[&item], types.i64());
}
