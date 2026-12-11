use some_lang::{
    analysis::limits::AnalysisLimits,
    check_main, compile_source,
    driver::build_runtime_program,
    runtime::{
        ExecutionLimit, ExecutionLimits, ExecutionOutcome, HostServices, Machine, RuntimeErrorKind,
    },
};

struct Echo;
impl HostServices for Echo {
    fn exchange(&mut self, input: &[u8]) -> Result<Vec<u8>, String> {
        match input {
            b"reject" => Err("bad compiler request".into()),
            b"large" => Ok(vec![1; 4096]),
            _ => Ok(input.to_owned()),
        }
    }
}

// Exercise the raw transport separately from the driver's target-root check.
fn execute(source: &str, limits: ExecutionLimits) -> ExecutionOutcome {
    let program = compile_source("transport.lang", source).unwrap();
    let root = program.body_of[&program.entry_main().unwrap().def_id];
    let runtime = build_runtime_program(&program);
    let mut services = Echo;
    let mut machine = Machine::new(&runtime, limits);
    machine.attach_services(&mut services);
    machine.execute(root)
}

#[test]
fn compiler_transport_copies_the_selected_view_and_returns_fresh_storage() {
    let outcome = execute(
        r#"fn main() -> void {
            let @request: Array<u8> = [7, 0, 255, 3];
            let @reply = __meta_exchange(&request[1..3]);
            request[1] = 8;
            push(&mut request, 9);
            if (len(&reply[..]) != 2 || reply[0] != 0 || reply[1] != 255) { abort(); }
            reply[1] = 1;
            push(&mut reply, 5);
            if (request[2] != 255 || len(&reply[..]) != 3) { abort(); }
            let empty = __meta_exchange("");
            if (len(&empty[..]) != 0) { abort(); }
        }"#,
        ExecutionLimits::unlimited(),
    );
    assert!(
        matches!(outcome, ExecutionOutcome::Returned { .. }),
        "{outcome:?}"
    );
}

#[test]
fn invalid_requests_and_oversized_replies_end_execution() {
    let failure = execute(
        r#"fn main() -> void { let _ = __meta_exchange("reject"); }"#,
        ExecutionLimits::unlimited(),
    );
    assert!(
        matches!(failure, ExecutionOutcome::RuntimeError { ref error, .. }
        if error.kind == RuntimeErrorKind::HostService && error.message == "bad compiler request"),
        "{failure:?}"
    );
    let limit = execute(
        r#"fn main() -> void { let _ = __meta_exchange("large"); }"#,
        ExecutionLimits {
            max_cells: Some(100),
            ..ExecutionLimits::unlimited()
        },
    );
    assert!(
        matches!(
            limit,
            ExecutionOutcome::Incomplete {
                limit: ExecutionLimit::Cells,
                ..
            }
        ),
        "{limit:?}"
    );
}

#[test]
fn only_reached_host_calls_are_rejected_for_target_roots() {
    let helper = r#"fn ask() -> void { let _ = __meta_exchange("request"); }
        struct Guard { value: i64; }
        drop(g: &mut Guard) { ask(); }"#;
    for (body, rejected) in [
        ("", false),
        ("if (false) { ask(); }", false),
        ("let f = || ask();", false),
        ("ask();", true),
        ("let f = || ask(); f();", true),
        ("let guard = Guard { value: 1 };", true),
        ("let job = spawn(|| ask()); join(move job);", true),
    ] {
        let src = format!("{helper} fn main() -> void {{ {body} }}");
        let program = compile_source("calls.lang", &src).unwrap();
        let result = check_main(program, &AnalysisLimits::default());
        match result {
            Ok(_) if rejected => panic!("did not reject {body}"),
            Err(errors) => assert!(
                rejected
                    && errors
                        .iter()
                        .any(|e| e.message.contains("compiler host services")),
                "{body}: {errors:?}"
            ),
            _ => (),
        }
    }
}
