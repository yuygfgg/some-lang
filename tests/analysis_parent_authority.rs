//! Final-round analysis regressions: parent-authority suspension, suspended
//! frames stored in owned arrays, and yielded owners with internal element
//! loans.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, compile, run as accepts_and_runs};
use some_lang::driver::build_runtime_program;
use some_lang::runtime::{ExecutionLimits, ExecutionOutcome, Machine};

fn run_without_check(name: &str, source: &str) -> ExecutionOutcome {
    let program = compile(name, source);
    let main = program.definitions.value("main").expect("main").def_id;
    let body = *program.body_of.get(&main).expect("main body");
    let runtime = build_runtime_program(&program);
    let mut machine = Machine::new(&runtime, ExecutionLimits::unlimited());
    machine.execute(body)
}

#[test]
fn returned_reborrow_suspends_the_surviving_parent() {
    assert_eq!(
        accepts_and_runs(
            "fix3_returned_child_only_write.lang",
            "fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
             fn main() -> void {\n\
                 let @x: i64 = 1;\n\
                 let r = &mut x;\n\
                 let c = f(&mut *r);\n\
                 *c = 2;\n\
                 drop c;\n\
                 drop r;\n\
                 print_i64(x);\n\
             }\n",
        ),
        b"2"
    );
    let source = "fn f(r: &mut i64) -> &mut i64 { &mut *r }\n\
         fn main() -> void {\n\
             let @x: i64 = 1;\n\
             let r = &mut x;\n\
             let c = f(&mut *r);\n\
             *r = 2;\n\
             *c = 3;\n\
             drop c;\n\
             drop r;\n\
             print_i64(x);\n\
         }\n";
    rejects("fix3_parent_write_with_live_child.lang", source);
    assert!(
        matches!(
            run_without_check("fix3_parent_write_with_live_child.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must also reject a parent write while the child loan is live"
    );
}

#[test]
fn a_field_child_suspends_all_access_through_the_parent_reference() {
    let source = "struct S { a: i64; b: i64; }\n\
         fn main() -> void {\n\
             let @s = S { a: 1, b: 2 };\n\
             let r = &mut s;\n\
             let ca = &mut (*r).a;\n\
             print_i64((*r).b);\n\
             drop ca;\n\
             drop r;\n\
             print(\"\\n\");\n\
         }\n";
    rejects("fix3_field_ref_sibling_read.lang", source);
    assert!(
        matches!(
            run_without_check("fix3_field_ref_sibling_read.lang", source),
            ExecutionOutcome::ResourceViolation { .. }
        ),
        "the concrete runtime must reject a read through a suspended parent reference"
    );
}

#[test]
fn a_frame_stored_in_the_dropped_array_is_an_internal_holder() {
    assert_eq!(
        accepts_and_runs(
            "fix3_array_push_after_resume.lang",
            r#"gen each_mut(xs: &mut [i64; 3]) -> &mut i64 { let @i: usize = 0; while (i < 3) { yield &mut (*xs)[i]; i += 1; } }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @xs: [i64; 3] = [1, 2, 3];
    let @ys: [i64; 3] = [4, 5, 6];
    let @a = wrap(each_mut(&mut xs));
    let x = next(&mut a[0]);
    drop x;
    push(&mut a, each_mut(&mut ys));
    drop a;
    print_i64(1);
}
"#,
        ),
        b"1"
    );
}

#[test]
fn a_yielded_owner_with_an_internal_loan_stays_suspended() {
    let handle = "gen g() -> Array<i64> {\n\
         let @a: Array<i64> = [1, 2, 3];\n\
         let r = &a[0];\n\
         yield move a;\n\
     }\n\
     fn main() -> void {\n\
         let @it = g();\n\
         let x = next(&mut it);\n\
         match (move x) {\n\
             Option::Some(arr) => {\n\
                 print_i64(arr[0]);\n\
                 print_i64(arr[1]);\n\
                 print_i64(arr[2]);\n\
                 print(\" \");\n\
                 drop arr;\n\
             },\n\
             Option::None => { print_i64(-1); },\n\
         }\n\
         let y = next(&mut it);\n\
         match (move y) { Option::Some(z) => { drop z; print_i64(9); }, Option::None => { print(\"done\"); } }\n\
         print(\"\\n\");\n\
     }\n";
    rejects("fix3_yield_array_handle.lang", handle);

    assert_eq!(
        accepts_and_runs(
            "fix3_yield_array_ok.lang",
            "gen g() -> Array<i64> {\n\
                 let @a: Array<i64> = [1, 2, 3];\n\
                 let r = &a[0];\n\
                 yield move a;\n\
             }\n\
             fn main() -> void {\n\
                 let @it = g();\n\
                 let x = next(&mut it);\n\
                 match (move x) {\n\
                     Option::Some(@arr) => {\n\
                         print_i64(arr[0]);\n\
                         print_i64(arr[1]);\n\
                         print_i64(arr[2]);\n\
                         print(\" \");\n\
                         let y = next(&mut it);\n\
                         match (move y) { Option::Some(z) => { drop z; print_i64(9); }, Option::None => { print(\"done \"); } }\n\
                         print_i64(arr[1]);\n\
                         drop arr;\n\
                     },\n\
                     Option::None => { print_i64(-1); },\n\
                 }\n\
                 print(\"\\n\");\n\
             }\n",
        ),
        b"123 done 2\n"
    );
}

#[test]
fn shared_borrow_of_a_record_blocks_moving_its_field() {
    rejects(
        "shared_borrow_of_a_record_blocks_moving_its_field.lang",
        r#"struct P { a: i64; b: Array<i64>; }
fn main() -> void {
    let @p: P = P { a: 1, b: [3] };
    let r = &p;
    let q = move p.b;
    drop r;
    drop q;
    drop p;
}"#,
    );
}

#[test]
fn reborrow_returned_through_a_helper_suspends_the_parent() {
    rejects(
        "reborrow_returned_through_a_helper_suspends_the_parent.lang",
        r#"fn f(r: &mut i64) -> &mut i64 { &mut *r }
fn g(r: &mut i64) -> &mut i64 { f(r) }
fn main() -> void {
    let @x: i64 = 1;
    let r = &mut x;
    let c = g(&mut *r);
    *r = 2;
    drop c;
    drop r;
    print_i64(x);
}"#,
    );
}

#[test]
fn a_match_extracted_yielded_reference_blocks_generator_reentry() {
    rejects(
        "a_match_extracted_yielded_reference_blocks_generator_reentry.lang",
        r#"gen g(x: &mut i64) -> &mut i64 {
    yield move x;
}
fn main() -> void {
    let @v: i64 = 5;
    let @g = g(&mut v);
    let item = match (next(&mut g)) { Option::Some(x) => { move x }, Option::None => { abort(); } };
    match (next(&mut g)) { Option::Some(x) => { drop x; print("B"); }, Option::None => { print("N"); } }
    print("\n");
    drop item;
    drop g;
}"#,
    );
}

#[test]
fn an_array_of_initial_generator_frames_can_grow() {
    let output = accepts_and_runs(
        "an_array_of_initial_generator_frames_can_grow.lang",
        r#"fn wrap<T>(x: T) -> Array<T> {
    let @a = array::<T>();
    push(&mut a, move x);
    move a
}
gen g() -> &mut i64 {
    let @s: [i64; 1] = [5];
    let r = &mut s;
    yield &mut (*r)[0];
}
fn main() -> void {
    let @a = wrap(g());
    push(&mut a, g());
    print_i64(9);
    print("\n");
    drop a;
}"#,
    );
    assert_eq!(output, b"9\n");
}

#[test]
fn dropping_an_array_of_frames_releases_external_parameter_loans() {
    let output = accepts_and_runs(
        "dropping_an_array_of_frames_releases_external_parameter_loans.lang",
        r#"gen g(xs: &mut i64) -> i64 { yield *xs; }
fn wrap<T>(x: T) -> Array<T> { let @a = array::<T>(); push(&mut a, move x); move a }
fn main() -> void {
    let @x: i64 = 1;
    let @a = wrap(g(&mut x));
    print_i64(len(&a[..]) as i64);
}"#,
    );
    assert_eq!(output, b"1");
}
