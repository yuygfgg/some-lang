//! An erased wrapper can capture another instance of the same generic body.

#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn reject(source: &str, expected: CapabilityCode) {
    let errors = program::capability_rejection("closure_shape.lang", source);
    assert!(
        errors
            .iter()
            .any(|e| e.code == DiagnosticCode::Capability(expected)),
        "{errors:?}"
    );
}

#[test]
fn a_range_loop_calls_a_distinct_one_shot_field_in_each_row() {
    let source = r#"
struct Commands { next: fn() -> i64; finish: fn() -> i64; }
struct Row { commands: Commands; }
fn row(n: i64) -> Row {
    Row { commands: Commands {
        next: || with (x = 0) { x += 1; x },
        finish: || with (v = boxed(n)) unbox(move v),
    } }
}
fn run(@rows: Array<Row>) -> i64 {
    let @total = 0;
    for (i in 0..len(&rows[..])) {
        total += rows[i].commands.next();
        total += rows[i].commands.next();
        total += rows[i].commands.finish();
    }
    total
}
fn main() -> void { if (run([row(1), row(2)]) != 9) { abort(); } }
"#;
    program::run("fresh_row.lang", source);
    let wrapped = format!(
        "fn size<T>(xs: &[T]) -> usize {{ len(xs) }}\n{}",
        source.replace("len(&rows[..])", "size(&rows[..])")
    );
    program::run("counted_rows.lang", &wrapped);
    for bad in [
        wrapped.replace("finish();", "finish(); total += rows[i].commands.finish();"),
        source.replace("rows[i].commands.finish()", "rows[0].commands.finish()"),
        source.replace("finish();", "finish(); total += rows[i].commands.finish();"),
        source
            .replace("for (i", "for (j in 0..2) { for (i")
            .replace("    total\n", "    } total\n"),
        source.replace(
            "if (run([row(1)",
            "let @r = row(1); let _ = r.commands.finish(); if (run([move r",
        ),
    ] {
        program::capability_rejection("reused_row.lang", &bad);
    }
}

#[test]
fn a_terminal_array_member_shares_a_position_with_direct_wrappers() {
    let source = r#"
struct Row { call: fn() -> i64; }
fn wrap(r: Row) -> Row { Row { call: || with (rows = [move r]) rows[0].call() } }
fn wide(a: fn() -> i64, b: fn() -> i64, c: fn() -> i64, d: fn() -> i64) -> fn() -> i64 {
    || with (w = move a, x = move b, y = move c, z = move d) w() + x() + y() + z()
}
fn main() -> void {
    let unused = wide(|| 1, || 2, || 3, || 4);
    let job = spawn(|| 7);
    let @r = wrap(wrap(Row { call: || with (h = move job) join(move h) }));
    if (r.call() != 7) { abort(); }
}
"#;
    program::run("terminal_handler.lang", source);
    program::capability_rejection(
        "repeated_handler.lang",
        &source.replace("if (r.call()", "let _ = r.call(); if (r.call()"),
    );
    program::capability_rejection(
        "unjoined_handler.lang",
        &source.replace("if (r.call() != 7) { abort(); }", "drop r;"),
    );
}

#[test]
fn captured_scalars_check_every_lender_before_reading_or_writing() {
    let readers = r#"
struct Row { emit: fn() -> i64; }
fn main() -> void {
    let @left = 1;
    let @right = 2;
    let rows = [
        Row { emit: || with (p = &left) *p },
        Row { emit: || with (p = &right) *p },
    ];
    let @sum = 0;
    for (@row in move rows) { sum += row.emit(); }
    left = 4;
    if (sum != 3) { abort(); }
}
"#;
    program::run("read_captures.lang", readers);
    reject(
        &readers.replace("sum +=", "right = 8; sum +="),
        CapabilityCode::ConflictingBorrow,
    );

    let counters = r#"
struct Row { emit: fn() -> i64; }
fn counter(n: &mut i64) -> Row {
    Row { emit: || with (p = move n) { *p += 1; *p } }
}
fn main() -> void {
    let @left = 1;
    let @right = 2;
    let rows = [counter(&mut left), counter(&mut right)];
    let @sum = 0;
    for (@row in move rows) { sum += row.emit(); }
    if (sum != 5 || left != 2 || right != 3) { abort(); }
}
"#;
    program::run("write_captures.lang", counters);
    let invalid = counters.replace("*p += 1;", "if (*p > 0) { drop p; } *p += 1;");
    program::capability_rejection("dropped_capture.lang", &invalid);
}

#[test]
fn an_erased_observer_can_mutate_the_array_in_its_captured_record() {
    let source = r#"
struct App { call: fn() -> void; }
struct State { items: Array<i64>; }
fn advance(s: &mut State) -> void {
    push(&mut (*s).items, 1);
    if (len(&(*s).items[..]) > 3) { abort(); }
}
fn drive(@app: App) -> void { for (i in 0..3) { app.call(); } }
fn configured(f: fn() -> void) -> App { App { call: move f } }
fn main() -> void {
    let state = State { items: array() };
    let app = configured(|| with (s = move state) { advance(&mut s); });
    let child = spawn(|| with (a = move app) drive(move a));
    join(move child);
}
"#;
    program::run("observer.lang", source);
    program::run(
        "inline_observer.lang",
        &source.replace("advance(&mut s);", "push(&mut s.items, 1);"),
    );
}

#[test]
fn disclosing_a_record_layout_does_not_recreate_consumed_fields() {
    let source = r#"
struct App { call: fn() -> void; }
struct State { items: Array<i64>; }
fn main() -> void {
    let state = State { items: [1] };
    let @app = App { call: || with (s = move state) { EDIT } };
    app.call();
    AGAIN
}
"#;
    for edit in ["drop s.items;", "let _ = move s.items;"] {
        let once = source.replace("EDIT", edit);
        program::run("consume.lang", &once.replace("AGAIN", ""));
        program::capability_rejection("repeat.lang", &once.replace("AGAIN", "app.call();"));
    }
    let repaired = source.replace("EDIT", "drop s.items; s.items = [2];");
    program::run("restore.lang", &repaired.replace("AGAIN", "app.call();"));
}

#[test]
fn tuple_arguments_keep_the_inner_exclusive_loan() {
    let source = r#"
fn compose<T>(f: fn((i64, T)) -> i64) -> fn((T, bool)) -> i64 {
    |arg| with (inner = move f) {
        let (x, _) = move arg;
        inner((7, move x))
    }
}
fn main() -> void {
    let @n = 0;
    let @f = compose::<bool>(compose::<i64>(|pair| with (p = &mut n) {
        let (x, y) = pair;
        *p += 1;
        x + y + *p
    }));
    if (f((true, false)) != 15 || f((false, true)) != 16) { abort(); }
    drop f;
    if (n != 2) { abort(); }
}
"#;
    program::run("tuple_argument.lang", source);
    reject(
        &source.replace("if (f(", "n = 4; if (f("),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn tuple_results_keep_the_inner_task_until_its_only_join() {
    let source = r#"
fn compose<T>(f: fn() -> (T, bool)) -> fn() -> (i64, T) {
    || with (inner = move f) {
        let (x, _) = inner();
        (7, move x)
    }
}
fn main() -> void {
    let job = spawn(|| true);
    let @f = compose::<i64>(compose::<bool>(|| with (t = move job) (join(move t), false)));
    USE
}
"#;
    program::run(
        "tuple_result.lang",
        &source.replace(
            "USE",
            "let (x, y) = f(); if (x != 7 || y != 7) { abort(); }",
        ),
    );
    reject(
        &source.replace("USE", "let _ = f(); let _ = f();"),
        CapabilityCode::ConsumedCapture,
    );
    reject(
        &source.replace("USE", "drop f;"),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn dropping_a_captured_record_releases_its_two_independent_loans() {
    let source = r#"
struct Row { emit: fn() -> i64; count: &mut i64; }
fn wrap(input: fn() -> i64, n: &mut i64) -> fn() -> i64 {
    || with (row = Row { emit: move input, count: move n }) {
        *row.count += 1;
        row.emit() + *row.count
    }
}
fn main() -> void {
    let @n = 0;
    let @m = 2;
    let @f = wrap(|| with (v = &mut m) { *v += 2; *v }, &mut n);
    if (f() != 5 || f() != 8) { abort(); }
    drop f;
    if (m != 6 || n != 2) { abort(); }
}
"#;
    program::run("record_loans.lang", source);
    for assignment in ["n = 4;", "m = 1;"] {
        reject(
            &source.replace("if (f()", &format!("{assignment} if (f()")),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn a_task_inside_a_callback_survives_different_wrapper_shapes() {
    let source = r#"
struct Row { emit: fn() -> i64; }
fn direct(f: fn() -> i64) -> fn() -> i64 { || with (inner = move f) inner() }
fn record(f: fn() -> i64) -> fn() -> i64 {
    || with (row = Row { emit: move f }) row.emit()
}
fn group(f: fn() -> i64) -> fn() -> i64 {
    || with (rows = [Row { emit: move f }]) rows[0].emit()
}
fn main() -> void {
    let job = spawn(|| 7);
    let @f = group(record(direct(|| with (t = move job) join(move t))));
    USE
}
"#;
    program::run(
        "record_task.lang",
        &source.replace("USE", "if (f() != 7) { abort(); }"),
    );
    reject(
        &source.replace("USE", "let _ = f(); let _ = f();"),
        CapabilityCode::ConsumedCapture,
    );
    reject(
        &source.replace("USE", "drop f;"),
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn nested_container_fields_preserve_callbacks_and_their_obligations() {
    let source = r#"
struct Row { emit: fn() -> i64; }
struct Batch { rows: Array<Row>; }
struct Calls { callbacks: Array<fn() -> i64>; }
struct Boxed { emit: Box<fn() -> i64>; }
fn wrap(input: fn() -> i64) -> fn() -> i64 { WRAPPER }
fn main() -> void {
    let @n = 1;
    let job = spawn(|| 7);
    let @f = wrap(wrap(|| with (t = move job, counter = &mut n) {
        let delta = join(move t);
        *counter += delta;
        *counter
    }));
    USE
}
"#;
    for wrapper in [
        "|| with (b = Batch { rows: [Row { emit: move input }] }) b.rows[0].emit()",
        "|| with (c = Calls { callbacks: [move input] }) c.callbacks[0]()",
        "|| with (b = Boxed { emit: boxed(move input) }) (*b.emit)()",
        "|| with (b = boxed(Row { emit: move input })) (*b).emit()",
    ] {
        let case = source.replace("WRAPPER", wrapper);
        program::run(
            "nested_container.lang",
            &case.replace(
                "USE",
                "if (f() != 8) { abort(); } drop f; if (n != 8) { abort(); }",
            ),
        );
        for (action, code) in [
            ("drop f;", CapabilityCode::UnjoinedTask),
            ("n = 9; let _ = f();", CapabilityCode::ConflictingBorrow),
            ("let _ = f(); let _ = f();", CapabilityCode::ConsumedCapture),
        ] {
            reject(&case.replace("USE", action), code);
        }
    }
}

#[test]
fn a_two_argument_leaf_uses_one_capture_per_wrapper_layer() {
    let source = r#"
fn extra(step: i64) -> fn(i64, i64) -> i64 {
    |x, y| with (amount = step) x + y * amount
}
fn wrap(f: fn(usize) -> i64, convert: fn(i64, i64) -> i64) -> fn(usize) -> i64 {
    |index| with (inner = move f, apply = move convert) apply(inner(index), 1)
}
fn four(f: fn(usize) -> i64) -> fn(usize) -> i64 {
    wrap(wrap(wrap(wrap(move f, extra(1)), extra(1)), extra(1)), extra(1))
}
fn main() -> void {
    let @n = 1;
    let job = spawn(|| 7);
    let @f = four(four(|i| with (t = move job, counter = &mut n) {
        let delta = join(move t);
        *counter += delta;
        *counter + i as i64
    }));
    USE
}
"#;
    program::run(
        "leaf_converter.lang",
        &source.replace(
            "USE",
            "if (f(2) != 18) { abort(); } drop f; if (n != 8) { abort(); }",
        ),
    );
    for (action, code) in [
        ("drop f;", CapabilityCode::UnjoinedTask),
        ("n = 9; let _ = f(2);", CapabilityCode::ConflictingBorrow),
        (
            "let _ = f(2); let _ = f(3);",
            CapabilityCode::ConsumedCapture,
        ),
    ] {
        reject(&source.replace("USE", action), code);
    }
}

#[test]
fn a_named_converter_does_not_double_the_array_callback_tree() {
    let source = r#"
struct Item { emit: fn(usize, i64) -> i64; }
fn add(x: i64) -> i64 { x + 1 }
fn wrap(child: Item, convert: fn(i64) -> i64) -> Item {
    Item { emit: |i, x| with (rows = [move child], apply = move convert) apply(rows[i].emit(i, x)) }
}
fn four(item: Item) -> Item {
    wrap(wrap(wrap(wrap(move item, add), add), add), add)
}
fn main() -> void {
    let @f = four(four(Item { emit: |i, x| with (value = boxed(7)) x + unbox(move value) }));
    if (f.emit(0, 2) != 17) { abort(); }
}
"#;
    program::run("array_converter.lang", source);
    reject(
        &source.replace("if (f.emit", "let _ = f.emit(0, 2); if (f.emit"),
        CapabilityCode::ConsumedCapture,
    );
}

#[test]
fn a_single_array_capture_inside_a_record_keeps_the_child_callbacks() {
    program::run(
        "captured_children.lang",
        r#"
struct View<M> { run: fn(usize) -> M; }
enum Parent { Forward(i64) }

fn leaf(n: i64) -> View<i64> {
    View { run: |i| n + i as i64 }
}

fn map<A, B>(items: Array<View<A>>, f: fn(A) -> B) -> Array<View<B>> {
    [View { run: |i| with (rows = move items, send = move f) send(rows[i].run(i)) }]
}

fn pair(a: View<i64>, b: View<i64>) -> Array<View<Parent>> {
    map([move a, move b], |m| Parent::Forward(m))
}

fn main() -> void {
    let @items = pair(leaf(1), leaf(4));
    match (items[0].run(1)) { Parent::Forward(5) => {}, _ => abort(), }
}
"#,
    );
}

#[test]
fn nonrecursive_captures_do_not_shorten_a_chain_of_callback_wrappers() {
    let source = r#"
struct View<M> { run: fn(usize) -> M; }
fn button<P: Copy, M>(first: usize, count: usize, p: P, send: fn(P) -> M) -> View<M> {
    View { run: |i| with (min = first, max = first + count, props = move p, handler = move send) {
        if (i < min || i >= max) { abort(); }
        handler(props)
    } }
}
fn group<M>(items: Array<View<M>>) -> View<M> {
    View { run: |i| with (children = move items) children[i].run(i) }
}
fn map<A, B>(v: View<A>, f: fn(A) -> B) -> View<B> = .map {
    View { run: |i| with (child = move v, convert = move f) convert(child.run(i)) }
}
fn pair(channel: i64) -> View<i64> {
    group([button(0, 1, 7, |n| n + channel), button(1, 1, true, |b| if (b) { 2 } else { 3 })])
}
fn main() -> void {
    let @v = pair(4).map(|x| x + 1).map(|x| x + 2).map(|x| x + 3);
    if (v.run(0) != 17 || v.run(1) != 8) { abort(); }
}
"#;
    program::run("wrapper_chain.lang", source);
    let shallow = source
        .replace(".map(|x| x + 3)", "")
        .replace("!= 17", "!= 14")
        .replace("!= 8", "!= 5");
    program::run("captured_channel.lang", &shallow);
    let once = source
        .replace(
            "n + channel",
            "with (saved = boxed(channel)) n + unbox(move saved)",
        )
        .replace(" || v.run(1) != 8", "");
    program::run("single_call.lang", &once);
    program::capability_rejection(
        "spent_channel.lang",
        &once.replace("v.run(0) != 17", "v.run(0) != 17 || v.run(0) != 17"),
    );
}

#[test]
fn two_recursive_positions_keep_the_binary_layout_bounded() {
    program::run(
        "binary_wrappers.lang",
        r#"
fn leaf(n: i64) -> fn() -> i64 { || with (value = n) value }
fn pair(a: fn() -> i64, b: fn() -> i64) -> fn() -> i64 {
    || with (left = move a, right = move b) left() + right()
}
fn two() -> fn() -> i64 { pair(leaf(1), leaf(1)) }
fn four() -> fn() -> i64 { pair(two(), two()) }
fn eight() -> fn() -> i64 { pair(four(), four()) }
fn main() -> void {
    let @f = pair(eight(), eight());
    if (f() != 16) { abort(); }
}
"#,
    );
}

#[test]
fn leaf_callbacks_in_a_wide_record_retain_their_captures() {
    let source = r#"
        struct Actions {
            f1: fn(i64) -> i64; f2: fn(i64) -> i64; f3: fn(i64) -> i64;
            f4: fn(i64) -> i64; f5: fn(i64) -> i64; f6: fn(i64) -> i64;
            f7: fn(i64) -> i64; next: fn(i64) -> i64;
        }
        fn same(n: i64) -> i64 { n }
        fn advance(step: &mut i64, n: i64) -> i64 {
            *step += n;
            *step
        }
        fn run(@app: Actions) -> i64 { app.next(2) + app.next(3) }
        fn start(app: Actions) -> i64 {
            let job = spawn(|| with (app = move app) run(move app));
            join(move job)
        }
        fn main() -> void {
            let app = Actions {
                f1: same, f2: same, f3: same, f4: same, f5: same, f6: same, f7: same,
                next: |n| with (step = 0) advance(&mut step, n)
            };
            if (start(move app) != 7) { abort(); }
        }
    "#;
    program::run("record_leaf.lang", source);
    reject(
        &source.replace(
            "with (step = 0) advance(&mut step, n)",
            "with (step = boxed(0)) unbox(move step) + n",
        ),
        CapabilityCode::ConsumedCapture,
    );
}

#[test]
fn replacing_a_callback_array_through_a_record_keeps_the_new_emptiness() {
    let source = r#"
        struct Action { run: fn() -> i64; }
        struct Window { actions: Array<Action>; }
        fn set(window: &mut Window, actions: Array<Action>) -> void {
            (*window).actions = move actions;
        }
        fn call(actions: &mut [Action]) -> i64 {
            if (len(&*actions) == 0) { return 0; }
            actions[0].run()
        }
        fn main() -> void {
            let @w = Window { actions: array() };
            set(&mut w, array());
            let @windows = [move w];
            let @next = remove(&mut windows, 0);
            if (call(&mut next.actions[..]) != 0) { abort(); }
        }
    "#;
    program::run("empty_actions.lang", source);
    let replaced = source
        .replace(
            "set(&mut w, array());",
            "set(&mut w, [Action { run: || with (n = boxed(3)) unbox(move n) }]);",
        )
        .replace("!= 0", "!= 3");
    program::run("live_actions.lang", &replaced);
    reject(
        &replaced.replace(
            "actions[0].run()",
            "let _ = actions[0].run(); actions[0].run()",
        ),
        CapabilityCode::ConsumedCapture,
    );
}
