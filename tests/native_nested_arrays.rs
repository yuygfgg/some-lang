//! Array projections must preserve both the lender and the code after an edit.

#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};

fn expect(source: &str) {
    let checked = program::checked("array_projection.lang", source);
    native::expect(&checked, &[false, true], 0, b"");
}

fn reject(source: &str, expected: CapabilityCode) {
    let errors = program::capability_rejection("array_projection.lang", source);
    assert!(
        errors
            .iter()
            .any(|e| e.code == DiagnosticCode::Capability(expected)),
        "{errors:?}"
    );
}

#[test]
fn an_indexed_record_can_delegate_its_text_and_selection_together() {
    let source = r#"
struct Row { text: Array<u8>; selection: (usize, usize); }
struct Table { rows: Array<Row>; }
fn select(bytes: &[u8], position: &mut usize) -> void {
    *position = len(bytes);
}
fn edit(rows: &mut [Row], i: usize) -> void {
    select(&rows[i].text[..], &mut rows[i].selection.1);
    let row = &mut rows[i];
    let start = &mut (*row).selection.0;
    let end = &(*row).selection.1;
    *start = *end - 1;
}
fn input(table: &mut Table) -> void { edit(&mut (*table).rows[..], 0); }
fn main() -> void {
    let @table = Table { rows: [Row { text: [65, 66, 67], selection: (0, 0) }] };
    input(&mut table);
    if (table.rows[0].selection.0 != 2 || table.rows[0].selection.1 != 3) { abort(); }
}
"#;
    program::run("record_fields.lang", source);
    expect(source);
    reject(
        &source.replace("end = &(*row).selection.1", "end = &(*row).selection.0"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_helper_can_replace_an_indexed_field_but_must_restore_its_contents() {
    let source = r#"
struct State { buffer: Array<u8>; }
struct Row { text: Array<u8>; state: State; }
struct Table { rows: Array<Row>; }
fn replace(text: &[u8], state: &mut State) -> void {
    (*state).buffer = [1, 2];
    clear(&mut (*state).buffer);
    push(&mut (*state).buffer, text[0]);
}
fn edit(rows: &mut [Row], i: usize) -> void {
    replace(&rows[i].text[..], &mut rows[i].state);
}
fn input(t: &mut Table) -> void { edit(&mut (*t).rows[..], 0); }
fn main() -> void {
    let @t = Table { rows: [Row { text: [65], state: State { buffer: [0] } }] };
    input(&mut t);
    if (t.rows[0].state.buffer[0] != 65) { abort(); }
}
"#;
    let reversed = source
        .replace(
            "text: &[u8], state: &mut State",
            "state: &mut State, text: &[u8]",
        )
        .replace(
            "replace(&rows[i].text[..], &mut rows[i].state);",
            "let row = &mut rows[i]; replace(&mut (*row).state, &(*row).text[..]);",
        );
    for case in [source, &reversed] {
        program::run("delegate_fields.lang", case);
        expect(case);
        for edit in ["drop (*state).buffer;", "drop (*state).buffer[0];"] {
            reject(
                &case.replace(
                    "push(&mut (*state).buffer, text[0]);",
                    &format!("push(&mut (*state).buffer, text[0]); {edit}"),
                ),
                CapabilityCode::VacancyViolation,
            );
        }
        reject(
            &case.replace(".text[..]", ".state.buffer[..]"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn an_indexed_loan_excludes_the_same_field_its_owner_and_parent_access() {
    for operation in [
        "let other = &mut rows[j].text[..];",
        "let owner = &mut rows[i].text;",
        "let row = &mut rows[i];",
        "rows[i].selection = 7;",
    ] {
        let source = format!(
            "struct Row {{ text: Array<u8>; selection: usize; }}
             fn edit(rows: &mut [Row], i: usize, j: usize) -> void {{
                 let text = &rows[i].text[..];
                 {operation}
                 let n = len(text);
             }}
             fn main() -> void {{
                 let @rows = [Row {{ text: [65], selection: 0 }}];
                 edit(&mut rows[..], 0, 0);
             }}"
        );
        reject(&source, CapabilityCode::ConflictingBorrow);
    }
}

#[test]
fn erasing_row_indices_preserves_the_replacement_callbacks_capture() {
    let source = r#"
struct Row { actions: Array<fn() -> i64>; }
fn main() -> void {
    let @rows = [Row { actions: [|| 1] }, Row { actions: [|| 2] }];
    let @f: fn() -> i64 = || with (n = boxed(7)) unbox(move n);
    rows[0].actions[0] = move f;
    let @total = 0;
    for (row in move rows) {
        for (@action in move row.actions) { total += action(); }
    }
    if (total != 9) { abort(); }
}
"#;
    expect(source);
    let spent = source.replace("rows[0]", "let _ = f(); rows[0]");
    reject(&spent, CapabilityCode::ConsumedCapture);
    // A second write to the exact cell can replace the spent callback.
    expect(&spent.replace("let @total", "rows[0].actions[0] = || 7; let @total"));
}

#[test]
fn nested_reborrows_keep_the_separation_of_split_halves() {
    let source = r#"
fn main() -> void {
    let @outer: [[i64; 1]; 2] = [[10], [20]];
    let (head, tail) = split_at(&mut outer[..], 1);
    let first = &mut (*head)[0][..];
    let second = &mut (*tail)[0][..];
    (*first)[0] += 1;
    (*second)[0] += 2;
    drop first;
    drop second;
    drop head;
    drop tail;
    if (outer[0][0] != 11 || outer[1][0] != 22) { abort(); }
}
"#;
    expect(source);
    reject(
        &source.replace("(*tail)", "(*head)"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_callee_can_initialize_fields_of_an_inline_array_individually() {
    let source = r#"
struct Batch { rows: [(i64, i64); 1]; }
fn make() -> Batch {
    let @batch: Batch;
    batch.rows[0].0 = 0;
    batch.rows[0].1 = 12;
    let whole = &mut batch;
    (*whole).rows[0].1 += 1;
    move batch
}
fn main() -> void {
    let result = make();
    if (result.rows[0].0 != 0 || result.rows[0].1 != 13) { abort(); }
}
"#;
    program::run("inline_fields.lang", source);
    expect(source);
    reject(
        &source.replace("batch.rows[0].1 = 12;", ""),
        CapabilityCode::UninitializedValue,
    );
    reject(
        &source.replace(
            "move batch",
            "let saved = &batch.rows[0]; batch.rows[0].1 = 13; let _ = (*saved).1; move batch",
        ),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn an_inline_array_in_a_borrowed_record_preserves_its_payload_loan() {
    let source = r#"
enum Entry { Empty, Link(&i64) }
struct Holder { items: [Entry; 2]; }
fn get(rows: &[Holder]) -> &i64 {
    match (rows[0].items[1]) {
        Entry::Link(p) => p,
        Entry::Empty => abort(),
    }
}
fn main() -> void {
    let @n = 12;
    let @other = 5;
    let @neighbor = 3;
    let rows: [Holder; 2] = [
        Holder { items: [Entry::Empty, Entry::Link(&other)] },
        Holder { items: [Entry::Link(&neighbor), Entry::Link(&n)] }
    ];
    let saved = get(&rows[1..]);
    drop rows;
    other = 7;
    neighbor = 9;
    if (*saved != 12) { abort(); }
    n = 13;
}
"#;
    for outer in ["[Holder; 2]", "Array<Holder>"] {
        for inner in ["[Entry; 2]", "Array<Entry>"] {
            let case = source
                .replace("[Holder; 2]", outer)
                .replace("[Entry; 2]", inner);
            expect(&case);
            reject(
                &case.replace("if (*saved", "n = 13; if (*saved"),
                CapabilityCode::ConflictingBorrow,
            );
        }
    }
    let exclusive = source
        .replace("let rows:", "let @rows:")
        .replace("&[Holder]", "&mut [Holder]")
        .replace("&rows[1..]", "&mut rows[1..]");
    program::run("mutable_tail.lang", &exclusive);
    reject(
        &exclusive.replace("if (*saved", "n = 13; if (*saved"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_subslice_can_return_only_the_lender_in_the_selected_row() {
    let source = r#"
enum Entry { Empty, Link(&i64) }
struct Row { items: [Entry; 1]; }
fn get(rows: &[Row]) -> &i64 {
    match (rows[0].items[0]) {
        Entry::Link(p) => p,
        Entry::Empty => abort(),
    }
}
fn tail(rows: &[Row]) -> &i64 { get(&rows[1..]) }
fn main() -> void {
    let n = 12;
    let saved = {
        let local = 7;
        let rows = [Row { items: [Entry::Link(&local)] }, Row { items: [Entry::Link(&n)] }];
        tail(&rows[..])
    };
    if (*saved != 12) { abort(); }
}
"#;
    let returned = source
        .replace("-> &i64 { get(&rows[1..]) }", "-> &[Row] { &rows[1..] }")
        .replace("tail(&rows[..])", "get(tail(&rows[..]))");
    for case in [source, &returned] {
        program::run("borrowed_tail.lang", case);
        reject(
            &case.replace("rows[1..]", "rows[..]"),
            CapabilityCode::SurvivingDependency,
        );
    }
}

#[test]
fn a_dynamic_outer_index_preserves_each_possible_inner_lender() {
    let source = r#"
enum Entry { Link(&i64) }
struct Row { items: [Entry; 2]; }
fn index() -> usize { 1 }
fn get(rows: &[Row], i: usize) -> &i64 {
    match (rows[INDEX].items[1]) { Entry::Link(p) => p }
}
fn main() -> void {
    let @a = 10;
    let @b = 20;
    let @neighbor = 30;
    let rows = [
        Row { items: [Entry::Link(&neighbor), Entry::Link(&a)] },
        Row { items: [Entry::Link(&neighbor), Entry::Link(&b)] }
    ];
    let saved = get(&rows[START..], 1);
    drop rows;
    neighbor = 31;
    if (*saved != 20) { abort(); }
}
"#;
    for (start, index) in [("", "i"), ("index()", "0")] {
        for inner in ["[Entry; 2]", "Array<Entry>"] {
            let case = source
                .replace("START", start)
                .replace("INDEX", index)
                .replace("[Entry; 2]", inner);
            program::run("dynamic_row.lang", &case);
            // When `i` is passed as the constant 1, only row 1 can supply
            // the returned lender, so writing `a` is unrelated to `saved`.
            if start.is_empty() {
                program::run(
                    "dynamic_row_safe.lang",
                    &case.replace("neighbor = 31;", "a = 31;"),
                );
            }
            reject(
                &case.replace("neighbor = 31;", "b = 31;"),
                CapabilityCode::ConflictingBorrow,
            );
            if !start.is_empty() {
                reject(
                    &case.replace("neighbor = 31;", "a = 31;"),
                    CapabilityCode::ConflictingBorrow,
                );
            }
        }
    }
}

#[test]
fn a_repeated_call_keeps_the_field_after_a_dynamic_inner_index() {
    let source = r#"
struct Cell { value: &i64; sibling: &i64; }
struct Row { items: [Cell; 2]; }
fn cell(rows: &[Row], i: usize) -> &i64 { rows[0].items[i].value }
fn read(rows: &[Row], i: usize) -> &i64 { cell(&rows[..], i) }
fn main() -> void {
    let @first = 1;
    let @left = 2;
    let @right = 3;
    let @other = 4;
    let rows = [
        Row { items: [Cell { value: &first, sibling: &other }, Cell { value: &first, sibling: &other }] },
        Row { items: [Cell { value: &left, sibling: &other }, Cell { value: &right, sibling: &other }] }
    ];
    let head = read(&rows[..], 0);
    let tail = read(&rows[1..], 1);
    drop rows;
    if (*head != 1) { abort(); }
    first = 7;
    other = 8;
    if (*tail != 3) { abort(); }
}
"#;
    for cells in ["[Cell; 2]", "Array<Cell>"] {
        let case = source.replace("[Cell; 2]", cells);
        expect(&case);
        for lender in ["left", "right"] {
            reject(
                &case.replace("other = 8;", &format!("{lender} = 8;")),
                CapabilityCode::ConflictingBorrow,
            );
        }
    }
}

#[test]
fn recursion_advances_only_the_outer_slice() {
    let source = r#"
struct Row { cells: [&i64; 2]; }
fn last(rows: &[Row]) -> &i64 {
    if (len(rows) > 1) { return last(&rows[1..]); }
    rows[0].cells[1]
}
fn main() -> void {
    let a = 10;
    let @b = 20;
    let @neighbor = 30;
    let rows = [Row { cells: [&neighbor, &a] }, Row { cells: [&neighbor, &b] }];
    let saved = last(&rows[..]);
    drop rows;
    neighbor = 31;
    if (*saved != 20) { abort(); }
}
"#;
    program::run("last_row.lang", source);
    reject(
        &source.replace("neighbor = 31;", "b = 31;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn an_inline_enum_payload_holds_its_lender_until_the_hook_returns() {
    let source = r#"
import /fmt/raw as out;
struct Token { id: i64; }
drop(t: &mut Token) { out::write_bytes("T"); out::write_i64((*t).id); }
enum Entry { Plain([i64; 2]), Link(&Token) }
struct Watch { items: [Entry; 2]; }
drop(w: &mut Watch) {
    match ((*w).items[1]) {
        Entry::Link(t) => { out::write_bytes("W"); out::write_i64((*t).id); },
        _ => abort(),
    }
}
fn main() -> void {
    let @watch: Watch;
    let owner = [Token { id: 7 }];
    watch = Watch { items: [Entry::Plain([0, 1]), Entry::Link(&owner[0])] };
}
"#;
    assert_eq!(program::run("inline_order.lang", source), b"W7T7");
    let checked = program::checked("inline_order.lang", source);
    native::expect(&checked, &[false, true], 0, b"W7T7");
}

#[test]
fn disjoint_element_grants_can_move_whole_records_with_owned_arrays() {
    let source = r#"
import /algorithm as alg;
import /mem as mem;
struct Paragraph { id: i64; text: Array<u8>; }
fn replace(rows: &mut Array<Paragraph>, i: usize, item: Paragraph) -> Paragraph {
    mem::replace(&mut (*rows)[i], move item)
}
fn main() -> void {
    let @rows = [Paragraph { id: 1, text: [1,2] }, Paragraph { id: 2, text: [4] }];
    let prior = replace(&mut rows, 1, Paragraph { id: 3, text: [5] });
    alg::swap(&mut rows[..], 0, 1);
    if (prior.id != 2 || prior.text[0] != 4) { abort(); }
    if (rows[0].id != 3 || rows[0].text[0] != 5 || rows[1].text[1] != 2) { abort(); }
}
"#;
    expect(source);
    let invalid = source
        .replace("let prior", "let saved = &rows[1].text; let prior")
        .replace(
            "alg::swap(&mut rows[..], 0, 1);",
            "let _ = len(&(*saved)[..]);",
        );
    reject(&invalid, CapabilityCode::ConflictingBorrow);
}

#[test]
fn unboxing_a_generic_array_keeps_its_live_variant_and_loan() {
    let source = r#"
enum Item { First(&i64), Second(&i64) }
fn pass<T>(v: T) -> T { move v }
fn main() -> void {
    let @n: i64 = 7;
    let carrier = pass(boxed([Item::First(&n)]));
    let @items = unbox(move carrier);
    let item = remove(&mut items, 0);
    let value = match (item) { Item::First(p) => p, Item::Second(p) => p };
    if (*value != 7) { abort(); }
}
"#;
    expect(source);
    reject(
        &source.replace("if (*value", "n = 6; if (*value"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn clearing_a_field_keeps_the_containing_element_reachable() {
    expect(
        r#"
import /bytes as bytes;
struct Item { label: Array<u8>; scratch: Array<u8>; }
fn check(item: &Item) -> void {
    if (len(&(*item).label[..]) != 1 || len(&(*item).scratch[..]) != 0) { abort(); }
}
fn edit(items: &mut [Item], i: usize) -> void {
    clear(&mut items[i].scratch);
    check(&items[i]);
    push(&mut items[i].scratch, 3);
    bytes::append(&mut items[i].scratch, "X");
    if (remove(&mut items[i].scratch, 0) != 3) { abort(); }
}
fn main() -> void {
    let @items = [Item { label: [1], scratch: [2] }, Item { label: [3], scratch: [4] }];
    edit(&mut items[..], 1);
    if (items[0].scratch[0] != 2 || items[1].scratch[0] != 88) { abort(); }
    clear(&mut items[0].scratch);
    check(&items[0]);
}
"#,
    );
}

#[test]
fn empty_inner_array_does_not_prune_other_indices_or_references() {
    expect(
        r#"
struct Item { n: i64; }
struct Row { cell: &Item; data: Array<u8>; }
fn read(m: &[Array<Item>], i: usize) -> i64 { m[i][0].n }
fn follow(rows: &[Row], i: usize) -> i64 { (*rows[i].cell).n }
fn main() -> void {
    let @m = [[Item { n: 10 }], [Item { n: 17 }]];
    clear(&mut m[0]);
    if (read(&m[..], 1) != 17) { abort(); }
    let item = Item { n: 21 };
    let @rows = [Row { cell: &item, data: [5] }];
    clear(&mut rows[0].data);
    if (follow(&rows[..], 0) != 21) { abort(); }
}
"#,
    );
}

#[test]
fn editing_an_inner_array_keeps_sibling_borrows_live() {
    let source = r#"
struct Item { held: &i64; data: Array<u8>; }
fn buffer(items: &mut [Item], i: usize) -> &mut Array<u8> { &mut items[i].data }
fn edit(items: &mut [Item], i: usize) -> void { EDIT }
fn main() -> void {
    let @n: i64 = 4;
    let @items = [Item { data: [1], held: &n }];
    edit(&mut items[..], 0);
    n = 3;
    if (*items[0].held != 4) { abort(); }
}
"#;
    for edit in [
        "clear(&mut items[i].data);",
        "clear(buffer(items, i));",
        "let row = &mut items[i]; clear(&mut (*row).data);",
        "let row = &mut items[i]; let data = &mut (*row).data; clear(move data);",
        "push(&mut items[i].data, 2);",
        "let _ = remove(&mut items[i].data, 0);",
        "let row = &mut items[i]; let _ = remove(&mut (*row).data, 0);",
    ] {
        let case = source.replace("EDIT", edit);
        program::run("edited_field.lang", &case.replace("n = 3;", ""));
        reject(&case, CapabilityCode::ConflictingBorrow);
    }
}

#[test]
fn a_sibling_task_still_requires_exactly_one_join() {
    let source = r#"
struct Item { data: Array<u8>; job: Task<i64>; }
fn main() -> void {
    let @items = [Item { data: [1], job: spawn(|| 5) }];
    EDIT
    FINISH
}
"#;
    for edit in [
        "clear(&mut items[0].data);",
        "push(&mut items[0].data, 2);",
        "let _ = remove(&mut items[0].data, 0);",
    ] {
        let case = source.replace("EDIT", edit);
        expect(&case.replace("FINISH", "if (join(move items[0].job) != 5) { abort(); }"));
        reject(
            &case.replace("FINISH", "drop items;"),
            CapabilityCode::UnjoinedTask,
        );
    }
    reject(
        r#"
struct Row { jobs: Array<Task<i64>>; }
fn main() -> void {
    let @rows = [Row { jobs: [spawn(|| 5)] }];
    clear(&mut rows[0].jobs);
}
"#,
        CapabilityCode::UnjoinedTask,
    );
}

#[test]
fn an_empty_callback_table_does_not_require_a_callable_target() {
    let source = r#"
struct Item { n: i64; invoke: fn(i64) -> i64; }
fn find(items: &mut [Item]) -> i64 {
    for (i in 0..len(&items[..])) {
        if (CONDITION) { return items[i].invoke(7); }
    }
    0
}
fn main() -> void {
    let @items = array::<Item>();
    if (find(&mut items[..]) != 0) { abort(); }
}
"#;
    for condition in ["items[i].n > 0", "true"] {
        expect(&source.replace("CONDITION", condition));
    }
}

#[test]
fn an_empty_callback_table_still_checks_an_explicit_field_read() {
    let source = r#"
struct Item { n: i64; invoke: fn(i64) -> i64; }
fn main() -> void {
    let @items = array::<Item>();
    let n = items[0].n;
    let _ = items[0].invoke(n);
}
"#;
    let checked = program::checked("empty_read.lang", source);
    native::expect(
        &checked,
        &[false, true],
        some_lang::driver::EXIT_SOURCE_ABORT,
        b"",
    );
}

#[test]
fn empty_callback_fields_survive_consuming_groups_and_generic_calls() {
    let source = r#"
struct Binding { emit: fn() -> i64; }
struct Part { actions: Array<Binding>; }
fn leaf() -> Part { Part { actions: [] } }
fn forward<T>(parts: Array<T>) -> Array<T> { move parts }
fn append(out: &mut Part, child: Part) -> void {
    for (action in move child.actions) { push(&mut (*out).actions, move action); }
}
fn group(parts: Array<Part>) -> Part {
    let @out = leaf();
    for (child in move parts) { append(&mut out, move child); }
    move out
}
fn invoke(bindings: &mut [Binding]) -> i64 {
    let @sum = 0;
    for (i in 0..len(&*bindings)) { sum += bindings[i].emit(); }
    sum
}
fn main() -> void {
    let @root = group(forward([leaf(), leaf()]));
    if (invoke(&mut root.actions[..]) != 0) { abort(); }
    push(&mut root.actions, Binding { emit: || 7 });
    if (invoke(&mut root.actions[..]) != 7) { abort(); }
}
"#;
    expect(source);
    expect(&source.replace("[leaf(), leaf()]", "array::<Part>()"));
}

#[test]
fn empty_array_paths_distinguish_sibling_fields_and_nested_records() {
    let source = r#"
struct Part { left: Array<fn() -> i64>; right: Array<fn() -> i64>; }
struct Batch { rows: Array<Part>; }
fn leaf() -> Part { Part { left: [], right: [|| 3] } }
fn sum(groups: Array<Array<Batch>>) -> i64 {
    let @total = 0;
    for (group in move groups) {
        for (batch in move group) {
            for (row in move batch.rows) {
                for (f in move row.left) { total += f(); }
                for (f in move row.right) { total += f(); }
            }
        }
    }
    total
}
fn main() -> void {
    let @rows = [leaf(), leaf()];
    push(&mut rows[0].right, || 7);
    let group = [Batch { rows: move rows }, Batch { rows: [] }];
    if (sum([move group, []]) != 13) { abort(); }
}
"#;
    expect(source);
}

#[test]
fn inline_rows_keep_an_empty_callback_field_when_selected() {
    let source = r#"
struct Part { actions: Array<fn() -> i64>; }
fn leaf() -> Part { Part { actions: [] } }
fn visit(rows: [Part; 2]) -> i64 {
    let @total = 0;
    for (part in move rows) {
        for (f in move part.actions) { total += f(); }
    }
    total
}
fn main() -> void {
    let rows: [Part; 2] = [leaf(), leaf()];
    if (visit(move rows) != 0) { abort(); }
}
"#;
    expect(source);
}

#[test]
fn selecting_an_empty_table_preserves_bounds_and_capture_checks() {
    let source = r#"
struct Part { actions: Array<fn() -> i64>; }
fn visit(@parts: Array<Part>) -> void {
    let item = remove(&mut parts, 0);
    let @actions = move item.actions;
    for (i in 0..len(&actions[..])) { let _ = actions[i](); }
    EDIT
    let _ = actions[0]();
}
fn main() -> void { visit([Part { actions: [] }]); }
"#;
    let checked = program::checked("empty_callback_read.lang", &source.replace("EDIT", ""));
    native::expect(
        &checked,
        &[false, true],
        some_lang::driver::EXIT_SOURCE_ABORT,
        b"",
    );
    let push = "push(&mut actions, || with (item = boxed(7)) unbox(move item));";
    expect(&source.replace("EDIT", push));
    reject(
        &source.replace("EDIT", &format!("{push} let _ = actions[0]();")),
        CapabilityCode::ConsumedCapture,
    );
}

#[test]
fn writes_to_a_table_keep_the_body_of_a_later_loop_reachable() {
    let source = r#"
struct Part { actions: Array<fn() -> i64>; }
struct Batch { parts: Array<Part>; }
fn empty() -> Part { Part { actions: [] } }
fn filled() -> Part { Part { actions: [|| 1] } }
fn index() -> usize { 0 }
fn main() -> void {
    let @rows = [empty(), empty()];
    EDIT
    let @value = 0;
    let pinned = &value;
    READ
    let _ = *pinned;
}
"#;
    let read = "for (f in move rows[0].actions) { value += 1; }";
    let visit = "for (r in move rows) { for (f in move r.actions) { value += 1; } }";
    let inline = source.replace("let @rows =", "let @rows: [Part; 2] =");
    for edit in [
        "push(&mut rows[0].actions, || 1);",
        "rows[0] = filled();",
        "rows[index()] = filled();",
        "rows[index()].actions = move filled().actions;",
        "if (index() == 0) { rows[0] = filled(); }",
    ] {
        for access in [read, visit] {
            for program in [source, &inline] {
                reject(
                    &program.replace("EDIT", edit).replace("READ", access),
                    CapabilityCode::ConflictingBorrow,
                );
            }
        }
    }
    reject(
        &source
            .replace("EDIT", "push(&mut rows, filled());")
            .replace("READ", visit),
        CapabilityCode::ConflictingBorrow,
    );
    let matrix = source
        .replace("EDIT", "let @groups = [Batch { parts: move rows }]; push(&mut groups[index()].parts[0].actions, || 1);")
        .replace("READ", "for (batch in move groups) { for (r in move batch.parts) { for (f in move r.actions) { value += 1; } } }");
    reject(&matrix, CapabilityCode::ConflictingBorrow);
}

#[test]
fn a_rebuilt_table_can_borrow_the_selected_capture() {
    expect(
        r#"
import /mem as mem;
struct Action { emit: fn() -> Option<i64>; }
fn build() -> Array<Action> {
    let @items = array::<Action>();
    for (i in 0..4) {
        push(&mut items, Action { emit: || with (pending = Option::Some(i)) mem::take(&mut pending) });
    }
    move items
}
fn invoke(items: &mut [Action], index: usize) -> Option<i64> {
    items[index].emit()
}
fn main() -> void {
    let @items = array::<Action>();
    let @rebuild = true;
    for (i in 0..4) {
        if (rebuild) { items = build(); }
        let first = invoke(&mut items[..], i as usize);
        match (first) { Option::Some(n) => { if (n != i) { abort(); } }, _ => abort(), }
        match (invoke(&mut items[..], i as usize)) { Option::None => {}, _ => abort(), }
        rebuild = i == 2;
    }
}
"#,
    );
}

#[test]
fn calling_an_implementation_without_captures_does_not_refill_another_one() {
    let source = r#"
fn choose(flag: bool) -> fn() -> i64 {
    if (flag) { || with (item = boxed(7)) unbox(move item) }
    else { || 9 }
}
fn main() -> void {
    let @items = [choose(true), choose(false)];
    if (items[0]() != 7 || items[1]() != 9) { abort(); }
    REPEAT
}
"#;
    expect(&source.replace("REPEAT", ""));
    reject(
        &source.replace("REPEAT", "let _ = items[0]();"),
        CapabilityCode::ConsumedCapture,
    );
}

#[test]
fn a_generic_field_push_keeps_the_indexed_read_and_its_successors_reachable() {
    let source = r#"
struct Item { n: i64; }
struct Bag<T> { items: Array<T>; }
fn append<T>(v: &mut Bag<T>, item: T) -> void {
    push(&mut (*v).items, move item);
}
fn build<T>(item: T) -> Bag<T> {
    let @v = Bag { items: array::<T>() };
    append(&mut v, move item);
    move v
}
fn sum(items: &[Item]) -> i64 {
    let @total = 0;
    for (i in 0..len(items)) {
        let value = items[i].n;
        total += value;
    }
    total
}
fn main() -> void {
    let bag = build(Item { n: 34 });
    if (sum(&bag.items[..]) != 34) { abort(); }
}
"#;
    let checked = program::checked("generic_field_push.lang", source);
    let sum = program::body_id(&checked.program, "sum");
    let outcome = some_lang::driver::execute_checked_with_observer(
        &checked,
        Default::default(),
        |machine, _| {
            let Some(frame) = machine
                .activations()
                .last()
                .filter(|frame| frame.body == sum)
            else {
                return;
            };
            assert!(
                checked
                    .report
                    .analysis
                    .contexts
                    .iter()
                    .any(|(_, ctx)| ctx.key().body == sum && ctx.nodes.contains_key(&frame.point)),
                "indexed read pruned a reachable instruction at {:?}",
                frame.point,
            );
        },
    );
    program::returned(outcome);
    native::expect(&checked, &[false, true], 0, b"");
    let invalid = source.replace(
        "total += value;",
        "let p = &total; total += value; let _ = *p;",
    );
    reject(&invalid, CapabilityCode::ConflictingBorrow);
}

#[test]
fn live_results_of_the_same_slicing_helper_keep_their_own_offsets() {
    let source = r#"
fn skip(rows: &[&i64]) -> &[&i64] { &rows[1..] }
fn later(first: &[&i64], second: &[&i64]) -> &i64 {
    if (*first[0] != 1) { abort(); }
    second[0]
}
fn main() -> void {
    let @a = 1;
    let @b = 2;
    let rows = [&a, &a, &b];
    let first = skip(&rows[..]);
    let second = skip(&rows[1..]);
    let saved = later(first, second);
    drop rows;
    a = 3;
    if (*saved != 2) { abort(); }
}
"#;
    for case in [
        source.to_owned(),
        source.replace(
            "let saved = later(first, second);",
            "let saved = second[0]; drop first;",
        ),
    ] {
        expect(&case);
        reject(
            &case.replace("a = 3;", "b = 3;"),
            CapabilityCode::ConflictingBorrow,
        );
    }
}

#[test]
fn a_slice_in_a_record_preserves_the_selected_field_after_indexing() {
    let source = r#"
struct Cell { value: &i64; sibling: &i64; }
struct Packet { cells: &[Cell]; }
fn read(packet: Packet) -> &i64 { packet.cells[0].value }
fn main() -> void {
    let @n = 10;
    let @sibling = 20;
    let rows = [Cell { value: &n, sibling: &sibling }];
    let saved = read(Packet { cells: &rows[..] });
    drop rows;
    sibling = 9;
    if (*saved != 10) { abort(); }
}
"#;
    expect(source);
    reject(
        &source.replace("sibling = 9;", "n = 9;"),
        CapabilityCode::ConflictingBorrow,
    );
}

#[test]
fn a_container_of_slices_does_not_supply_a_zero_origin_for_its_members() {
    let source = r#"
struct Cell { value: &i64; sibling: &i64; }
fn skip(rows: &[Cell]) -> &[Cell] { &rows[1..] }
fn head(rows: &[Cell]) -> &i64 { rows[0].value }
fn read(parts: Array<&[Cell]>) -> &i64 { head(parts[0]) }
fn sample(first: bool, k: usize) -> void {
    let @a = 10;
    let @b = 20;
    let @sibling = 30;
    let rows = [
        Cell { value: &a, sibling: &sibling },
        Cell { value: &a, sibling: &sibling },
        Cell { value: &b, sibling: &sibling }
    ];
    let @picked: Option<Array<&[Cell]>> = Option::None;
    for (i in 0..2) {
        let input = if (i == 0) { &rows[..] } else { &rows[LOWER..] };
        let part = skip(input);
        if ((i == 0) == first) { picked = Option::Some([part]); }
    }
    let saved = match (move picked) {
        Option::Some(parts) => read(move parts),
        _ => abort(),
    };
    drop rows;
    sibling = 9;
    if (*saved != (if (first) { 10 } else { 20 })) { abort(); }
}
fn main() -> void { sample(true, 1); sample(false, 1); }
"#;
    for lower in ["1", "k"] {
        let case = source.replace("LOWER", lower);
        expect(&case);
        for lender in ["a", "b"] {
            reject(
                &case.replace("sibling = 9;", &format!("{lender} = 9;")),
                CapabilityCode::ConflictingBorrow,
            );
        }
        let early = case
            .replace("drop rows;", "")
            .replace("let saved", "drop rows; let saved");
        reject(&early, CapabilityCode::SurvivingDependency);
    }
}

#[test]
fn joining_a_returned_slice_with_an_erased_copy_keeps_both_origins() {
    let source = r#"
struct Cell { value: &i64; sibling: &i64; }
fn skip(rows: &[Cell]) -> &[Cell] { &rows[1..] }
fn head(rows: &[Cell]) -> &i64 { rows[0].value }
fn stored(parts: Array<&[Cell]>) -> &[Cell] { parts[0] }
fn later(s: &[Cell]) -> fn() -> &[Cell] { || with (v = s) v }
fn forward(s: &[Cell]) -> &[Cell] { TRANSFER }
fn sample(n: usize) -> void {
    let @a = 10;
    let @b = 20;
    let @other = 30;
    let rows = [
        Cell { value: &a, sibling: &other },
        Cell { value: &a, sibling: &other },
        Cell { value: &b, sibling: &other }
    ];
    let saved = {
        let first = skip(&rows[..]);
        let second = skip(&rows[LOWER..]);
        let returned = forward(second);
        let selected = if (n == 0) { first } else { returned };
        head(selected)
    };
    drop rows;
    other = 9;
    if (*saved < 10) { abort(); }
}
fn main() -> void { sample(0); sample(1); }
"#;
    for transfer in [
        "let @v = array::<&[Cell]>(); push(&mut v, s); stored(move v)",
        "let @v = array::<&[Cell]>(); for (i in 0..2) { push(&mut v, s); } remove(&mut v, 0)",
        "let @v = array::<&[Cell]>(); for (i in 0..2) { push(&mut v, s); } move v[0]",
        "let @f = later(s); let _ = f(); f()",
    ] {
        for lower in ["1", "n"] {
            let case = source.replace("TRANSFER", transfer).replace("LOWER", lower);
            program::run("joined_origins.lang", &case);
            for lender in ["a", "b"] {
                let conflict = case.replace("other = 9;", &format!("{lender} = 9;"));
                reject(&conflict, CapabilityCode::ConflictingBorrow);
            }
        }
    }
}
