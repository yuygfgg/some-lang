//! Hash table behavior and ownership across the public /collections surface.

#[cfg(feature = "native")]
#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

use some_lang::diagnostic::{CapabilityCode, DiagnosticCode};
use some_lang::driver::compile_source;

fn returns(source: &str, expected: &[u8]) {
    #[cfg(feature = "native")]
    native::expect(
        &program::checked("collection_maps.lang", source),
        &[false, true],
        0,
        expected,
    );
    #[cfg(not(feature = "native"))]
    assert_eq!(program::run("collection_maps.lang", source), expected);
}

#[test]
fn collisions_wrap_and_survive_growth_and_deletion() {
    returns(include_str!("fixtures/collection_maps.lang"), b"ok\n");
}

#[test]
fn noncopy_keys_accept_borrowed_queries_and_preserve_the_first_representative() {
    returns(include_str!("fixtures/collection_keys.lang"), b"ok\n");
}

#[test]
fn borrowed_and_consuming_iterators_visit_each_member_once() {
    returns(include_str!("fixtures/collection_iters.lang"), b"ok\n");
}

#[test]
fn replacing_and_removing_return_ownership_before_cleanup() {
    returns(
        r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;

        struct Token { id: i64; }
        drop(t: &mut Token) { out::write_i64((*t).id); }

        fn main() -> void {
            let @m = map::<i64, Token>();
            let _ = m.insert(0, Token { id: 1 });
            let _ = m.insert(1, Token { id: 2 });
            let old = m.insert(0, Token { id: 3 }).unwrap();
            out::write_bytes("a");
            drop old;
            let v = m.remove(0).unwrap();
            out::write_bytes("b");
            drop v;
            m.clear();
        }
        "#,
        b"a1b32",
    );
}

#[test]
fn editing_an_array_value_preserves_the_enclosing_map_fields() {
    returns(
        r#"
        import /collections;
        import /unwrap;
        import /fmt/raw as out;
        struct Workbook { deps: Map<i64, Array<i64>>; }
        fn edit(w: &mut Workbook, i: usize) -> void {
            match ((*w).deps.get_mut(1)) {
                Option::Some(items) => out::write_i64(remove(&mut *items, i)),
                Option::None => abort(),
            }
            let old = (*w).deps.insert(1, [4]).unwrap();
            out::write_i64(old[0]);
            match ((*w).deps.get_mut(1)) {
                Option::Some(items) => clear(&mut *items),
                Option::None => abort(),
            }
            let empty = (*w).deps.insert(1, [5]).unwrap();
            if (len(&empty[..]) != 0) { abort(); }
        }
        fn main() -> void {
            let @w = Workbook { deps: map::<i64, Array<i64>>() };
            let _ = w.deps.insert(1, [1, 2]);
            edit(&mut w, 1);
            out::write_i64((*w.deps.get(1).unwrap())[0]);
        }
        "#,
        b"215",
    );
}

#[test]
fn a_nested_map_keeps_the_path_selected_by_get_mut() {
    program::run(
        "nested_map.lang",
        r#"
        import /collections;
        import /unwrap;
        fn store(m: &mut Map<i64, Map<i64, i64>>, key: i64, value: i64) -> void {
            let inner = (*m).get_mut(key).unwrap();
            let _ = (*inner).insert(2, value);
        }
        fn main() -> void {
            let @m = map::<i64, Map<i64, i64>>();
            let _ = m.insert(1, map());
            store(&mut m, 1, 7);
            store(&mut m, 1, 9);
            if (*(*m.get(1).unwrap()).get(2).unwrap() != 9) { abort(); }
        }
        "#,
    );
}

#[test]
fn a_live_borrow_prevents_relocation_or_destruction() {
    for body in [
        "let p = m.get(1).unwrap(); let _ = m.insert(2, 9); out::write_i64(*p);",
        "let p = m.get_mut(1).unwrap(); m.clear(); *p = 7;",
        "let p = m.get_mut(1).unwrap(); let _ = m.remove(2); *p = 7;",
        "let @pairs = m.iter(); let _ = m.insert(2, 9); let _ = pairs.next();",
        "let @it = m.keys(); let p = it.next().unwrap(); drop it;
         let _ = m.insert(2, 9); out::write_i64(*p);",
    ] {
        let program = format!(
            "import /fmt/raw as out;
             import /collections; import /unwrap;
             fn main() -> void {{
                let @m = map::<i64, i64>();
                let _ = m.insert(1, 8);
                {body}
             }}"
        );
        let errors = program::capability_rejection("map_borrow.lang", &program);
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)),
            "{body}\n{errors:?}"
        );
    }
}

#[test]
fn consuming_iteration_transfers_the_entire_map() {
    let errors = program::capability_rejection(
        "map_consumed.lang",
        "import /collections;
         fn main() -> void {
            let @m = map::<i64, i64>();
            let _ = m.insert(1, 8);
            let items = (move m).into_iter();
            let _ = m.len();
         }",
    );
    assert!(
        errors
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::UseAfterMove)),
        "{errors:?}"
    );
}

#[test]
fn key_contracts_query_types_and_storage_privacy_are_checked() {
    for (body, detail) in [
        ("let bad = map::<Unhashable, i64>();", "hash"),
        ("let _ = m.get(\"wrong type\");", "key_matches"),
        ("let _ = m.entries;", "entries"),
    ] {
        let program = format!(
            "import /collections;
             struct Unhashable {{ n: i64; }}
             fn main() -> void {{
                let m = map::<i64, i64>();
                {body}
             }}"
        );
        let errors = compile_source("map_invalid.lang", &program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|d| matches!(d.code, DiagnosticCode::Type(_)) && d.message.contains(detail)),
            "{body}\n{errors:?}"
        );
    }
}

#[test]
fn a_mutable_value_must_be_released_before_the_next_yield() {
    let errors = program::capability_rejection(
        "map_mutable_iter.lang",
        "import /collections; import /unwrap;
         fn main() -> void {
            let @m = map_from([(1, 2), (3, 4)]);
            let @it = m.values_mut();
            let first = it.next().unwrap();
            let second = it.next().unwrap();
            *first = *second;
         }",
    );
    assert!(
        errors
            .iter()
            .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::GeneratorBorrow)),
        "{errors:?}"
    );
}

#[test]
fn replacement_and_swap_removal_keep_the_correct_external_loans() {
    let source = r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;
        fn main() -> void {
            let @a: i64 = 1;
            let @b: i64 = 2;
            let @c: i64 = 3;
            {
                let @m = map::<i64, &mut i64>();
                let _ = m.insert(1, &mut a);
                let _ = m.insert(2, &mut b);
                let old = m.insert(1, &mut c).unwrap();
                *old += 4;
                drop old;
                let left = m.remove(1).unwrap();
                *left += 6;
                drop left;
                let right = m.remove(2).unwrap();
                *right += 8;
            }
            out::write_i64(a);
            out::write_bytes(" ");
            out::write_i64(b);
            out::write_bytes(" ");
            out::write_i64(c);
        }
    "#;
    returns(source, b"5 10 9");
    for (site, write) in [("drop old;", "c = 0;"), ("drop left;", "b = 0;")] {
        let errors = program::capability_rejection(
            "map_lender.lang",
            &source.replace(site, &format!("{site} {write}")),
        );
        assert!(
            errors
                .iter()
                .any(|d| d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow)),
            "{site} {write}\n{errors:?}"
        );
    }
}

#[test]
fn slice_keys_borrow_their_contents_and_compare_by_value() {
    let source = r#"
        import /fmt/raw as out;
        import /collections;
        import /unwrap;
        fn main() -> void {
            let @data: Array<u8> = [97, 98, 99];
            let @counts = map::<&[u8], i64>();
            let _ = counts.insert(&data[..], 1);
            out::write_i64(*counts.get("abc").unwrap());
            drop counts;
            data[0] = 101;
            let @seen = set::<&[u8]>();
            if (!seen.insert("red") || seen.insert("red")) { abort(); }
            if (!seen.contains("red")) { abort(); }
        }
    "#;
    returns(source, b"1");
    let errors = program::capability_rejection(
        "key_lifetime.lang",
        &source.replace("out::write_i64(", "data[0] = 104; out::write_i64("),
    );
    assert!(
        errors
            .iter()
            .any(|d| { d.code == DiagnosticCode::Capability(CapabilityCode::ConflictingBorrow) }),
        "{errors:?}"
    );
}
