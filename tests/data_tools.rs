#[path = "support/native.rs"]
mod native;
#[path = "support/program.rs"]
pub mod program;

fn check(name: &str, source: &str) {
    let checked = program::checked(name, source);
    native::expect(&checked, &[false, true], 0, b"");
}

#[test]
fn copy_owns_the_slice_contents_and_uses_each_elements_clone_policy() {
    check(
        "copy.lang",
        r#"
        import /bytes as bytes;
        import /clone as c;

        struct Sample { n: i64; }
        impl !Copy for Sample;
        impl clone(s: &Sample) -> Sample { Sample { n: (*s).n + 1 } }

        fn main() -> void {
            let @input: Array<u8> = [0, 255, 64];
            let @out = bytes::copy(&input[1..]);
            input[1] = 1;
            out[1] = 2;
            if (out[0] != 255 || input[2] != 64) { abort(); }
            let empty = "".copy();
            if (len(&empty[..]) != 0) { abort(); }
            let samples = [Sample { n: 7 }];
            let copied = c::copy(&samples[..]);
            if (copied[0].n != 8 || samples[0].n != 7) { abort(); }
            let owners = [boxed(3), boxed(5)];
            let result = copy(&owners[..]);
            drop owners;
            if (*result[1] != 5) { abort(); }
        }
        "#,
    );
}

#[test]
fn byte_order_and_ascii_boundaries() {
    check(
        "bytes.lang",
        r#"
        import /ascii as a;
        import /bytes as b;
        import /unwrap;

        fn main() -> void {
            let @buf = b::copy("ab");
            b::append(&mut buf, "abc");
            if (!b::equal(&buf[..], "ababc")) { abort(); }
            if (b::find(&buf[..], "abc").unwrap() != 2) { abort(); }
            if (b::find("", "").unwrap() != 0) { abort(); }
            match (b::find("a", "ab")) { Option::None => {}, _ => abort(), }
            if (b::compare("ab", "a") != 1 || b::compare("a", "a") != 0) { abort(); }
            if (b::compare(&[0, 127], &[0, 255]) != -1) { abort(); }
            if (b::write_le(&mut buf[..2], 65536) || !b::equal(&buf[..], "ababc")) { abort(); }
            if (!b::write_le(&mut buf[..3], 0x010203)) { abort(); }
            if (b::read_be(&buf[..3]).unwrap() != 0x030201) { abort(); }
            let @wide = b::copy("123456789");
            if (b::write_be(&mut wide[..], 0) || b::write_le(&mut wide[..0], 0)) { abort(); }
            match (b::read_be("")) { Option::None => {}, _ => abort(), }
            match (b::read_le(&wide[..])) { Option::None => {}, _ => abort(), }
            if (!b::write_be(&mut wide[..8], 0xffffffffffffffff)) { abort(); }
            if (b::read_le(&wide[..8]).unwrap() != 0xffffffffffffffff) { abort(); }
            if (!a::is_whitespace(11) || a::is_whitespace(14)) { abort(); }
            if (!a::is_hex_digit(102) || a::is_hex_digit(103)) { abort(); }
            if (!a::is_alphanumeric(90) || a::is_alphanumeric(95)) { abort(); }
            if (!a::equal_ignore_case("Ab", "aB") || a::equal_ignore_case("a", "AA")) { abort(); }
            if (a::lower(255) != 255 || a::upper(128) != 128 || a::upper(122) != 90) { abort(); }
            if (a::digit_value(48).unwrap() != 0 || a::digit_value(122).unwrap() != 35) { abort(); }
            match (a::digit_value(255)) { Option::None => {}, _ => abort(), }
        }
        "#,
    );
}

#[test]
fn text_views_keep_empty_fields_and_distinguish_crlf() {
    check(
        "text.lang",
        r#"
        import /string as s;
        import /iter;
        import /unwrap;

        fn main() -> void {
            if (s::find("éx", "x").unwrap() != 2) { abort(); }
            if (!s::equal(s::trim(" \t\r\n"), "")) { abort(); }
            if (!s::equal(s::trim(" \na b\t"), "a b")) { abort(); }
            let (head, tail) = s::split_once("x=y=z", "=").unwrap();
            if (!s::equal(head, "x") || !s::equal(tail, "y=z")) { abort(); }
            let parts = s::split("::a::::b::", "::").collect();
            let kept = s::split("x::y", ":").filter(|field| len(*field) != 0).collect();
            if (len(&kept[..]) != 2 || !s::equal(kept[1], "y")) { abort(); }
            let text = s::join_with(&parts[..], "|");
            if (!s::equal(&text[..], "|a||b|")) { abort(); }
            if (s::split("", ",").count() != 1 || s::split("x", "").count() != 1) { abort(); }
            let replaced = s::replace("aaa", "aa", "x");
            if (!s::equal(&replaced[..], "xa")) { abort(); }
            let same = s::replace("a", "", "x");
            if (!s::equal(&same[..], "a")) { abort(); }
            let lines = s::lines("a\r\n\nx\r").collect();
            if (len(&lines[..]) != 3 || !s::equal(lines[0], "a")) { abort(); }
            if (len(lines[1]) != 0 || !s::equal(lines[2], "x\r")) { abort(); }
            if (s::lines("").count() != 0 || s::lines("\n").count() != 1) { abort(); }
        }
        "#,
    );
}

#[test]
fn lazy_adapters_stop_without_probing_and_transfer_owned_items() {
    check(
        "adapters.lang",
        r#"
        import /iter;
        import /unwrap;

        gen numbers() -> i64 { yield 0; yield 1; yield 2; abort(); }
        gen names() -> &[u8] { yield "x"; yield "y"; }
        gen boxes() -> Box<i64> { yield boxed(1); yield boxed(2); }

        fn main() -> void {
            let pairs = numbers().zip(names()).collect();
            if (len(&pairs[..]) != 2) { abort(); }
            let (n, name) = pairs[1];
            if (n != 1 || name[0] != 121) { abort(); }
            let data = numbers().skip(1).take(2).enumerate().collect();
            let (i, value) = data[1];
            if (i != 1 || value != 2) { abort(); }
            if (!numbers().any(|n| n == 1) || numbers().all(|n| n == 0)) { abort(); }
            if (!numbers().take(0).all(|n| false) || numbers().take(0).any(|n| true)) { abort(); }
            if (numbers().find(|n| *n == 1).unwrap() != 1) { abort(); }
            if (names().skip(5).count() != 0 || names().skip(0).count() != 2) { abort(); }
            let saved = boxes().filter(|n| **n == 2).collect();
            if (len(&saved[..]) != 1 || *saved[0] != 2) { abort(); }
            let found = boxes().find(|n| **n == 1).unwrap();
            if (*found != 1 || !"xyz".items().any(|c| *c == 121)) { abort(); }
            let xs = [1, 2, 3];
            let retained = items(&xs[..]).filter(|x| **x > 1).collect();
            if (*retained[0] != 2 || *retained[1] != 3) { abort(); }
        }
        "#,
    );
}

#[test]
fn paths_keep_relative_parents_and_root_boundaries() {
    check(
        "paths.lang",
        r#"
        import /path as p;
        import /bytes as b;
        import /unwrap;

        fn expect(actual: Array<u8>, wanted: &[u8]) -> void {
            if (!b::equal(&actual[..], wanted)) { abort(); }
        }
        fn main() -> void {
            expect(p::normalize(""), ".");
            expect(p::normalize("x/y/../../.."), "..");
            expect(p::normalize("../../x/./../a"), "../../a");
            expect(p::normalize("/../a//b/..//./c/"), "/a/c");
            expect(p::normalize("//a/../../.."), "/");
            expect(p::combine("x", "/y"), "/y");
            expect(p::combine("/x/", "y"), "/x/y");
            expect(p::combine("z", ""), "z");
            if (!b::equal(p::parent("a//b///").unwrap(), "a")) { abort(); }
            if (!b::equal(p::parent("/a").unwrap(), "/")) { abort(); }
            if (len(p::parent("a").unwrap()) != 0) { abort(); }
            if (!b::equal(p::file_name("/a//b/").unwrap(), "b")) { abort(); }
            if (!b::equal(p::extension("/a/x.b.c").unwrap(), "c")) { abort(); }
            match (p::file_name("///")) { Option::None => {}, _ => abort(), }
            match (p::extension(".env")) { Option::None => {}, _ => abort(), }
            match (p::extension("..")) { Option::None => {}, _ => abort(), }
            if (len(p::extension("name.").unwrap()) != 0) { abort(); }
        }
        "#,
    );
}

#[test]
fn sort_and_lower_bound_share_a_strict_order() {
    check(
        "order.lang",
        r#"
        import /algorithm as a;
        import /unwrap;
        fn less(x: &i64, y: &i64) -> bool { *x < *y }

        fn main() -> void {
            let @xs = [8, 2, 8, 3, 0, 3, 1];
            a::sort_by(&mut xs[..], less);
            let expected = [0, 1, 2, 3, 3, 8, 8];
            for (i in 0..len(&xs[..])) {
                if (xs[i] != expected[i]) { abort(); }
            }
            let key = 3;
            if (a::binary_search_by(&xs[..], &key, less).unwrap() != 3) { abort(); }
            let missing = 4;
            if (a::binary_search_by(&xs[..], &missing, less).unwrap_err() != 5) { abort(); }
            if (*a::min_by(&xs[..], less).unwrap() != 0) { abort(); }
            if (*a::max_by(&xs[..], less).unwrap() != 8) { abort(); }
            a::reverse(&mut xs[..]);
            if (xs[0] != 8 || xs[6] != 0) { abort(); }
            a::swap(&mut xs[..], 1, 1);
            if (xs[1] != 8) { abort(); }
            a::sort_by(&mut xs[..0], less);
            a::reverse(&mut xs[..1]);
            match (a::min_by(&xs[..0], less)) { Option::None => {}, _ => abort(), }
            let @ys = [1, 4, -5, 2];
            a::sort_by(&mut ys[..], |x, y| *x > *y);
            if (ys[0] != 4 || ys[3] != -5) { abort(); }
            let @boxes = [boxed(7), boxed(3), boxed(4)];
            a::sort_by(&mut boxes[..], |x, y| **x < **y);
            a::swap(&mut boxes[..], 2, 0);
            a::swap(&mut boxes[..], 1, 1);
            if (*boxes[0] != 7 || *boxes[1] != 4 || *boxes[2] != 3) { abort(); }
            let @refs = [&key, &missing];
            a::reverse(&mut refs[..]);
            if (*refs[0] != 4 || *refs[1] != 3) { abort(); }
        }
        "#,
    );
}

#[test]
fn sort_handles_ordered_runs_equal_keys_and_uneven_partitions() {
    check(
        "sort_runs.lang",
        r#"
        import /algorithm as a;

        fn ordered(@xs: Array<i64>) -> void {
            let @ys = clone(&xs);
            let @calls: usize = 0;
            a::sort_by(&mut xs[..], |x, y| with (n = &mut calls) { *n += 1; *x < *y });
            if (calls != len(&xs[..]) - 1) { abort(); }
            calls = 0;
            a::stable_sort_by(&mut ys[..], |x, y| with (n = &mut calls) { *n += 1; *x < *y });
            if (calls != len(&ys[..]) - 1) { abort(); }
            for (i in 0..len(&xs[..])) { if (ys[i] != xs[i]) { abort(); } }
            for (i in 1..len(&xs[..])) { if (xs[i-1] > xs[i]) { abort(); } }
        }
        fn main() -> void {
            let @ascending = array::<i64>();
            let @descending = array::<i64>();
            let @equal = array::<i64>();
            for (i in 0..64) {
                push(&mut ascending, i);
                push(&mut descending, 63 - i);
                push(&mut equal, 7);
            }
            ordered(move ascending);
            ordered(move descending);
            ordered(move equal);

            // Four identical descending runs exercise recursive sampling.
            let @xs = array::<usize>();
            for (i in 0..512) { push(&mut xs, ((512 - i) * 4) % 512); }
            a::sort_by(&mut xs[..], |x, y| *x < *y);
            for (i in 0..512) { if (xs[i] != (i / 4) * 4) { abort(); } }
        }
        "#,
    );
}

#[test]
fn sort_keeps_owners_and_comparator_captures_across_partitions() {
    check(
        "sort_owners.lang",
        r#"
        import /algorithm as a;

        fn main() -> void {
            let @boxes = array::<Box<i64>>();
            for (i in 0..97) { push(&mut boxes, boxed((i * 43) % 97)); }
            let @calls: usize = 0;
            a::sort_by(&mut boxes[..], |x, y| with (n = &mut calls) { *n += 1; **x > **y });
            if (calls < 96) { abort(); }
            for (i in 0..97) { if (*boxes[i] != 96 - (i as i64)) { abort(); } }
        }
        "#,
    );
}

#[test]
fn generic_sort_skips_duplicate_classes_for_copyable_values_and_owners() {
    check(
        "sort_duplicates.lang",
        r#"
        import /algorithm as a;

        struct Ticket { id: usize; }
        impl !Copy for Ticket;

        fn sort<T: a::swap>(data: &mut [T], less: fn(&T, &T) -> bool) -> void {
            a::sort_by(move data, move less);
        }

        fn main() -> void {
            let @keys = array::<usize>();
            let @tickets = array::<Ticket>();
            let @seen = array::<bool>();
            for (i in 0..256) {
                push(&mut keys, i % 2);
                push(&mut tickets, Ticket { id: i });
                push(&mut seen, false);
            }
            let @copies: usize = 0;
            let @moves: usize = 0;
            sort(&mut keys[..], |x, y| with (n = &mut copies) { *n += 1; *x < *y });
            sort(&mut tickets[..], |x, y| with (n = &mut moves) {
                *n += 1;
                (*x).id % 2 < (*y).id % 2
            });
            // Two key classes need only a few scans, even with recursive sampling.
            if (copies > 5 * 256 || moves > 5 * 256) { abort(); }
            for (i in 0..256) {
                let id = tickets[i].id;
                if (keys[i] != i / 128 || id % 2 != keys[i] || seen[id]) { abort(); }
                seen[id] = true;
            }
        }
        "#,
    );
}

#[test]
fn the_heap_fallback_sorts_the_remaining_subslice() {
    check(
        "unbalanced.lang",
        r#"
        import /algorithm as a;

        fn main() -> void {
            // Work backwards from a sorted prefix and a descending tail.
            // Undo each partition's two pivot swaps. The first and middle
            // samples then hold the two smallest remaining keys.
            let @xs = array::<usize>();
            for (i in 0..60) { push(&mut xs, if (i < 20) { i } else { 79 - i }); }
            for (k in 0..10) {
                let lo = 2 * (9 - k);
                let pivot = lo + 4 * ((60 - lo) / 8);
                a::swap(&mut xs[..], lo + 1, 59);
                a::swap(&mut xs[..], pivot, 59);
            }

            // The first comparison within the tail must inspect heap
            // positions 19 and 39 after the ten partitions exhaust depth.
            let @heap = false;
            a::sort_by(&mut xs[..], |x, y| with (started = &mut heap) {
                if (!*started && *x >= 20 && *y >= 20) {
                    if (*x != 40 || *y != 20) { abort(); }
                    *started = true;
                }
                *x < *y
            });
            if (!heap) { abort(); }
            for (i in 0..60) { if (xs[i] != i) { abort(); } }
        }
        "#,
    );
}

#[test]
fn both_sorts_preserve_every_record_across_size_thresholds() {
    check(
        "sort_thresholds.lang",
        r#"
        import /algorithm as a;

        // The original position is the record ID. Squared residues give
        // unequal run lengths and duplicate keys on both sides of a merge.
        fn key(id: usize) -> usize { (id * id) % 11 }
        fn less(x: &usize, y: &usize) -> bool { key(*x) < key(*y) }

        fn verify(ids: &[usize], n: usize, stable: bool) -> void {
            if (len(ids) != n) { abort(); }
            let @seen = array::<bool>();
            for (i in 0..n) { push(&mut seen, false); }
            for (i in 0..n) {
                let id = ids[i];
                if (id >= n || seen[id]) { abort(); }
                seen[id] = true;
                if (i > 0) {
                    let prev = ids[i - 1];
                    if (key(prev) > key(id)) { abort(); }
                    if (stable && key(prev) == key(id) && prev > id) { abort(); }
                }
            }
        }

        fn main() -> void {
            let sizes: Array<usize> = [0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 129];
            for (n in move sizes) {
                let @xs = array::<usize>();
                for (i in 0..n) { push(&mut xs, i); }
                let @ys = clone(&xs);
                a::sort_by(&mut xs[..], less);
                a::stable_sort_by(&mut ys[..], less);
                verify(&xs[..], n, false);
                verify(&ys[..], n, true);
            }
        }
        "#,
    );
}

#[test]
fn stable_sort_keeps_boxed_ties_across_runs_and_respects_slice_bounds() {
    check(
        "stable_sort_boxes.lang",
        r#"
        import /algorithm as a;

        fn sort(xs: &mut [Box<i64>]) -> usize {
            let @calls: usize = 0;
            a::stable_sort_by(move xs, |x, y| with (n = &mut calls) {
                *n += 1;
                **x / 10 < **y / 10
            });
            calls
        }

        fn main() -> void {
            // The tens digit is the key. The first descending run ends
            // at 21 because 22 has the same key. Neither guard may move.
            let @xs = [boxed(999), boxed(41), boxed(31), boxed(21), boxed(22),
                boxed(32), boxed(11), boxed(23), boxed(42), boxed(12), boxed(-1)];
            if (sort(&mut xs[1..1]) != 0 || sort(&mut xs[1..2]) != 0) { abort(); }
            if (sort(&mut xs[1..10]) <= 8) { abort(); }
            let expected = [999, 11, 12, 21, 22, 23, 31, 32, 41, 42, -1];
            for (i in 0..len(&xs[..])) { if (*xs[i] != expected[i]) { abort(); } }
        }
        "#,
    );
}

#[test]
fn query_decoding_preserves_repeated_keys_and_escape_positions() {
    check(
        "query.lang",
        r#"
        import /url as u;
        import /bytes as b;
        import /unwrap;

        fn main() -> void {
            let raw: [u8; 4] = [0, 255, 32, 43];
            let encoded = u::percent_encode(&raw[..]);
            if (!b::equal(&encoded[..], "%00%FF%20%2B")) { abort(); }
            let decoded = u::percent_decode("%00%ff%20+").unwrap();
            if (!b::equal(&decoded[..], &raw[..])) { abort(); }
            let params = u::parse_query("a=b+c&&a=%2B%26%3d&k&=v&").unwrap();
            if (len(&params[..]) != 4) { abort(); }
            if (!b::equal(&params[0].value[..], "b c")) { abort(); }
            if (!b::equal(&params[1].value[..], "+&=")) { abort(); }
            let query = u::encode_query(&params[..]);
            if (!b::equal(&query[..], "a=b%20c&a=%2B%26%3D&k=&=v")) { abort(); }
            let err = u::parse_query("a=b&k=x%0Z").unwrap_err();
            if (err.offset != 7) { abort(); }
            let short = u::percent_decode("x%0").unwrap_err();
            if (short.offset != 1) { abort(); }
        }
        "#,
    );
}

#[test]
fn csv_records_preserve_embedded_newlines_and_stop_after_first_error() {
    check(
        "csv.lang",
        r#"
        import /csv as c;
        import /bytes as b;
        import /iter;
        import /unwrap;

        fn bad(data: &[u8]) -> c::Error {
            let @rows = c::records(data);
            let e = rows.next().unwrap().unwrap_err();
            match (rows.next()) { Option::None => {}, _ => abort(), }
            e
        }

        fn main() -> void {
            let @buf = array::<u8>();
            c::write_record(&mut buf, &["x,y", "a\"b", "a\r\nb", ""]);
            if (!b::equal(&buf[..], "\"x,y\",\"a\"\"b\",\"a\r\nb\",\r\n")) { abort(); }
            let @rows = c::records(&buf[..]);
            let row = rows.next().unwrap().unwrap();
            if (len(&row[..]) != 4 || !b::equal(&row[1][..], "a\"b")) { abort(); }
            if (!b::equal(&row[2][..], "a\r\nb") || len(&row[3][..]) != 0) { abort(); }
            if (c::records("").count() != 0 || c::records("x\n\ry\r\nz").count() != 4) { abort(); }
            match (bad("a\"\nx")) { c::Error::UnexpectedQuote(1) => {}, _ => abort(), }
            match (bad("a,\"x")) { c::Error::UnclosedQuote(2) => {}, _ => abort(), }
            match (bad("\"a\"x")) { c::Error::AfterQuote(3) => {}, _ => abort(), }
        }
        "#,
    );
}
