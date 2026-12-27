//! Facts that survive a handoff between a shared handle and its claim.

#[path = "support/program.rs"]
pub mod program;

use program::{capability_rejection as rejects, run};

#[test]
fn destroying_one_holder_keeps_a_copied_literal_readable() {
    let source = r#"
struct Holder { data: &[u8]; }
drop(h: &mut Holder) { (*h).data = "new"; }
fn main() -> void {
    let old = "old";
    let h = Holder { data: old };
    let copy = h.data;
    drop h;
    if (copy[0] != 111 || old[0] != 111) { abort(); }
}
"#;
    run("replace_literal.lang", source);
}

#[test]
fn an_empty_inbox_and_a_delivered_borrow_use_their_own_publications() {
    let source = r#"
import /sync as sync;
import /collections as q;

enum Msg { Fill(&[u8]), Dismiss }
struct Packet { message: Msg; }
struct Inbox { pending: q::Deque<Packet>; }

fn poll(inbox: &sync::Mutex<Inbox>) -> u8 {
    let item = {
        let @guard = sync::lock(inbox);
        let data = sync::value(&mut guard);
        q::deque_pop_front(&mut (*data).pending)
    };
    match (move item) {
        Option::Some(packet) => match (packet.message) {
            Msg::Fill(s) => s[0],
            Msg::Dismiss => 1,
        },
        Option::None => 0,
    }
}

fn main() -> void {
    let empty = sync::mutex(Inbox { pending: q::deque::<Packet>() });
    if (poll(&empty) != 0) { abort(); }
    let first = Packet { message: Msg::Fill("abc") };
    let second = Packet { message: Msg::Dismiss };
    let queue = sync::mutex(Inbox { pending: q::deque_from([first, second]) });
    if (poll(&queue) != 97 || poll(&queue) != 1 || poll(&queue) != 0) { abort(); }
}
"#;
    run("borrowed_messages.lang", source);
}

#[test]
fn the_last_reference_from_an_optional_payload_still_pins_the_source() {
    let source = r#"
import /unwrap;
fn main() -> void {
    let bytes: Array<u8> = [42];
    let old = shared(Option::Some(&bytes[..]));
    let h = retain(&old);
    drop old;
    let @claim = try_claim(&h).unwrap();
    let view = match (*claim_mut(&mut claim)) {
        Option::Some(value) => value,
        Option::None => abort(),
    };
    publish(move claim);
    drop h;
    if (view[0] != 42) { abort(); }
}
"#;
    run("retained_slice.lang", source);
    let released = source.replace("drop h;", "drop h; drop bytes;");
    let diagnostics = rejects("expired_slice.lang", &released);
    assert!(diagnostics.iter().any(|e| e.code.code() == "C002"));
}

#[test]
fn a_publication_through_an_alias_can_populate_an_empty_array() {
    let source = r#"
import /unwrap;
enum Packet { Name(&[u8]), Item(Box<i64>) }
fn main() -> void {
    let h = shared(array::<Packet>());
    let peer = retain(&h);
    let @writer = try_claim(&peer).unwrap();
    push(claim_mut(&mut writer), Packet::Item(boxed(3)));
    publish(move writer);
    let @reader = try_claim(&h).unwrap();
    let items = claim_mut(&mut reader);
    let before = move (*items)[0];
    let after = move (*items)[0];
    (*items)[0] = move before;
    publish(move reader);
}
"#;
    let diagnostics = rejects("second_move.lang", source);
    assert!(diagnostics.iter().any(|e| e.code.code() == "C007"));
    let once = source.replace("let after = move (*items)[0];", "");
    run("restored_member.lang", &once);
}
