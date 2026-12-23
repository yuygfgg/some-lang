//! Deliver compiler results in a controlled order. No test depends on how
//! long a particular machine takes to expand a transformation.

use super::*;

fn open(refresh: bool) -> (Server, Connection, PathBuf, Url) {
    let (connection, client) = Connection::memory();
    let mut server = Server {
        connection,
        std_root: Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std"),
        meta: MetaMode::Interpreted,
        next_refresh: refresh.then_some(0),
        documents: BTreeMap::new(),
        published: BTreeMap::new(),
    };
    let path = normalize_path(&std::env::temp_dir().join("open-document.lang"));
    let uri = Url::from_file_path(&path).unwrap();
    server
        .notify(Notification::new(
            "textDocument/didOpen".into(),
            json!({
                "textDocument": {
                    "uri": uri, "languageId": "some-lang", "version": 1,
                    "text": "@(missing) { fn old() -> void {} }"
                }
            }),
        ))
        .unwrap();
    (server, client, path, uri)
}

fn finish(server: &mut Server, job: Job, rx: Worker) {
    let (path, result) = rx.recv_timeout(Duration::from_secs(10)).unwrap();
    server.finish(&path, job, result).unwrap();
}

fn response(client: &Connection, expected: i32) -> Value {
    let Message::Response(response) = client.receiver.try_recv().unwrap() else {
        panic!("expected a response")
    };
    assert_eq!(response.id, expected.into());
    response.response_result.unwrap()
}

fn tokens(uri: &Url, id: i32) -> Request {
    Request::new(
        id.into(),
        "textDocument/semanticTokens/full".into(),
        json!({"textDocument": {"uri": uri}}),
    )
}

fn expect_refresh(client: &Connection) {
    let Message::Request(refresh) = client.receiver.try_recv().expect("expected a refresh") else {
        panic!("expected a refresh request")
    };
    assert_eq!(refresh.method, "workspace/semanticTokens/refresh");
    assert!(client.receiver.is_empty());
}

#[test]
fn editing_during_a_check_uses_new_syntax_and_refreshes_only_the_new_revision() {
    let (mut server, client, path, uri) = open(true);
    let first = server.start(path.clone(), Job::Index).unwrap();
    finish(&mut server, Job::Index, first);
    let stale = server.start(path.clone(), Job::Check).unwrap();
    server.request(tokens(&uri, 1)).unwrap();
    assert!(response(&client, 1)["data"].as_array().unwrap().len() > 5);

    server
        .notify(Notification::new(
            "textDocument/didChange".into(),
            json!({
                "textDocument": {"uri": uri, "version": 2},
                "contentChanges": [{"text": "@(missing) { fn new() -> void {} }"}]
            }),
        ))
        .unwrap();
    server
        .request(Request::new(
            2.into(),
            "textDocument/hover".into(),
            json!({
                "textDocument": {"uri": uri}, "position": {"line": 0, "character": 17}
            }),
        ))
        .unwrap();
    assert!(client.receiver.is_empty());
    let (_, _, next) = server.next_job(true, false).unwrap();
    assert!(next == Job::Index);
    let second = server.start(path.clone(), next).unwrap();
    finish(&mut server, Job::Check, stale);
    assert!(client.receiver.is_empty());
    finish(&mut server, Job::Index, second);
    assert_eq!(
        response(&client, 2)["contents"]["value"],
        "fn new() -> void"
    );

    let latest = server.start(path, Job::Check).unwrap();
    for id in [3, 4] {
        server.request(tokens(&uri, id)).unwrap();
        assert!(!response(&client, id)["data"].as_array().unwrap().is_empty());
    }
    finish(&mut server, Job::Check, latest);
    let Message::Notification(diagnostics) = client.receiver.try_recv().unwrap() else {
        panic!()
    };
    assert_eq!(diagnostics.params["version"], 2);
    expect_refresh(&client);
}

#[test]
fn a_dependency_change_preserves_the_refresh_for_an_unchanged_buffer() {
    let (mut server, client, path, uri) = open(true);
    let dependency = path.with_file_name("dependency.lang");
    let index = server.start(path.clone(), Job::Index).unwrap();
    finish(&mut server, Job::Index, index);
    let stale = server.start(path.clone(), Job::Check).unwrap();
    let recheck = |server: &mut Server| {
        let index = server.start(path.clone(), Job::Index).unwrap();
        finish(server, Job::Index, index);
        let latest = server.start(path.clone(), Job::Check).unwrap();
        finish(server, Job::Check, latest);
    };

    // A dependency appears after the client requested provisional tokens.
    server.request(tokens(&uri, 1)).unwrap();
    response(&client, 1);
    server.invalidate(&dependency, Instant::now(), true);
    finish(&mut server, Job::Check, stale);
    assert!(client.receiver.is_empty());
    recheck(&mut server);
    let Message::Notification(diagnostics) = client.receiver.try_recv().unwrap() else {
        panic!()
    };
    assert_eq!(diagnostics.params["version"], 1);
    expect_refresh(&client);

    // A new file can also invalidate tokens from a completed check.
    server.request(tokens(&uri, 2)).unwrap();
    response(&client, 2);
    server.invalidate(&dependency, Instant::now(), true);
    recheck(&mut server);
    expect_refresh(&client);
}

#[test]
fn law_events_only_refresh_documents_that_read_the_changed_input() {
    let (mut server, _client, path, _) = open(false);
    let source = path.with_file_name("Order.lean");
    let index = path.parent().unwrap().join(".some-build/lean/laws/a.json");
    let other = path.with_file_name("Unrelated.lean");
    let job = |server: &mut Server| {
        let check = server.start(path.clone(), Job::Check).unwrap();
        let (_, result) = check.recv_timeout(Duration::from_secs(10)).unwrap();
        let mut snapshot = result.unwrap();
        snapshot.law_inputs.extend([source.clone(), index.clone()]);
        Some(snapshot)
    };

    let first = job(&mut server);
    server.invalidate(&other, Instant::now(), true);
    server.finish(&path, Job::Check, first).unwrap();
    server.invalidate(&other, Instant::now(), true);
    assert!(matches!(server.documents[&path].state, State::Ready(_)));
    server.invalidate(&index, Instant::now(), true);
    assert!(matches!(server.documents[&path].state, State::Pending(_)));

    let stale = job(&mut server);
    server.invalidate(&source, Instant::now(), false);
    server.finish(&path, Job::Check, stale).unwrap();
    assert!(matches!(server.documents[&path].state, State::Pending(_)));
}

#[test]
fn a_client_without_refresh_support_receives_one_final_token_stream() {
    let (mut server, client, path, uri) = open(false);
    let syntax = server.start(path.clone(), Job::Index).unwrap();
    finish(&mut server, Job::Index, syntax);
    server.request(tokens(&uri, 1)).unwrap();
    assert!(client.receiver.is_empty());
    let check = server.start(path, Job::Check).unwrap();
    finish(&mut server, Job::Check, check);
    assert!(!response(&client, 1)["data"].as_array().unwrap().is_empty());
    assert!(matches!(
        client.receiver.try_recv(),
        Ok(Message::Notification(_))
    ));
    assert!(client.receiver.is_empty());
}
