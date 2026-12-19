use std::fs;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

use lsp_server::{Message, Notification, Request};
use lsp_types::Url;
use serde_json::{json, Value};

const SERVER: &str = env!("CARGO_BIN_EXE_some-lang-lsp");

struct Client {
    server: Child,
    messages: Receiver<Message>,
    id: i32,
}

impl Client {
    fn start(root: &Path) -> Self {
        let sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
        Self::with_sdk(root, &sdk)
    }

    fn with_sdk(root: &Path, sdk: &Path) -> Self {
        let mut server = Command::new(SERVER)
            .arg("--std-root")
            .arg(sdk)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        // Bound the wait if a regression prevents a response or notification.
        let mut output = BufReader::new(server.stdout.take().unwrap());
        let (tx, messages) = mpsc::channel();
        std::thread::spawn(move || {
            while let Some(message) = Message::read(&mut output).unwrap() {
                if tx.send(message).is_err() {
                    break;
                }
            }
        });
        let mut client = Self {
            server,
            messages,
            id: 0,
        };
        let init = client.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": Url::from_directory_path(root).unwrap(),
                "capabilities": {"textDocument": {"publishDiagnostics": {
                    "relatedInformation": true, "versionSupport": true
                }}}
            }),
        );
        assert!(init["capabilities"]["semanticTokensProvider"].is_object());
        assert_eq!(init["capabilities"]["inlayHintProvider"], true);
        assert_eq!(init["capabilities"]["implementationProvider"], true);
        client.notify("initialized", json!({}));
        client
    }

    fn receive(&self) -> Message {
        self.messages.recv_timeout(Duration::from_secs(20)).unwrap()
    }

    fn send(&mut self, message: impl Into<Message>) {
        message
            .into()
            .write(self.server.stdin.as_mut().unwrap())
            .unwrap();
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(Notification::new(method.into(), params));
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.id += 1;
        self.send(Request::new(self.id.into(), method.into(), params));
        loop {
            if let Message::Response(response) = self.receive() {
                assert_eq!(response.id, self.id.into());
                return response.response_result.unwrap();
            }
        }
    }

    fn open(&mut self, uri: &Url, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({"textDocument": {
                "uri": uri, "languageId": "some-lang", "version": 1, "text": text
            }}),
        );
    }

    fn change(&mut self, uri: &Url, version: i32, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}]
            }),
        );
    }

    fn close(&mut self, uri: &Url) {
        self.notify(
            "textDocument/didClose",
            json!({"textDocument": {"uri": uri}}),
        );
    }

    fn completions(&mut self, at: Value) -> Vec<Value> {
        let mut response = self.request("textDocument/completion", at);
        if let Some(items) = response.get_mut("items") {
            response = items.take();
        }
        serde_json::from_value(response).unwrap()
    }

    fn shutdown(mut self) {
        self.request("shutdown", Value::Null);
        // Restart can race a final save notification.
        self.notify(
            "textDocument/didSave",
            json!({"textDocument":{"uri":"file:///main.lang"}}),
        );
        self.notify("exit", Value::Null);
        assert!(self.server.wait().unwrap().success());
    }

    fn diagnostics(&self, uri: &Url, version: i32) -> Vec<Value> {
        loop {
            if let Message::Notification(mut event) = self.receive() {
                if event.method == "textDocument/publishDiagnostics"
                    && event.params["uri"] == uri.as_str()
                    && event.params["version"] == version
                {
                    return serde_json::from_value(event.params["diagnostics"].take()).unwrap();
                }
            }
        }
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.server.kill();
        let _ = self.server.wait();
    }
}

fn external_sdk(root: &Path) -> PathBuf {
    let sdk = root.join("external sdk");
    fs::create_dir_all(sdk.join("prelude")).unwrap();
    fs::write(
        sdk.join("some.toml"),
        r#"manifest_version = 1
        [package]
        name = "custom"
        kind = "stdlib"
        [some.exports]
        "/clone" = "prelude/clone.lang"
    "#,
    )
    .unwrap();
    fs::write(
        sdk.join("prelude/clone.lang"),
        "export fn clone(sdk_input: &i64) -> i64 { *sdk_input }",
    )
    .unwrap();
    sdk
}

#[test]
fn implementation_follows_open_importers_and_their_edits() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut client = Client::start(&root);
    let api = Url::from_file_path(root.join("api.lang")).unwrap();
    let main = Url::from_file_path(root.join("main.lang")).unwrap();
    let header = "export interface<T> fn value(x: &T) -> i64;";
    let source =
        "import ./api as a;\nimpl a::value(x: &i64) { *x }\nfn get(x: &i64) -> i64 { a::value(x) }";
    client.open(&api, header);
    client.open(&main, source);
    let call = json!({"textDocument":{"uri": main}, "position":{"line":2,"character":30}});
    let declaration = client.request("textDocument/definition", call.clone());
    assert_eq!(declaration["uri"], api.as_str());
    let at = json!({"textDocument":{"uri": api}, "position":declaration["range"]["start"]});
    let target = |line| {
        json!([{"uri":main, "range":{
            "start":{"line":line,"character":8}, "end":{"line":line,"character":13}
        }}])
    };
    assert_eq!(
        client.request("textDocument/implementation", call),
        target(1)
    );
    assert_eq!(
        client.request("textDocument/implementation", at.clone()),
        target(1)
    );
    client.change(&main, 2, &format!("\n{source}"));
    assert_eq!(
        client.request("textDocument/implementation", at.clone()),
        target(2)
    );
    client.close(&main);
    assert_eq!(client.request("textDocument/implementation", at), json!([]));
    client.shutdown();
}

#[test]
fn startup_requires_an_explicit_complete_standard_library() {
    fn rejected(command: &mut Command, reason: &str) {
        let result = command.output().unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success());
        assert!(error.contains(reason), "{error}");
    }

    rejected(&mut Command::new(SERVER), "--std-root");
    rejected(Command::new(SERVER).arg("--std-root"), "--std-root");
    let dir = tempfile::tempdir().unwrap();
    let sdk = external_sdk(dir.path());
    let mut command = Command::new(SERVER);
    command.arg("--std-root").arg(&sdk);
    let module = sdk.join("prelude/clone.lang");
    let text = fs::read_to_string(&module).unwrap();
    fs::remove_file(&module).unwrap();
    rejected(&mut command, "clone.lang");
    fs::write(module, text).unwrap();
    fs::write(
        sdk.join("some.toml"),
        "manifest_version = 1\n[package]\nname = 'ordinary'\nkind = 'library'\n",
    )
    .unwrap();
    rejected(&mut command, "some.toml");
}

#[test]
fn editor_features_use_the_external_prelude() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let sdk = external_sdk(&root);
    let mut client = Client::with_sdk(&root, &sdk);
    let uri = Url::from_file_path(root.join("main.lang")).unwrap();
    client.open(&uri, "fn main() -> void { }");
    assert!(client.diagnostics(&uri, 1).is_empty());
    let items = client.completions(json!({
        "textDocument": {"uri": uri}, "position": {"line": 0, "character": 19}
    }));
    let item = items.iter().find(|item| item["label"] == "clone").unwrap();
    assert!(
        item["detail"].as_str().unwrap().contains("sdk_input"),
        "{item}"
    );
    for name in ["Clone", "print", "print_i64"] {
        assert!(!items.iter().any(|item| item["label"] == name));
    }

    client.change(
        &uri,
        2,
        "fn main() -> void {\n    let n: i64 = 7;\n    let _ = clone(&n);\n}",
    );
    assert!(client.diagnostics(&uri, 2).is_empty());
    let at = json!({"textDocument": {"uri": uri}, "position": {"line": 2, "character": 13}});
    let hover = client.request("textDocument/hover", at.clone());
    assert!(
        hover["contents"].to_string().contains("sdk_input"),
        "{hover}"
    );
    let target = client.request("textDocument/definition", at);
    let location = target.get(0).unwrap_or(&target);
    let expected = Url::from_file_path(sdk.join("prelude/clone.lang")).unwrap();
    assert_eq!(location["uri"], expected.as_str());

    // The external clone accepts only integers. The generic SDK clone accepts bool.
    client.change(
        &uri,
        3,
        "fn main() -> void { let flag = true; let n = clone(&flag); }",
    );
    let errors = client.diagnostics(&uri, 3);
    assert!(errors.iter().any(|d| d["code"] == "T001"), "{errors:?}");
    client.shutdown();
}

#[test]
fn a_borrow_diagnostic_tracks_the_use_guard_across_edits() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("borrow.lang")).unwrap();
    let mut client = Client::start(&root);
    let source = "fn f(n: i64) -> void {
        let @x = 1;
        let r = &x;
        if (n >= 0) { x = 2; }
        if (n == 7) { let _ = *r; }
    }
    fn main() -> void { f(7); }";
    client.open(&uri, source);
    let errors = client.diagnostics(&uri, 1);
    let conflict = errors.iter().find(|d| d["code"] == "C008").unwrap();
    let message = conflict["message"].as_str().unwrap();
    assert!(
        message.contains("possible counterexample") && message.contains("n = 7"),
        "{message}"
    );
    assert_eq!(conflict["range"]["start"]["line"], 3);
    assert_eq!(
        conflict["relatedInformation"][0]["location"]["range"]["start"]["line"],
        2
    );
    client.change(&uri, 2, &source.replace("n == 7", "n < 0"));
    assert!(client.diagnostics(&uri, 2).is_empty());
    client.shutdown();
}

#[test]
fn an_edit_clears_ownership_errors_and_updates_language_features() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("unsaved entry.lang")).unwrap();
    let module = root.join("numbers.lang");
    fs::write(&module, "export fn increment(n: i64) -> i64 { n + 1 }").unwrap();

    let mut client = Client::start(&root);
    let broken = "fn main() -> void {
        let a = [7];
        let b = move a;
        let _ = a[0];
    }";
    client.open(&uri, broken);
    let published = client.diagnostics(&uri, 1);
    let moved = published.iter().find(|d| d["code"] == "C005").unwrap();
    assert_eq!(moved["range"]["start"]["line"], 3);
    let origin = &moved["relatedInformation"][0]["location"];
    assert_eq!(origin["uri"], uri.as_str());
    assert_eq!(origin["range"]["start"]["line"], 2);

    // The non-BMP character occupies two UTF-16 code units and four UTF-8 bytes.
    let prefix = "    /* \u{1f600} */ let n = nums::";
    let text =
        format!("import ./numbers as nums;\nfn main() -> void {{\n{prefix}increment(1);\n}}");
    client.change(&uri, 2, &text);
    assert!(client.diagnostics(&uri, 2).is_empty());

    let doc = json!({"textDocument": {"uri": uri}});
    let mut at = doc.clone();
    at["position"] = json!({"line": 2, "character": prefix.encode_utf16().count() + 2});
    let hover = client.request("textDocument/hover", at.clone());
    assert!(hover["contents"].to_string().contains("increment"));
    assert_eq!(
        hover["range"]["start"]["character"],
        prefix.encode_utf16().count()
    );
    let items = client.completions(at.clone());
    assert!(items.iter().any(|item| item["label"] == "increment"));

    let definition = client.request("textDocument/definition", at);
    let location = definition.get(0).unwrap_or(&definition);
    assert_eq!(
        location["uri"],
        Url::from_file_path(module).unwrap().as_str()
    );
    assert_eq!(location["range"]["start"]["line"], 0);
    let tokens = client.request("textDocument/semanticTokens/full", doc.clone());
    let data = tokens["data"].as_array().unwrap();
    assert!(!data.is_empty() && data.len().is_multiple_of(5));
    let symbols = client.request("textDocument/documentSymbol", doc.clone());
    assert!(symbols
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["name"] == "main"));

    client.close(&uri);
    client.shutdown();
}

#[test]
fn closing_a_dependency_rechecks_the_importer_against_disk() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = Url::from_file_path(root.join("main.lang")).unwrap();
    let module = root.join("numbers.lang");
    let on_disk = "export fn read() -> i64 { 7 }";
    fs::write(&module, on_disk).unwrap();
    let dependency = Url::from_file_path(&module).unwrap();

    let mut client = Client::start(&root);
    client.open(
        &entry,
        "import ./numbers as nums; fn main() -> void { let n: i64 = nums::read(); }",
    );
    assert!(client.diagnostics(&entry, 1).is_empty());
    client.open(&dependency, on_disk);
    assert!(client.diagnostics(&dependency, 1).is_empty());
    client.change(&dependency, 2, "export fn read() -> bool { true }");
    // The importer stays at version 1 while its dependency changes.
    let errors = client.diagnostics(&entry, 1);
    assert!(errors.iter().any(|d| d["code"] == "T001"), "{errors:?}");
    client.close(&dependency);
    assert!(client.diagnostics(&entry, 1).is_empty());
    assert_eq!(fs::read_to_string(module).unwrap(), on_disk);
    client.close(&entry);
    client.shutdown();
}

#[test]
fn edits_reject_old_revisions_and_refresh_watched_imports() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("main.lang")).unwrap();
    let module = root.join("unit.lang");
    fs::write(&module, "export fn unit() -> bool { false }").unwrap();
    let mut client = Client::start(&root);
    client.open(&uri, "fn main() -> void {}");
    client.change(&uri, 2, "fn main() -> void {");
    client.change(
        &uri,
        3,
        "import ./unit; fn main() -> void { let n: i64 = unit(); }",
    );
    client.change(&uri, 2, "fn main() -> void {");
    let errors = client.diagnostics(&uri, 3);
    assert!(errors.iter().any(|d| d["code"] == "T001"));
    fs::write(&module, "export fn unit() -> i64 { 1 }").unwrap();
    client.notify(
        "workspace/didChangeWatchedFiles",
        json!({"changes": [{"uri": Url::from_file_path(module).unwrap(), "type": 2}]}),
    );
    assert!(client.diagnostics(&uri, 3).is_empty());
    client.shutdown();
}

#[test]
fn inlay_hints_track_unsaved_edits_and_explicit_annotations() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("main.lang")).unwrap();
    let mut client = Client::start(&root);
    let prefix = "fn main() -> void { /* \u{1f600} */ let value";
    let document = json!({
        "textDocument": {"uri": uri},
        "range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}
    });
    for (version, suffix, expected) in [
        (1, " = 1; }", Some(": i64")),
        (2, " = true; }", Some(": bool")),
        (3, ": bool = true; }", None),
    ] {
        let text = format!("{prefix}{suffix}");
        if version == 1 {
            client.open(&uri, &text);
        } else {
            client.change(&uri, version, &text);
        }
        let hints = client.request("textDocument/inlayHint", document.clone());
        let expected: Vec<_> = expected
            .into_iter()
            .map(|label| {
                json!({
                    "position": {"line": 0, "character": prefix.encode_utf16().count()},
                    "kind": 1,
                    "label": label
                })
            })
            .collect();
        assert_eq!(hints, json!(expected));
    }
    client.shutdown();
}

#[test]
fn transformations_preserve_editor_coordinates_and_inferred_types() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("main.lang")).unwrap();
    let mut client = Client::start(&root);
    let text = r#"import /meta as m;
fn main() -> void {
    let total = @(|f| m::replace(m::text("42"))) {};
    let copy = total;
}"#;
    client.open(&uri, text);
    assert!(client.diagnostics(&uri, 1).is_empty());
    let at = json!({"textDocument": {"uri": uri}, "position": {"line": 3, "character": 16}});
    let hover = client.request("textDocument/hover", at.clone());
    assert!(hover["contents"].to_string().contains("i64"), "{hover}");
    let definition = client.request("textDocument/definition", at);
    let location = definition.get(0).unwrap_or(&definition);
    assert_eq!(location["uri"], uri.as_str());
    assert_eq!(
        location["range"]["start"],
        json!({"line": 2, "character": 8})
    );

    client.change(&uri, 2, &text.replace("42", "unknown_generated"));
    let errors = client.diagnostics(&uri, 2);
    let error = errors.iter().find(|d| d["code"] == "T002").unwrap();
    assert_eq!(error["range"]["start"], json!({"line": 2, "character": 18}));
    client.shutdown();
}

#[test]
fn builtin_definitions_follow_the_selected_sdk_and_open_buffers() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let sdk = external_sdk(&root);
    let folder = sdk.join("prelude/builtins");
    fs::create_dir(&folder).unwrap();
    let matrix = folder.join("matrix.lang");
    let signature = "fn try_row_layout<T>(view: RowView<T>, layout: RowLayout) -> Result<RowView<T>, (RowView<T>, LayoutError)>;";
    fs::write(&matrix, format!("// Local SDK\r\n{signature}\r\n")).unwrap();

    let mut client = Client::with_sdk(&root, &sdk);
    let entry = Url::from_file_path(root.join("main.lang")).unwrap();
    let target = Url::from_file_path(&matrix).unwrap();
    let text = "fn compact(v: RowView<i64>, layout: RowLayout) -> void {
    let result = try_row_layout(move v, layout);
}";
    client.open(&entry, text);
    assert!(client.diagnostics(&entry, 1).is_empty());
    let at = json!({"textDocument": {"uri": entry}, "position": {"line": 1, "character": 22}});
    let definition = client.request("textDocument/definition", at.clone());
    assert_eq!(definition["uri"], target.as_str());
    assert_eq!(
        definition["range"]["start"],
        json!({"line": 1, "character": 3})
    );
    let hover = client.request("textDocument/hover", at.clone());
    assert!(hover["contents"]["value"]
        .as_str()
        .unwrap()
        .starts_with("// Local SDK"));

    client.open(&target, &format!("\n\n    {signature}\n"));
    assert!(client.diagnostics(&target, 1).is_empty());
    let definition = client.request("textDocument/definition", at.clone());
    assert_eq!(
        definition["range"]["start"],
        json!({"line": 2, "character": 7})
    );
    assert_eq!(
        definition["range"]["end"],
        json!({"line": 2, "character": 21})
    );

    // A reduced SDK can omit declarations. Never link to the build machine.
    client.change(&target, 2, "// no matrix declarations");
    assert!(client.diagnostics(&target, 2).is_empty());
    assert_eq!(
        client.request("textDocument/definition", at.clone()),
        Value::Null
    );
    let hover = client.request("textDocument/hover", at);
    assert!(hover["contents"]["value"]
        .as_str()
        .unwrap()
        .starts_with("fn try_row_layout"));
    client.shutdown();
}

#[test]
fn expansion_requests_use_the_current_buffer_and_never_expose_wrappers() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let uri = Url::from_file_path(root.join("main.lang")).unwrap();
    let mut client = Client::start(&root);
    let op = root.join("ops.lang");
    fs::write(
        &op,
        r#"import /meta as m;
// Preserve this input.
export fn keep(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    m::keep()
}"#,
    )
    .unwrap();
    let text = "import ./ops as op;\n/* 🦀 */ @(op::keep) struct Initial {}\nfn main() -> void {}";
    client.open(&uri, text);
    let doc = json!({"textDocument":{"uri":uri}});
    let at = json!({"textDocument":{"uri":uri},"position":{"line":1,"character":9}});
    let declaration = client.request("textDocument/definition", at.clone());
    assert_eq!(
        declaration["uri"],
        Url::from_file_path(op).unwrap().as_str()
    );
    assert_eq!(
        declaration["range"]["start"],
        json!({"line":2,"character":10})
    );
    assert_eq!(
        client.request("textDocument/implementation", at.clone()),
        json!([declaration])
    );
    let hover = client.request("textDocument/hover", at.clone());
    assert!(hover["contents"]["value"]
        .as_str()
        .unwrap()
        .contains("fn keep("));
    let current = client.request("some-lang/expandMacro", at.clone());
    assert_eq!(current["name"], "keep");
    assert_eq!(current["range"]["start"], at["position"]);
    assert_eq!(current["expansion"], "struct Initial {}");
    let all = client.request("some-lang/expandMacro", doc.clone());
    let expanded = all["expansion"].as_str().unwrap();
    assert!(expanded.contains("struct Initial {}") && expanded.contains("fn main"));
    assert!(!expanded.contains("@(") && !expanded.contains("__invoke"));
    let outside = json!({"textDocument":{"uri":uri},"position":{"line":2,"character":4}});
    assert_eq!(
        client.request("some-lang/expandMacro", outside),
        Value::Null
    );

    client.change(&uri, 2, &text.replace("Initial", "Updated"));
    assert_eq!(
        client.request("some-lang/expandMacro", at.clone())["expansion"],
        "struct Updated {}"
    );
    client.change(&uri, 3, "fn main() -> void {}");
    assert_eq!(client.request("some-lang/expandMacro", at), Value::Null);
    assert_eq!(client.request("some-lang/expandMacro", doc), Value::Null);
    client.shutdown();
}
