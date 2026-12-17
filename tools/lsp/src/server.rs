//! Serialize compiler jobs, coalesce edits, and answer requests only from the
//! latest revision. The protocol loop stays responsive during ownership checks.

use std::{
    collections::BTreeMap,
    error::Error,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use crossbeam_channel::{after, bounded, never, select, Receiver};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::{
    DidChangeTextDocumentParams, DidChangeWatchedFilesParams, DidOpenTextDocumentParams,
    FileChangeType, Position, PublishDiagnosticsParams, Url,
};
use serde_json::{json, Value};
use some_lang::driver::editor::{normalize_path, transformation_syntax, MetaMode};

use crate::features::{Diagnostics, Snapshot};

enum State {
    Pending(Instant),
    Checking,
    Headers(Box<Snapshot>),
    Ready(Box<Snapshot>),
    Failed,
}

impl State {
    fn busy(&self) -> bool {
        matches!(self, Self::Checking | Self::Headers(_) | Self::Pending(_))
    }

    /// A direct reference to a transformation body needs only the headers
    /// of imported modules. Other requests wait for the checked revision.
    fn resolves_header(&self, request: &Request) -> bool {
        let (Self::Headers(snapshot) | Self::Ready(snapshot)) = self else {
            return false;
        };
        if !matches!(
            request.method.as_str(),
            "textDocument/definition" | "textDocument/implementation" | "textDocument/hover"
        ) {
            return false;
        }
        serde_json::from_value(request.params["position"].clone())
            .is_ok_and(|position| snapshot.resolves_header(position))
    }
}

struct Document {
    uri: Url,
    version: i32,
    text: String,
    state: State,
    waiting: Vec<Request>,
}

struct Server {
    connection: Connection,
    std_root: PathBuf,
    meta: MetaMode,
    documents: BTreeMap<PathBuf, Document>,
    published: BTreeMap<Url, PublishDiagnosticsParams>,
}

type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub fn run(connection: Connection, std_root: PathBuf, meta: MetaMode) -> Result<()> {
    let mut server = Server {
        connection,
        std_root,
        meta,
        documents: BTreeMap::new(),
        published: BTreeMap::new(),
    };
    let idle = never();
    let mut worker = None;
    loop {
        let timer = if worker.is_some() {
            never()
        } else if let Some((path, deadline)) = server.next_job() {
            if deadline <= Instant::now() {
                worker = Some(server.start(path)?);
                continue;
            }
            after(deadline.saturating_duration_since(Instant::now()))
        } else {
            never()
        };
        select! {
            recv(timer) -> _ => continue,
            recv(worker.as_ref().unwrap_or(&idle)) -> result => {
                let (path, snapshot) = result?;
                if !snapshot.busy() {
                    worker = None;
                }
                server.finish(&path, snapshot)?;
            }
            recv(server.connection.receiver) -> message => match message? {
                Message::Request(request) => {
                    if request.method == "shutdown" {
                        return shutdown(server.connection, request);
                    }
                    server.request(request)?;
                }
                Message::Notification(event) => {
                    if event.method == "exit" { return Err("exit before shutdown".into()) }
                    server.notify(event)?;
                }
                Message::Response(_) => {}
            }
        }
    }
}

// A save notification can still be in flight when VS Code restarts the client.
fn shutdown(connection: Connection, request: Request) -> Result<()> {
    connection
        .sender
        .send(Response::new_ok(request.id, Value::Null).into())?;
    for message in connection.receiver {
        match message {
            Message::Notification(event) if event.method == "exit" => return Ok(()),
            Message::Request(r) => connection.sender.send(
                Response::new_err(
                    r.id,
                    ErrorCode::InvalidRequest as i32,
                    "Server is shutting down".into(),
                )
                .into(),
            )?,
            _ => {}
        }
    }
    Err("connection closed before exit".into())
}

fn document_path(params: &Value) -> Option<PathBuf> {
    let uri = Url::parse(params["textDocument"]["uri"].as_str()?).ok()?;
    Some(normalize_path(&uri.to_file_path().ok()?))
}

impl Server {
    fn next_job(&self) -> Option<(PathBuf, Instant)> {
        self.documents
            .iter()
            .filter_map(|(path, doc)| {
                let State::Pending(when) = doc.state else {
                    return None;
                };
                Some((path, when, doc.waiting.is_empty()))
            })
            .min_by_key(|(_, when, idle)| (*idle, *when))
            .map(|(path, when, _)| (path.clone(), when))
    }

    fn start(&mut self, path: PathBuf) -> Result<Receiver<(PathBuf, State)>> {
        let (tx, rx) = bounded(1);
        self.documents.get_mut(&path).unwrap().state = State::Checking;
        let mut buffers = BTreeMap::new();
        let mut uris = BTreeMap::new();
        for (key, doc) in &self.documents {
            buffers.insert(key.clone(), doc.text.clone());
            uris.insert(key.clone(), doc.uri.clone());
        }
        let root = self.std_root.clone();
        let meta = self.meta;
        std::thread::Builder::new()
            .name("some-lang checker".into())
            .stack_size(32 * 1024 * 1024)
            .spawn(move || {
                let result = std::panic::catch_unwind(|| {
                    if meta != MetaMode::Off {
                        if let Some(syntax) = transformation_syntax(&path, &buffers, &root) {
                            let snapshot = Snapshot::new(syntax, uris.clone());
                            let _ = tx.send((path.clone(), State::Headers(Box::new(snapshot))));
                        }
                    }
                    Snapshot::check(&path, &buffers, &root, uris, meta)
                });
                let state = match result {
                    Ok(snapshot) => State::Ready(Box::new(snapshot)),
                    Err(_) => State::Failed,
                };
                let _ = tx.send((path, state));
            })?;
        Ok(rx)
    }

    fn finish(&mut self, path: &Path, snapshot: State) -> Result<()> {
        // An edit, a close, or a dependency change invalidates an in-flight job.
        let Some(doc) = self.documents.get_mut(path) else {
            return Ok(());
        };
        if !matches!(doc.state, State::Checking | State::Headers(_)) {
            return Ok(());
        }
        let complete = !snapshot.busy();
        doc.state = snapshot;
        self.flush_requests()?;
        if complete {
            self.publish()?;
        }
        Ok(())
    }

    fn flush_requests(&mut self) -> Result<()> {
        let mut ready = Vec::new();
        for (path, doc) in &mut self.documents {
            if !matches!(doc.state, State::Checking | State::Pending(_)) && !doc.waiting.is_empty()
            {
                ready.push((path.clone(), std::mem::take(&mut doc.waiting)));
            }
        }
        for (path, requests) in ready {
            for request in requests {
                self.dispatch(&path, request)?;
            }
        }
        Ok(())
    }

    fn request(&mut self, request: Request) -> Result<()> {
        if let Some(path) =
            document_path(&request.params).filter(|p| self.documents.contains_key(p))
        {
            return self.dispatch(&path, request);
        }
        let response = if request.params.get("textDocument").is_some() {
            Response::new_ok(request.id, Value::Null)
        } else {
            Response::new_err(request.id, ErrorCode::MethodNotFound as i32, request.method)
        };
        self.connection.sender.send(response.into())?;
        Ok(())
    }

    fn dispatch(&mut self, path: &Path, request: Request) -> Result<()> {
        let state = &self.documents[path].state;
        // An importer can supply implementations for an interface in this file.
        let waiting_for_importers = request.method == "textDocument/implementation"
            && self.documents.values().any(|doc| doc.state.busy());
        if (state.busy() || waiting_for_importers) && !state.resolves_header(&request) {
            let doc = self.documents.get_mut(path).expect("open document");
            if let State::Pending(deadline) = &mut doc.state {
                *deadline = Instant::now();
            }
            doc.waiting.push(request);
        } else {
            self.connection
                .sender
                .send(self.answer(state, request).into())?;
        }
        Ok(())
    }

    fn notify(&mut self, event: Notification) -> Result<()> {
        match event.method.as_str() {
            "workspace/didChangeWatchedFiles" => {
                let Ok(events) =
                    serde_json::from_value::<DidChangeWatchedFilesParams>(event.params)
                else {
                    return Ok(());
                };
                for event in events.changes {
                    let Ok(path) = event.uri.to_file_path() else {
                        continue;
                    };
                    let path = normalize_path(&path);
                    // An open buffer is authoritative. Its save can also produce
                    // a file-system notification for the exact same revision.
                    if !self.documents.contains_key(&path) {
                        self.invalidate(
                            &path,
                            Instant::now(),
                            event.typ == FileChangeType::CREATED,
                        );
                    }
                }
                return Ok(());
            }
            "$/cancelRequest" => {
                for doc in self.documents.values_mut() {
                    if let Some(i) = doc
                        .waiting
                        .iter()
                        .position(|r| json!(r.id) == event.params["id"])
                    {
                        let id = doc.waiting.remove(i).id;
                        self.connection.sender.send(
                            Response::new_err(
                                id,
                                ErrorCode::RequestCanceled as i32,
                                "Cancelled".into(),
                            )
                            .into(),
                        )?;
                        break;
                    }
                }
                return Ok(());
            }
            _ => {}
        }
        let Some(path) = document_path(&event.params) else {
            return Ok(());
        };
        let mut deadline = Instant::now();
        match event.method.as_str() {
            "textDocument/didOpen" => {
                let Ok(open) = serde_json::from_value::<DidOpenTextDocumentParams>(event.params)
                else {
                    return Ok(());
                };
                let item = open.text_document;
                self.documents.insert(
                    path.clone(),
                    Document {
                        uri: item.uri,
                        version: item.version,
                        text: item.text,
                        state: State::Pending(deadline),
                        waiting: Vec::new(),
                    },
                );
            }
            "textDocument/didChange" => {
                let Ok(mut change) =
                    serde_json::from_value::<DidChangeTextDocumentParams>(event.params)
                else {
                    return Ok(());
                };
                let Some(doc) = self.documents.get_mut(&path) else {
                    return Ok(());
                };
                let Some(update) = change.content_changes.pop() else {
                    return Ok(());
                };
                if update.range.is_some() || change.text_document.version <= doc.version {
                    return Ok(());
                }
                doc.version = change.text_document.version;
                doc.text = update.text;
                deadline += Duration::from_millis(100);
            }
            "textDocument/didSave" => {
                // Flush a pending edit without running an expansion twice.
                if let Some(Document {
                    state: State::Pending(when),
                    ..
                }) = self.documents.get_mut(&path)
                {
                    *when = Instant::now();
                }
                return Ok(());
            }
            "textDocument/didClose" => {
                if let Some(closed) = self.documents.remove(&path) {
                    for request in closed.waiting {
                        self.connection
                            .sender
                            .send(Response::new_ok(request.id, Value::Null).into())?;
                    }
                }
            }
            _ => return Ok(()),
        }
        self.invalidate(&path, deadline, event.method == "textDocument/didOpen");
        if event.method == "textDocument/didClose" {
            self.flush_requests()?;
            self.publish()?;
        }
        Ok(())
    }

    fn invalidate(&mut self, path: &Path, deadline: Instant, created: bool) {
        let manifest = path.ends_with("some.toml");
        for (key, doc) in &mut self.documents {
            let depends = match &doc.state {
                State::Ready(snapshot) => {
                    // A newly available module may have failed to load earlier.
                    (created && !snapshot.diagnostics.is_empty())
                        || snapshot
                            .sources
                            .iter_files()
                            .any(|(_, file)| Path::new(file.name()) == path)
                }
                // A running check has not reported its dependency graph yet.
                State::Checking | State::Headers(_) | State::Failed => true,
                State::Pending(_) => false,
            };
            if key == path || manifest || depends {
                doc.state = State::Pending(if doc.waiting.is_empty() {
                    deadline
                } else {
                    Instant::now()
                });
            }
        }
    }

    /// Several entry points can report the same error in a shared dependency.
    /// LSP replaces a file's complete list on each publication.
    fn publish(&mut self) -> Result<()> {
        let mut current = Diagnostics::new();
        let mut versions = BTreeMap::new();
        for doc in self.documents.values() {
            versions.insert(doc.uri.clone(), doc.version);
            match &doc.state {
                State::Ready(snapshot) => {
                    current.entry(doc.uri.clone()).or_default();
                    for (uri, errors) in &snapshot.diagnostics {
                        let list = current.entry(uri.clone()).or_default();
                        for error in errors {
                            if !list.contains(error) {
                                list.push(error.clone());
                            }
                        }
                    }
                }
                State::Failed => current.entry(doc.uri.clone()).or_default().push(
                    lsp_types::Diagnostic::new_simple(
                        lsp_types::Range::default(),
                        "The compiler failed to check this revision.".into(),
                    ),
                ),
                _ => {}
            }
        }
        for uri in self.published.keys() {
            if !versions.contains_key(uri) {
                current.entry(uri.clone()).or_default();
            }
        }
        for (uri, errors) in current {
            let version = versions.get(&uri).copied();
            let params = PublishDiagnosticsParams::new(uri.clone(), errors, version);
            if self.published.get(&uri) != Some(&params) {
                let event = Notification::new("textDocument/publishDiagnostics".into(), &params);
                self.connection.sender.send(event.into())?;
            }
            if version.is_none() && params.diagnostics.is_empty() {
                self.published.remove(&uri);
            } else {
                self.published.insert(uri, params);
            }
        }
        Ok(())
    }

    fn answer(&self, state: &State, request: Request) -> Response {
        let (State::Ready(snapshot) | State::Headers(snapshot)) = state else {
            return Response::new_err(
                request.id,
                ErrorCode::InternalError as i32,
                "Compiler check failed".into(),
            );
        };
        let position = || serde_json::from_value::<Position>(request.params["position"].clone());
        let result = match request.method.as_str() {
            "textDocument/semanticTokens/full" => Ok(json!(snapshot.semantic_tokens())),
            "textDocument/documentSymbol" => Ok(json!(snapshot.outline())),
            "textDocument/inlayHint" => serde_json::from_value(request.params["range"].clone())
                .map(|range| json!(snapshot.inlay_hints(range))),
            "textDocument/completion" => position().map(|p| json!(snapshot.completions(p))),
            "textDocument/signatureHelp" => position().map(|p| json!(snapshot.signature_help(p))),
            "textDocument/hover" => position().map(|p| json!(snapshot.hover(p))),
            "textDocument/definition" => position().map(|p| json!(snapshot.definition(p))),
            "some-lang/expandMacro" => serde_json::from_value::<Option<Position>>(
                request.params["position"].clone(),
            )
            .map(|position| match snapshot.expansion(position) {
                Some(result) => json!({
                    "name": result.name,
                    "range": result.range,
                    "expansion": result.text,
                }),
                None => Value::Null,
            }),
            "textDocument/implementation" => position().map(|p| {
                let snapshots = self.documents.values().filter_map(|doc| match &doc.state {
                    State::Ready(snapshot) => Some(snapshot.as_ref()),
                    _ => None,
                });
                json!(snapshot.implementations(p, snapshots))
            }),
            _ => {
                return Response::new_err(
                    request.id,
                    ErrorCode::MethodNotFound as i32,
                    request.method,
                )
            }
        };
        match result {
            Ok(value) => Response::new_ok(request.id, value),
            Err(error) => Response::new_err(
                request.id,
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            ),
        }
    }
}
