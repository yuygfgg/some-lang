//! Generate companion files without granting permission to execute the program.

use super::{
    abi, assertion_bindings, assertion_files, failure, frontend, list, modules, resolve_requests,
    string, Sites,
};
use crate::diagnostic::{Diagnostic, ProofCode};
use crate::driver::CompiledProgram;
use crate::ids::{BodyId, Span};
use crate::source::display_name;
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

const HEADER: &str = "import SomeLang\n\nsome_lang assertions\n\nopen SomeLang SomeLang.Proof\n\n";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProofAction {
    Init,
    Add,
    List,
    Show,
}

struct Companion {
    path: PathBuf,
    sites: Sites,
    previous: Option<String>,
    span: Span,
}

impl Companion {
    fn read(path: PathBuf, sites: Sites, action: ProofAction) -> io::Result<Self> {
        let span = *sites
            .values()
            .flat_map(|markers| markers.values())
            .next()
            .unwrap();
        let previous = if action == ProofAction::Show {
            None
        } else {
            match fs::symlink_metadata(&path) {
                Ok(_) if action == ProofAction::Init => return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "proof file already exists. Use `some-lang proof add` to append missing theorems",
                )),
                Ok(meta) if action == ProofAction::Add && !meta.is_file() => {
                    return Err(io::Error::other("expected a regular proof file"));
                }
                Ok(_) => Some(fs::read_to_string(&path)?),
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => return Err(e),
            }
        };
        Ok(Self {
            path,
            sites,
            previous,
            span,
        })
    }

    fn render(
        &self,
        program: &CompiledProgram,
        entry: Option<BodyId>,
        action: ProofAction,
    ) -> Result<(String, String), String> {
        let existing = self.previous.as_deref().unwrap_or("");
        let fresh = existing.trim().is_empty();
        let source = if fresh { HEADER } else { existing };
        let imports = modules::require_imports(&program.sdk, source)?;
        let bindings = assertion_bindings(program, entry, &self.sites)?;
        let notes = list(bindings.locations.into_iter().map(|span| {
            let src = &program.sources;
            let original = src.original_span(span);
            let name = src.file_name(original.file).unwrap_or("main.lang");
            let filename = Path::new(name)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(name);
            let mut location = display_name(filename);
            if let Some(pos) = src.line_col(original.file, original.start) {
                location.push_str(&format!(":{}:{}", pos.display_line(), pos.display_column()));
            }
            abi::source_note(
                string(&location),
                string(src.span_text(span).unwrap_or("proof_assert")),
            )
        }));
        let state = abi::start_templates(
            string(&self.path.to_string_lossy()),
            string(source),
            string("SomeLangProof"),
            list(bindings.values.into_iter()),
            imports.paths,
        )
        .result()?;
        let state = resolve_requests(state, &self.path, Some(program), imports.sdk, None)?;
        let result = abi::templates(
            state,
            notes,
            (action == ProofAction::List).into(),
            matches!(action, ProofAction::Init | ProofAction::Add).into(),
        )
        .result()?;
        let notices = abi::template_notices(result.share()).text();
        let mut text = abi::template_text(result).text();
        if !text.is_empty() {
            if action != ProofAction::List {
                if fresh {
                    text.insert_str(0, HEADER);
                } else if existing.ends_with('\n') {
                    text.insert(0, '\n');
                } else {
                    text.insert_str(0, "\n\n");
                }
            }
            text.push('\n');
            if existing.contains("\r\n") {
                text = text.replace('\n', "\r\n");
            }
        }
        Ok((text, notices))
    }

    fn publish(&self, text: &str) -> io::Result<()> {
        if let Some(previous) = &self.previous {
            // A proof can change while Lean elaborates it. Append only to
            // the version inspected above and never replace the old bytes.
            let mut file = OpenOptions::new()
                .read(true)
                .append(true)
                .open(&self.path)?;
            file.lock()?;
            let mut current = String::new();
            file.read_to_string(&mut current)?;
            if current != *previous {
                return Err(io::Error::other("proof file changed during generation"));
            }
            file.write_all(text.as_bytes())
        } else {
            let mut file = fs::File::create_new(&self.path)?;
            file.write_all(text.as_bytes())
        }
    }
}

pub(crate) fn templates(
    program: &mut CompiledProgram,
    entry: Option<BodyId>,
    action: ProofAction,
    project: bool,
) -> Result<String, Vec<Diagnostic>> {
    let mut sites = assertion_files(program);
    let mut files = Vec::new();
    for (id, source) in program.source_modules() {
        if id != program.file && !(project && program.entry_modules.contains(&id)) {
            continue;
        }
        let path = source.with_extension("lean");
        let Some(markers) = sites.remove(&path) else {
            continue;
        };
        if program.sdk.bundled(source).is_some()
            && matches!(action, ProofAction::Init | ProofAction::Add)
        {
            return Err(failure(
                ProofCode::Input,
                "cannot modify a bundled SDK module",
                Span::empty(id, 0),
            ));
        }
        files.push(Companion::read(path.clone(), markers, action).map_err(|e| {
            failure(
                ProofCode::Input,
                format!("{}: {e}", path.display()),
                Span::empty(id, 0),
            )
        })?);
    }
    if files.is_empty() {
        return Ok(if action == ProofAction::Show {
            String::new()
        } else {
            "No proof assertions.\n".into()
        });
    }

    // Detect conflicts and prepare every module before writing any proof.
    let mut output = String::new();
    let mut edits = Vec::new();
    for file in &files {
        let root = &mut *program;
        let (text, notices) = frontend(move || file.render(root, entry, action))
            .map_err(|e| failure(ProofCode::Invalid, e, file.span))?;
        output.push_str(&notices);
        let path = display_name(&file.path.to_string_lossy());
        match action {
            ProofAction::List | ProofAction::Show => {
                if files.len() > 1 {
                    output.push_str(&format!("-- {path}\n"));
                }
                output.push_str(&text);
            }
            _ if text.is_empty() => {
                output.push_str(&format!("No missing declarations in {path}\n"))
            }
            _ => edits.push((file, text)),
        }
    }
    for (file, text) in edits {
        file.publish(&text).map_err(|e| {
            failure(
                ProofCode::Input,
                format!("{}: {e}", file.path.display()),
                file.span,
            )
        })?;
        let verb = if file.previous.is_some() {
            "Updated"
        } else {
            "Created"
        };
        output.push_str(&format!(
            "{verb} {}\n",
            display_name(&file.path.to_string_lossy())
        ));
    }
    Ok(output)
}
