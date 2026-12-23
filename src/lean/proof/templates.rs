//! Generate companion files without granting permission to execute the program.

use super::{
    abi, assertion_files, failure, list, resolve_requests, string, with_assertions, AssertionGraph,
    Requirements,
};
use crate::diagnostic::{Diagnostic, ProofCode};
use crate::driver::CompiledProgram;
use crate::ids::{BodyId, FileId, Span};
use crate::lean::foreign;
use crate::lean::modules::CertificateMode;
use crate::source::display_name;
use std::collections::{BTreeMap, BTreeSet};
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

enum Template {
    Assertions(FileId, Requirements),
    Foreign(PathBuf),
}

impl Template {
    fn extension(&self) -> &'static str {
        match self {
            Self::Assertions(..) => "lean",
            Self::Foreign(_) => "ffi.lean",
        }
    }
}

struct Companion {
    path: PathBuf,
    template: Template,
    previous: Option<String>,
    span: Span,
}

fn assertion_note(program: &CompiledProgram, span: Span) -> (String, String) {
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
    (
        location,
        src.span_text(span).unwrap_or("proof site").to_owned(),
    )
}

impl Companion {
    fn read(
        program: &CompiledProgram,
        path: PathBuf,
        template: Template,
        span: Span,
        action: ProofAction,
    ) -> io::Result<Self> {
        let previous = if action == ProofAction::Show {
            None
        } else if action == ProofAction::List {
            // Inspect the same SDK snapshot that verification uses.
            if program.sdk.has_file(&path)? {
                Some(program.sdk.text(&path)?.into_owned())
            } else {
                None
            }
        } else {
            match fs::symlink_metadata(&path) {
                Ok(_) if action == ProofAction::Init => return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "proof file already exists. Use `some-lang proof add` to append missing declarations",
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
            template,
            previous,
            span,
        })
    }

    fn render(
        &self,
        graph: &mut AssertionGraph<'_>,
        action: ProofAction,
    ) -> Result<(String, String), String> {
        let existing = self.previous.as_deref().unwrap_or("");
        let (mut text, notices) = match &self.template {
            Template::Assertions(file, sites) => {
                self.assertions(graph, *file, sites, existing, action)?
            }
            Template::Foreign(source) => foreign::render(graph.program, source, existing, action)?,
        };
        if action == ProofAction::Add && !text.is_empty() && !existing.is_empty() {
            if !existing.ends_with('\n') {
                text.insert(0, '\n');
            }
            if existing.contains("\r\n") {
                text = text.replace('\n', "\r\n");
            }
        }
        Ok((text, notices))
    }

    fn assertions(
        &self,
        graph: &mut AssertionGraph<'_>,
        file: FileId,
        sites: &Requirements,
        existing: &str,
        action: ProofAction,
    ) -> Result<(String, String), String> {
        let program = graph.program;
        let fresh = existing.trim().is_empty();
        let source = if fresh { HEADER } else { existing };
        let bindings = graph.bindings(file, sites)?;
        let report = if action == ProofAction::List {
            bindings.laws.report()
        } else {
            String::new()
        };
        if bindings.values.is_empty() {
            return Ok((report, String::new()));
        }
        let mut imports = bindings.imports(program, source)?;
        let values = list(bindings.values.into_iter());
        let certificate = if fresh {
            Default::default()
        } else {
            imports.certificate(source, &values, CertificateMode::ReadOnly)
        };
        let notes = list(bindings.locations.into_iter().map(|span| {
            let (location, source) = assertion_note(program, span);
            abi::source_note(string(&location), string(&source))
        }));
        let state = abi::start_templates(
            string(&self.path.to_string_lossy()),
            string(source),
            string("SomeLangProof"),
            values,
            list(imports.paths.into_iter()),
            string(&certificate.name),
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
                } else {
                    text.insert(0, '\n');
                }
            }
            text.push('\n');
        }
        Ok((report + &text, notices))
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

/// The CLI reads the requested source from disk. The SDK can also supply
/// a snapshot under that path. Refuse to edit a different revision.
fn check_sdk_source(program: &CompiledProgram, path: &Path) -> io::Result<()> {
    let Some(bundle) = program.sdk.bundled(path) else {
        return Ok(());
    };
    let local = fs::read_to_string(path)?;
    if bundle.text(path) != Some(local.as_str()) {
        return Err(io::Error::other(
            "source differs from the bundled SDK. Use `--std-root` to select the local SDK",
        ));
    }
    Ok(())
}

fn companions(
    program: &CompiledProgram,
    entry: Option<BodyId>,
    action: ProofAction,
    report: &mut String,
) -> Result<Vec<Companion>, Vec<Diagnostic>> {
    let mut sites = assertion_files(program, |_| true);
    let plan = &program.package_inputs.proofs;
    let mut declarations = BTreeMap::new();
    // A declaration can be unused in the selected program. Its shadow
    // belongs to the declaring module regardless of the executable graph.
    for (_, _, def) in program.foreign_functions() {
        declarations.entry(def.span.file).or_insert(def.span);
    }
    let mut files = Vec::new();
    let mut targets = BTreeSet::new();
    for (id, source) in program.source_modules() {
        let editable = id == program.file
            || (program.entry_modules.contains(&id)
                && !source.starts_with(&program.sdk.root)
                && program.sdk.bundled(source).is_none());
        // Opting in to a dependency's proofs never makes it editable.
        if !editable && action != ProofAction::List {
            continue;
        }
        let proof = source.with_extension("lean");
        let assertions = sites.remove(&id);
        let input_error = |e: io::Error| {
            failure(
                ProofCode::Input,
                format!("{}: {e}", source.display()),
                Span::empty(id, 0),
            )
        };
        if action == ProofAction::List && plan.target.is_some() {
            let required = plan.checks(id);
            let status = if required { "required" } else { "skipped" };
            // Importing or composing a law needs no companion of its own.
            // The consuming goal reports the definitions it actually uses.
            let module = program.proof_modules.get(&id);
            let obligations = assertions.as_ref().is_some_and(|s| !s.is_empty())
                || module.is_some_and(|m| !m.proofs.is_empty());
            if obligations || program.sdk.has_file(&proof).map_err(input_error)? {
                report.push_str(&format!(
                    "{status}  {}\n",
                    display_name(&proof.to_string_lossy())
                ));
            }
            if let Some(module) = super::modules::standard_module(&program.sdk, source)
                .map_err(|e| failure(ProofCode::Input, e, Span::empty(id, 0)))?
            {
                report.push_str(&format!("{status}  {module}\n"));
            }
            if !required {
                // Report source locations without elaborating the skipped file.
                // Selected FFI assumptions appear under the caller's proof.
                let mut markers: BTreeSet<_> = assertions
                    .iter()
                    .flat_map(|sites| sites.values())
                    .flat_map(|markers| markers.values().copied())
                    .collect();
                if let Some(module) = module {
                    markers.extend(module.proofs.iter().map(|d| d.span));
                }
                for span in markers {
                    let (location, source) = assertion_note(program, span);
                    report.push_str(&format!("{location}  skipped  {source}\n"));
                }
                continue;
            }
        }
        let mut foreign = declarations.remove(&id).filter(|_| editable);
        if action == ProofAction::List
            && id == program.file
            && entry.is_some()
            && foreign.is_none()
            && program
                .sdk
                .has_file(&source.with_extension("ffi.lean"))
                .map_err(input_error)?
        {
            foreign = Some(Span::empty(id, 0));
        }
        if assertions.is_none() && foreign.is_none() {
            continue;
        }
        // Imported paths are canonical. The source map keeps the spelling
        // of an explicit command-line argument for diagnostics.
        let local = if id == program.file {
            source.canonicalize().map_err(input_error)?
        } else {
            source.to_owned()
        };
        if matches!(action, ProofAction::Init | ProofAction::Add) {
            check_sdk_source(program, &local).map_err(input_error)?;
        }
        let mut add = |template: Template, span| {
            let path = source.with_extension(template.extension());
            // A source named a.ffi.lang can claim the same proof file as
            // the external declarations of a.lang. Detect it before writes.
            if !targets.insert(local.with_extension(template.extension())) {
                return Err(failure(
                    ProofCode::Input,
                    format!(
                        "multiple sources need the same proof file '{}'",
                        path.display()
                    ),
                    span,
                ));
            }
            let file = Companion::read(program, path.clone(), template, span, action)
                .map_err(|e| failure(ProofCode::Input, format!("{}: {e}", path.display()), span))?;
            files.push(file);
            Ok(())
        };
        if let Some(span) = foreign {
            add(Template::Foreign(source.to_owned()), span)?;
        }
        if let Some(markers) = assertions {
            let span = markers
                .values()
                .flat_map(|m| m.values())
                .next()
                .copied()
                .unwrap_or_else(|| super::roots::first_span(program, id));
            add(Template::Assertions(id, markers), span)?;
        }
    }
    Ok(files)
}

pub(crate) fn templates(
    program: &mut CompiledProgram,
    entry: Option<BodyId>,
    action: ProofAction,
) -> Result<String, Vec<Diagnostic>> {
    let mut output = String::new();
    let plan = &program.package_inputs.proofs;
    if let Some(target) = &plan.target {
        if action == ProofAction::List || (!plan.enabled && action != ProofAction::Show) {
            let status = if plan.enabled { "enabled" } else { "disabled" };
            output.push_str(&format!("entry  {target}  proof checking {status}\n"));
        }
    }
    let files = companions(program, entry, action, &mut output)?;
    if files.is_empty() {
        if action != ProofAction::Show && output.is_empty() {
            output.push_str("No proof assertions or external declarations.\n");
        }
        return Ok(output);
    }

    // Detect conflicts and prepare every module before writing any proof.
    let rendered = with_assertions(program, entry, |graph| {
        files
            .iter()
            .map(|file| {
                file.render(graph, action)
                    .map_err(|e| failure(ProofCode::Invalid, e, file.span))
            })
            .collect::<Result<Vec<_>, _>>()
    })?;
    let mut edits = Vec::new();
    for (file, (text, notices)) in files.iter().zip(rendered) {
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
