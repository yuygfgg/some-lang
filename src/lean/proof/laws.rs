//! Link proof-only names independently of runtime value and interface lookup.
//! A source law expands to an ordered conjunction of checked Lean definitions.
//! The caller supplies type and function witnesses after this substitution.

mod composition;

use super::modules::{self, LawExport, LawImports, LawLoader};
use crate::driver::CompiledProgram;
pub(super) use crate::driver::ProofSymbol as Symbol;
use crate::frontend::ast::{
    Import, LawCall, LawDef, LawParam, ProofDeclKind, ProofModule, ProofName,
};
use crate::ids::{BodyId, FileId, Span};
use composition::Template;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

/// An argument supplied by the caller can refer to a proof binder.
/// An argument fixed in a composition already has a module-qualified name.
pub(super) struct Operand {
    pub source: ProofName,
    pub resolved: Option<String>,
}

pub(super) struct Atom {
    pub module: String,
    pub full_name: String,
    pub args: Vec<Operand>,
    pub params: Vec<LawParam>,
}

#[derive(Default)]
pub(super) struct Laws {
    imports: LawImports,
    visible: BTreeMap<String, Template>,
    report: String,
}

#[derive(Clone)]
struct Leaf {
    module: String,
    name: String,
    full_name: String,
    signature: String,
    params: Vec<LawParam>,
}

type Key = (FileId, String);
type Exports = BTreeMap<(String, String), Arc<Leaf>>;

fn exports(records: Vec<LawExport>) -> Result<Exports, String> {
    let mut exports = Exports::new();
    for record in records {
        let params = record.parameters()?;
        let LawExport {
            module,
            name,
            full_name,
            params: signature,
            ..
        } = record;
        let key = (module.clone(), name.clone());
        let leaf = Arc::new(Leaf {
            module,
            name,
            full_name,
            signature,
            params,
        });
        if exports.insert(key, leaf.clone()).is_some() {
            return Err(format!("duplicate law '{}' in {}", leaf.name, leaf.module));
        }
    }
    Ok(exports)
}

fn located(program: &CompiledProgram, span: Span, message: String) -> String {
    let span = program.sources.original_span(span);
    let Some(path) = program.sources.file_name(span.file) else {
        return message;
    };
    let Some(at) = program.sources.line_col(span.file, span.start) else {
        return message;
    };
    format!(
        "{path}:{}:{}: {message}",
        at.display_line(),
        at.display_column()
    )
}

/// Only a source export or a direct law import can contribute a candidate.
/// Lean imports inside a law's implementation never leak into this lookup.
struct Candidates<'a> {
    location: Span,
    composite: Option<(FileId, &'a LawDef)>,
    lean: BTreeMap<(String, String), BTreeSet<FileId>>,
}

enum Definition<'a> {
    Lean(Arc<Leaf>),
    Source(FileId, &'a LawDef),
}

impl<'a> Candidates<'a> {
    fn resolve(
        self,
        program: &CompiledProgram,
        name: &str,
        exports: &Exports,
        resolved: &mut BTreeMap<String, Arc<Leaf>>,
    ) -> Result<Definition<'a>, String> {
        let mut matches = self
            .lean
            .iter()
            .filter_map(|(key, scopes)| exports.get(key).map(|leaf| (leaf, scopes)));
        match (self.composite, matches.next(), matches.next()) {
            (Some((owner, def)), None, _) => Ok(Definition::Source(owner, def)),
            (None, Some((leaf, scopes)), None) => {
                for &scope in scopes {
                    let mut bound = (**leaf).clone();
                    program.bind_law_params(scope, &mut bound.params)?;
                    let chosen = resolved
                        .entry(bound.full_name.clone())
                        .or_insert_with(|| Arc::new(bound.clone()));
                    if chosen.module != bound.module || chosen.params != bound.params {
                        return Err(format!(
                            "law '{}' resolves to different signatures through its imports",
                            bound.full_name
                        ));
                    }
                }
                Ok(Definition::Lean(resolved[&leaf.full_name].clone()))
            }
            (None, None, _) => Err(format!("unknown law '{name}'")),
            _ => Err(format!("ambiguous law '{name}'. Use a module alias")),
        }
    }
}

/// A reference in a composition resolves in its defining source module.
/// Follow only the matching ordinary import prefixes. This keeps unrelated
/// proof dependencies out of the Lean environment of a client.
struct Lookup<'a> {
    program: &'a CompiledProgram,
    loader: LawLoader<'a>,
    modules: BTreeMap<(FileId, String), String>,
}

fn suffix<'a>(name: &'a str, import: &Import) -> Option<&'a str> {
    match &import.alias {
        Some(prefix) => name.strip_prefix(prefix)?.strip_prefix("::"),
        None => Some(name),
    }
}

impl<'a> Lookup<'a> {
    fn include(&mut self, file: FileId, import: &Import) -> Result<String, String> {
        let key = (file, import.path.clone());
        if let Some(name) = self.modules.get(&key) {
            return Ok(name.clone());
        }
        let path = self
            .program
            .sources
            .file_name(file)
            .ok_or("unknown law import owner")?;
        let name = self
            .loader
            .include(Path::new(path), &import.path)
            .map_err(|e| {
                located(
                    self.program,
                    import.span,
                    format!("cannot import law module '{}': {e}", import.path),
                )
            })?;
        self.modules.insert(key, name.clone());
        Ok(name)
    }

    fn find(&mut self, root: FileId, reference: &ProofName) -> Result<Candidates<'a>, String> {
        let mut out = Candidates {
            location: reference.span,
            composite: None,
            lean: BTreeMap::new(),
        };
        let mut pending = vec![(root, reference.name.as_str())];
        let mut seen = BTreeSet::new();
        while let Some((file, name)) = pending.pop() {
            if !seen.insert((file, name)) {
                continue;
            }
            let Some(module) = self.program.proof_modules.get(&file) else {
                continue;
            };
            let local = file == root;
            for def in &module.laws {
                if (local || def.exported)
                    && def.name.name == name
                    && out.composite.replace((file, def)).is_some()
                {
                    return Err(located(
                        self.program,
                        reference.span,
                        format!("ambiguous law '{}'", reference.name),
                    ));
                }
            }
            for import in &module.law_imports {
                if local || import.exported {
                    if let Some(short) = suffix(name, import).filter(|s| !s.contains("::")) {
                        out.lean
                            .entry((self.include(file, import)?, short.to_owned()))
                            .or_default()
                            .insert(file);
                    }
                }
            }
            for (import, target) in &module.imports {
                if local || import.exported {
                    if let Some(short) = suffix(name, import) {
                        pending.push((*target, short));
                    }
                }
            }
        }
        Ok(out)
    }
}

fn references(module: &ProofModule) -> Vec<&ProofName> {
    let mut names: Vec<_> = module.laws.iter().map(|d| &d.name).collect();
    for declaration in &module.proofs {
        match &declaration.kind {
            ProofDeclKind::Law(call) => names.push(&call.law),
            ProofDeclKind::Block(block) => names.extend(block.given.iter().map(|c| &c.law)),
        }
    }
    names
}

impl Laws {
    pub fn load(program: &CompiledProgram, file: FileId) -> Result<Self, String> {
        let Some(module) = program.proof_modules.get(&file) else {
            return Ok(Self::default());
        };
        let mut pending: Vec<_> = references(module)
            .into_iter()
            .map(|name| (file, name))
            .collect();
        if pending.is_empty() && module.law_imports.is_empty() {
            return Ok(Self::default());
        }

        let mut lookup = Lookup {
            program,
            loader: LawLoader::new(program),
            modules: BTreeMap::new(),
        };
        for import in &module.law_imports {
            lookup.include(file, import)?;
        }
        let mut links = BTreeMap::new();
        while let Some((owner, reference)) = pending.pop() {
            let key = (owner, reference.name.clone());
            if links.contains_key(&key) {
                continue;
            }
            let candidates = lookup.find(owner, reference)?;
            if let Some((source, def)) = candidates.composite {
                pending.extend(def.members.iter().map(|call| (source, &call.law)));
            }
            links.insert(key, candidates);
        }
        let (imports, metadata) = lookup.loader.finish()?;
        let exports = exports(metadata)?;
        let mut resolved = BTreeMap::new();
        let mut definitions = BTreeMap::new();
        for (key, candidates) in links {
            let location = candidates.location;
            let target = candidates
                .resolve(program, &key.1, &exports, &mut resolved)
                .map_err(|e| located(program, location, e))?;
            definitions.insert(key, target);
        }
        let mut report = String::new();
        let mut reported = BTreeMap::<String, BTreeSet<String>>::new();
        let mut exported = |name: &str, leaf: &Leaf, path: &str| {
            if reported
                .entry(name.to_owned())
                .or_default()
                .insert(leaf.full_name.clone())
            {
                report.push_str(&format!(
                    "law  {name}({})  from {path} ({})\n",
                    leaf.signature, leaf.full_name
                ));
            }
        };
        for import in &module.law_imports {
            let module_name = &lookup.modules[&(file, import.path.clone())];
            for leaf in exports.values().filter(|l| &l.module == module_name) {
                let name = match &import.alias {
                    Some(alias) => format!("{alias}::{}", leaf.name),
                    None => leaf.name.clone(),
                };
                exported(&name, leaf, &import.path);
            }
        }
        for ((owner, name), target) in &definitions {
            if *owner == file {
                if let Definition::Lean(leaf) = target {
                    exported(name, leaf, &leaf.module);
                }
            }
        }
        let visible = composition::compile(program, file, definitions)?;
        for (name, template) in &visible {
            if !reported.contains_key(name) {
                report.push_str(&template.description(name));
            }
        }
        Ok(Self {
            imports,
            visible,
            report,
        })
    }

    pub fn report(&self) -> String {
        self.report.clone()
    }

    pub fn expand(&self, call: &LawCall) -> Result<Vec<Atom>, String> {
        self.visible
            .get(&call.law.name)
            .ok_or_else(|| format!("unknown law '{}'", call.law.name))?
            .apply(call)
    }

    pub fn imports<'a>(
        &self,
        program: &'a CompiledProgram,
        bodies: &BTreeSet<BodyId>,
        source: &str,
    ) -> Result<modules::Imports<'a>, String> {
        modules::assertion_imports(program, bodies, source, &self.imports)
    }
}

#[cfg(test)]
mod tests;
