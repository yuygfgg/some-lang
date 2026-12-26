//! Resolve editor queries against the compiler's import graph and original names.
//! Keep each declaration once, even when several modules re-export it.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};

use some_lang::{
    driver::editor::{Report, ENTRY},
    frontend::{
        ast::{ItemKind, Operator},
        token::{Keyword, Token, TokenKind},
    },
    ids::{FileId, Span},
    source::SourceMap,
    types::prelude,
};

use crate::symbols::{self, Kind, References, Symbol};

mod proofs;

#[derive(Clone, Default)]
struct Module {
    names: BTreeMap<String, Vec<Symbol>>,
    aliases: BTreeMap<String, FileId>,
    // A public signature can use an alias that callers cannot name.
    private_aliases: BTreeMap<String, FileId>,
    // This module, then the modules whose exports it exposes without an alias.
    visible: Vec<FileId>,
}

impl Module {
    fn add(&mut self, symbol: Symbol) {
        self.names
            .entry(symbol.name.clone())
            .or_default()
            .push(symbol);
    }

    fn matching(&self, name: Option<&str>) -> impl Iterator<Item = &Symbol> {
        let range = match name {
            Some(name) => self.names.range::<str, _>((
                std::ops::Bound::Included(name),
                std::ops::Bound::Included(name),
            )),
            None => self.names.range::<str, _>(..),
        };
        range.flat_map(|(_, symbols)| symbols)
    }
}

/// Compiler signatures are authoritative. Use the matching declaration in
/// the selected SDK for its position, even if comments or line endings differ.
fn builtins(report: &Report) -> Module {
    static SIGNATURES: OnceLock<Module> = OnceLock::new();
    let mut module = SIGNATURES
        .get_or_init(|| {
            let mut module = Module::default();
            let mut sources = SourceMap::new();
            let id = sources.add_file("builtins", prelude::SOURCE).unwrap();
            for mut symbol in
                symbols::builtin_headers(prelude::source_declarations(), sources.file(id).unwrap())
            {
                symbol.module = FileId::INVALID;
                symbol.span = Span::synthetic();
                symbol.name_span = Span::synthetic();
                module.add(symbol);
            }
            module
        })
        .clone();
    for &id in &report.builtins {
        let source = report.sources.file(id).expect("indexed interface");
        for declaration in symbols::builtin_headers(&report.parsed[&id], source) {
            let Some(candidates) = module.names.get_mut(&declaration.name) else {
                continue;
            };
            if let Some(builtin) = candidates
                .iter_mut()
                .find(|s| s.kind == declaration.kind && s.owner == declaration.owner)
            {
                builtin.name_span = declaration.name_span;
                builtin.span = declaration.span;
            }
        }
    }
    module
}

pub struct Index {
    // Module identity follows the compiler's final snapshots. Cursor positions
    // and declaration locations always refer to the original files.
    entry: FileId,
    modules: BTreeMap<FileId, Module>,
    builtins: Module,
    /// Symbols remain bound to their prelude interfaces even if a local name shadows one.
    operators: BTreeMap<Operator, (FileId, String)>,
    pub references: References,
    call_receivers: BTreeMap<Span, (FileId, String)>,
    imports: Vec<(Span, FileId)>,
    pub proofs: proofs::Scopes,
}

impl Index {
    pub fn new(report: &Report) -> Self {
        let mut modules = BTreeMap::new();
        let mut references = References::default();
        let mut operators = BTreeMap::new();
        for &id in &report.prelude {
            for item in &report.parsed[&id].items {
                if let ItemKind::Interface(op) = &item.kind {
                    let f = &op.function;
                    if let Some(key) = f.selector.as_ref().and_then(|s| s.operator) {
                        operators.insert(key, (id, f.name.clone()));
                    }
                }
            }
        }
        for (&id, file) in &report.parsed {
            if id != report.entry && report.builtins.contains(&id) {
                continue;
            }
            let mut module = Module::default();
            let source = report.sources.file(id).expect("parsed module");
            let mut declarations = if id == report.entry {
                let (symbols, sites) = symbols::collect(file, source, report.program.as_ref());
                references = sites;
                if id != ENTRY {
                    references.map_to_source(&report.sources);
                }
                symbols
            } else {
                symbols::exports(file, source)
            };
            for (i, import) in file.imports.iter().enumerate() {
                let (Some(alias), Some(name_span)) = (&import.alias, import.alias_span) else {
                    continue;
                };
                if alias.starts_with('<') {
                    continue;
                }
                let target = report
                    .imports
                    .get(&id)
                    .and_then(|edges| edges.get(i))
                    .filter(|t| t.is_valid());
                if id != report.entry && !import.exported {
                    if let Some(target) = target {
                        module.private_aliases.insert(alias.clone(), *target);
                    }
                    continue;
                }
                if let Some(target) = target {
                    module.aliases.insert(alias.clone(), *target);
                }
                let mut symbol = Symbol::new(
                    Kind::Namespace,
                    alias,
                    name_span,
                    import.span,
                    format!("import {} as {alias};", import.path),
                );
                symbol.exported = import.exported;
                declarations.push(symbol);
            }
            for symbol in declarations {
                if let Some(symbol) = symbol.in_source(&report.sources) {
                    module.add(symbol);
                }
            }
            module.law_exports(report, &file.proofs.law_imports, id == report.entry);
            module.visible = visible_modules(id, report);
            modules.insert(id, module);
        }
        // A generated import contributes names to the scope, but its
        // transformation header is a reference to the transformation itself.
        let mut imports: Vec<_> = report
            .parsed
            .get(&report.entry)
            .into_iter()
            .flat_map(|file| &file.imports)
            .zip(report.imports.get(&report.entry).into_iter().flatten())
            .filter_map(|(import, &target)| {
                if !target.is_valid() {
                    return None;
                }
                let span = report.sources.original_range(import.span);
                let token = report
                    .tokens
                    .binary_search_by_key(&span.start, |t| t.span.start)
                    .ok()?;
                (report.tokens[token].kind == TokenKind::Keyword(Keyword::Import))
                    .then_some((span, target))
            })
            .collect();
        // Transformations may append or reorder declarations and imports.
        imports.sort_by_key(|(span, _)| span.end);
        let mut index = Self {
            entry: report.entry,
            builtins: builtins(report),
            operators,
            modules,
            references,
            call_receivers: BTreeMap::new(),
            imports,
            proofs: proofs::Scopes::new(report),
        };
        // Calls are in postorder. Each selector can use the preceding result
        // without tracing the chain again, even in an unfinished expression.
        for call in &index.references.calls {
            let Some((end, callee)) = call.receiver(&report.tokens) else {
                continue;
            };
            if let Some((module, name)) = index.call_result(&report.tokens, callee) {
                index.call_receivers.insert(end, (module, name.to_owned()));
            }
        }
        index
    }

    pub fn import_at(&self, offset: u32) -> Option<FileId> {
        let index = self.imports.partition_point(|(span, _)| span.end <= offset);
        let (span, file) = self.imports.get(index)?;
        (span.start <= offset).then_some(*file)
    }

    pub fn declarations(&self) -> impl Iterator<Item = &Symbol> {
        self.modules
            .get(&self.entry)
            .into_iter()
            .flat_map(|module| module.matching(None))
            .filter(|s| s.module == self.entry)
    }

    fn visible(&self, root: FileId) -> impl Iterator<Item = &Module> {
        self.modules
            .get(&root)
            .into_iter()
            .flat_map(|m| &m.visible)
            .filter_map(|id| self.modules.get(id))
            .chain((root == self.entry || !root.is_valid()).then_some(&self.builtins))
    }

    /// The parser owns the final span. For example, the equality in
    /// `None::<T>==x` straddles the lexer's `>=` and `=` tokens.
    pub fn operator_at(&self, byte: u32) -> Option<(&Symbol, Span)> {
        let upper = Span::new(ENTRY, byte, u32::MAX);
        let (&span, op) = self.references.operators.range(..=upper).next_back()?;
        if byte > span.end {
            return None;
        }
        let (module, name) = self.operators.get(op)?;
        let symbol = self
            .modules
            .get(module)?
            .matching(Some(name))
            .find(|s| s.kind == Kind::Interface)?;
        Some((symbol, span))
    }

    pub fn resolve(&self, tokens: &[Token], index: usize) -> Option<&Symbol> {
        let token = tokens.get(index)?;
        let TokenKind::Ident(name) = &token.kind else {
            return None;
        };
        if self.proofs.keyword(tokens, index) {
            return None;
        }
        if let Some(declaration) = self
            .modules
            .get(&self.entry)?
            .names
            .get(name)
            .and_then(|same| same.iter().find(|s| s.name_span == token.span))
        {
            return Some(declaration);
        }
        if self.import_at(token.span.start).is_some() {
            return None;
        }
        if let Some(owner) = self.references.record_fields.get(&token.span) {
            let i = tokens.partition_point(|t| t.span.start < owner.start);
            if tokens.get(i)?.span != *owner {
                return None;
            }
            let ty = self.resolve(tokens, i)?;
            return self
                .visible(ty.module)
                .flat_map(|module| module.matching(Some(name)))
                .find(|s| s.kind == Kind::Property && s.owner.as_ref() == Some(&ty.name));
        }
        self.candidates(&tokens[..index], token.span.start, Some(name))
            .into_iter()
            .next()
    }

    /// The transformation wrapper imports the module's dependencies. It
    /// cannot capture declarations or local bindings in the target program.
    pub fn transformer(&self, tokens: &[Token], name: Span) -> Option<&Symbol> {
        let index = tokens.partition_point(|t| t.span.start < name.start);
        let token = tokens.get(index)?;
        let TokenKind::Ident(text) = &token.kind else {
            return None;
        };
        if token.span != name {
            return None;
        }
        let mut candidates = self
            .candidates(&tokens[..index], name.start, Some(text))
            .into_iter()
            .filter(|s| {
                s.module != self.entry
                    && s.exported
                    && matches!(s.kind, Kind::Function | Kind::Interface)
            });
        let symbol = candidates.next()?;
        candidates.next().is_none().then_some(symbol)
    }

    fn alias(&self, root: FileId, name: &str) -> Option<FileId> {
        self.visible(root)
            .find_map(|m| m.aliases.get(name))
            .copied()
    }

    /// Share shadowing, namespace and member rules between completion and lookup.
    pub fn candidates(&self, before: &[Token], at: u32, name: Option<&str>) -> Vec<&Symbol> {
        if before.last().is_some_and(|t| t.kind == TokenKind::Hash) {
            return self.marker_candidates(at, name);
        }
        let proof = self.proofs.contains(at);
        let end = qualifier_start(before);
        let mut root = self.entry;
        let mut names = Vec::new();
        let mut qualifiers = before[end..].iter().step_by(2).peekable();
        while let Some(segment) = qualifiers.next() {
            let TokenKind::Ident(qualifier) = &segment.kind else {
                unreachable!()
            };
            let target = self.alias(root, qualifier);
            // A law import and an ordinary import can use the same alias.
            if qualifiers.peek().is_none() && (proof || target.is_none()) {
                names.extend(
                    self.visible(root)
                        .flat_map(|module| module.matching(name))
                        .filter(|s| {
                            s.owner.as_ref() == Some(qualifier)
                                && match s.kind {
                                    Kind::EnumMember => target.is_none(),
                                    Kind::Law => proof,
                                    _ => false,
                                }
                        }),
                );
            }
            let Some(target) = target else { return names };
            root = target;
        }
        if end > 0 && before[end - 1].kind == TokenKind::Dot {
            return self.members(root, &before[..end - 1], name);
        }
        names.extend(
            self.visible(root)
                .flat_map(|module| module.matching(name))
                .filter(|s| {
                    s.kind != Kind::Method
                        && (proof || !matches!(s.kind, Kind::Law | Kind::LawNamespace))
                        && s.owner.is_none()
                        && s.scope
                            .is_none_or(|scope| scope.start <= at && at < scope.end)
                }),
        );
        names.sort_by_key(|s| {
            std::cmp::Reverse((
                s.scope.map(|scope| scope.start),
                matches!(s.kind, Kind::Law | Kind::LawNamespace),
            ))
        });
        names
    }

    fn members(&self, root: FileId, before: &[Token], name: Option<&str>) -> Vec<&Symbol> {
        let receiver = self.receiver(before);
        let accepts = |symbol: &Symbol| {
            symbol.owner.as_deref().is_none_or(|owner| match receiver {
                Some((_, ty)) => owner == ty,
                None => !owner.starts_with('<'),
            })
        };
        let mut members = Vec::new();
        // A field belongs to the receiver's type, even through an import alias.
        // Selectors instead come from the namespace after the dot.
        // An unknown receiver can use general suggestions. A definition
        // request must not jump to an unrelated field with the same name.
        if root == self.entry && (receiver.is_some() || name.is_none()) {
            let source = receiver.map_or(self.entry, |(file, _)| file);
            members.extend(
                self.visible(source)
                    .flat_map(|module| module.matching(name))
                    .filter(|s| s.kind == Kind::Property && accepts(s)),
            );
        }
        members.extend(
            self.visible(root)
                .flat_map(|module| module.matching(name))
                .filter(|s| match s.kind {
                    Kind::Namespace => root == self.entry,
                    Kind::Method => accepts(s),
                    _ => false,
                }),
        );
        members
    }

    fn call_result(&self, tokens: &[Token], callee: usize) -> Option<(FileId, &str)> {
        let symbol = self.resolve(tokens, callee)?;
        if symbol.returns_receiver {
            let dot = qualifier_start(&tokens[..callee]).checked_sub(1)?;
            return self.receiver(&tokens[..dot]);
        }
        match symbol.kind {
            Kind::Function | Kind::Method | Kind::Interface => self.symbol_type(symbol),
            _ => None,
        }
    }

    fn receiver(&self, before: &[Token]) -> Option<(FileId, &str)> {
        let token = before.last()?;
        let name = match &token.kind {
            TokenKind::Ident(name) => name,
            TokenKind::RParen => {
                let end = Span::empty(token.span.file, token.span.end);
                if let Some((file, name)) = self.call_receivers.get(&end) {
                    return Some((*file, name));
                }
                self.references.receivers.get(&end)?
            }
            _ => return None,
        };
        let binding = self
            .candidates(&[], token.span.start, Some(name))
            .into_iter()
            .next()?;
        self.symbol_type(binding)
    }

    fn symbol_type<'a>(&self, binding: &'a Symbol) -> Option<(FileId, &'a str)> {
        if let Some((module, name)) = &binding.nominal {
            return Some((*module, name));
        }
        let ty = binding
            .ty
            .as_deref()?
            .trim_start_matches('&')
            .trim_start_matches("mut ");
        let head = ty.split('<').next()?;
        let (namespace, name) = head.rsplit_once("::").unwrap_or(("", head));
        let mut path = namespace
            .split("::")
            .filter(|s| !s.is_empty())
            .map(str::trim);
        let file = path.try_fold(binding.module, |root, alias| {
            if root == binding.module {
                if let Some(target) = self.modules.get(&root)?.private_aliases.get(alias) {
                    return Some(*target);
                }
            }
            self.alias(root, alias)
        })?;
        Some((file, name.trim()))
    }
}

fn qualifier_start(before: &[Token]) -> usize {
    let mut end = before.len();
    while end >= 2
        && before[end - 1].kind == TokenKind::ColonColon
        && before[end - 2].kind.is_ident()
    {
        end -= 2;
    }
    end
}

fn visible_modules(root: FileId, report: &Report) -> Vec<FileId> {
    let mut seen = BTreeSet::new();
    let mut visible = vec![root];
    seen.insert(root);
    let mut cursor = 0;
    while cursor < visible.len() {
        let id = visible[cursor];
        cursor += 1;
        let (Some(file), Some(edges)) = (report.parsed.get(&id), report.imports.get(&id)) else {
            continue;
        };
        for (import, &target) in file.imports.iter().zip(edges) {
            if target.is_valid()
                && import.alias.is_none()
                && (id == report.entry || import.exported)
                && seen.insert(target)
            {
                visible.push(target);
            }
        }
    }
    if root == report.entry {
        visible.extend(report.prelude.iter().copied().filter(|id| seen.insert(*id)));
    }
    visible
}
