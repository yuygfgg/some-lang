//! Keep source declarations even when a body fails to type-check. The AST
//! supplies names and visibility. Typed MIR adds inferred local types.

use std::collections::BTreeMap;

use some_lang::frontend::ast::{self, ItemKind, TypeKind};
use some_lang::ids::{FileId, Span, TypeId};
use some_lang::mir::LocalRole;
use some_lang::source::{SourceFile, SourceMap};
use some_lang::CompiledProgram;

use crate::signature::CallSite;

mod locals;
mod proofs;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    Namespace,
    LawNamespace,
    Law,
    Marker { assertion: bool },
    Function,
    Method,
    Struct,
    Enum,
    EnumMember,
    Interface,
    Property,
    TypeParameter,
    Parameter,
    Variable,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    /// Compiler module identity, independent of the location of generated text.
    pub module: FileId,
    pub name: String,
    pub kind: Kind,
    pub name_span: Span,
    pub span: Span,
    pub detail: String,
    /// Cursor positions where this binding is visible. An unfinished block
    /// includes the insertion point at EOF. Do not slice the source by scope.
    pub scope: Option<Span>,
    /// The containing type of a field, variant, or receiver selector,
    /// the function that owns a marker, or the import alias of a law.
    /// A selector on a type parameter has no fixed owner.
    pub owner: Option<String>,
    /// A receiver selector can have a different name from its interface operation.
    pub interface: Option<String>,
    pub exported: bool,
    pub ty: Option<String>,
    /// A selector such as `fn set<T>(value: T, n: i64) -> T` keeps its receiver.
    pub returns_receiver: bool,
    /// The compiler's module and type name for an inferred receiver.
    /// A generated name and a written name can have the same display text.
    pub nominal: Option<(FileId, String)>,
    /// An unannotated let binding with a type confirmed by the compiler.
    pub inferred_let: bool,
    /// Parameter declarations in call order. A method omits its receiver.
    pub parameters: Vec<String>,
}

impl Symbol {
    pub(super) fn new(kind: Kind, name: &str, name_span: Span, span: Span, detail: String) -> Self {
        Self {
            module: span.file,
            kind,
            name: name.into(),
            name_span,
            span,
            detail,
            scope: None,
            owner: None,
            interface: (kind == Kind::Interface).then(|| name.to_owned()),
            exported: false,
            ty: None,
            returns_receiver: false,
            nominal: None,
            inferred_let: false,
            parameters: Vec::new(),
        }
    }

    /// Resolve locations only after collecting signatures and inferred types
    /// from the expanded module. Generated names point to the responsible call.
    pub fn in_source(mut self, sources: &SourceMap) -> Option<Self> {
        if self.name.starts_with('<') {
            return None;
        }
        self.name_span = sources.original_span(self.name_span);
        self.span = sources.original_range(self.span);
        // Generated declarations may interpolate a name copied from their
        // input. The outline range must include the name's selection range.
        self.span.start = self.span.start.min(self.name_span.start);
        self.span.end = self.span.end.max(self.name_span.end);
        self.scope = self.scope.map(|scope| sources.original_scope(scope));
        // A local entirely inside generated code has no source scope.
        if self.scope == Some(self.name_span) && self.module != self.name_span.file {
            return None;
        }
        Some(self)
    }
}

/// References that depend on syntax or type information beyond a single token.
#[derive(Default)]
pub struct References {
    pub calls: Vec<CallSite>,
    pub operators: BTreeMap<Span, ast::Operator>,
    pub record_fields: BTreeMap<Span, Span>,
    /// Binding at the end of a parenthesized receiver, as in `(*req).body`.
    pub receivers: BTreeMap<Span, String>,
}

impl References {
    pub fn map_to_source(&mut self, sources: &SourceMap) {
        self.calls.retain_mut(|call| call.map_to_source(sources));
        self.operators = std::mem::take(&mut self.operators)
            .into_iter()
            .filter_map(|(span, op)| {
                let source = sources.original_span(span);
                (sources.span_text(source) == Some(op.spelling())).then_some((source, op))
            })
            .collect();
        self.receivers = std::mem::take(&mut self.receivers)
            .into_iter()
            .filter_map(|(end, name)| {
                let end = sources.original_span(end);
                end.is_empty().then_some((end, name))
            })
            .collect();
        self.record_fields = std::mem::take(&mut self.record_fields)
            .into_iter()
            .filter_map(|(field, owner)| {
                let field = sources.original_span(field);
                let owner = sources.original_span(owner);
                // Generated pairs can both map to the same header. There is
                // no distinct field token for the editor to resolve then.
                (owner.end <= field.start).then_some((field, owner))
            })
            .collect();
    }
}

pub fn collect(
    file: &ast::File,
    source: &SourceFile,
    program: Option<&CompiledProgram>,
) -> (Vec<Symbol>, References) {
    let mut collector = Collector::new(source, program);
    if let Some(program) = program {
        // The compiler qualifies type names with their module. Match fields
        // by declaration span, even for a generated struct and import alias.
        for (_, id) in program.definitions.type_names() {
            let Some(def) = program.definitions.type_def(id) else {
                continue;
            };
            if def.span.file == file.span.file {
                for field in def.fields().unwrap_or_default() {
                    collector.resolved.insert(field.span, Some(field.ty));
                }
            }
        }
        for (_, local) in program.bodies.iter().flat_map(|body| body.iter_locals()) {
            let span = local.source.primary;
            if span.file != file.span.file
                || !matches!(local.role, LocalRole::Binding | LocalRole::Parameter)
            {
                continue;
            }
            // Different specializations can share the same source declaration.
            // Report a type only when all instances agree.
            let ty = collector.resolved.entry(span).or_insert(Some(local.ty));
            if *ty != Some(local.ty) {
                *ty = None;
            }
        }
    }
    for item in &file.items {
        collector.declaration(item);
        collector.bindings(item);
    }
    collector.proofs(file, true);
    (collector.symbols, collector.references)
}

/// Built-in interface declarations are visible without an export modifier.
pub fn builtin_headers(file: &ast::File, source: &SourceFile) -> Vec<Symbol> {
    let mut collector = Collector::new(source, None);
    for item in &file.items {
        collector.declaration(item);
    }
    collector.symbols
}

/// Imported modules need only their public headers. Skip all function bodies.
pub fn exports(file: &ast::File, source: &SourceFile) -> Vec<Symbol> {
    let mut collector = Collector::new(source, None);
    for item in file.items.iter().filter(|item| item.exported) {
        collector.declaration(item);
    }
    collector.proofs(file, false);
    collector.symbols.retain(|symbol| symbol.exported);
    collector.symbols
}

struct Collector<'a> {
    text: &'a str,
    program: Option<&'a CompiledProgram>,
    resolved: BTreeMap<Span, Option<TypeId>>,
    symbols: Vec<Symbol>,
    references: References,
}

impl<'a> Collector<'a> {
    fn new(source: &'a SourceFile, program: Option<&'a CompiledProgram>) -> Self {
        Self {
            text: source.text(),
            program,
            resolved: BTreeMap::new(),
            symbols: Vec::new(),
            references: References::default(),
        }
    }

    fn add(&mut self, symbol: Symbol) {
        // The parser uses an empty string for a missing name during recovery.
        if !symbol.name.is_empty() && symbol.name != "_" {
            self.symbols.push(symbol);
        }
    }

    fn text(&self, span: Span) -> &str {
        self.text
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default()
            .trim()
    }

    fn annotation(&self, ty: &ast::Type) -> Option<String> {
        (!matches!(ty.kind, TypeKind::Invalid)).then(|| self.text(ty.span).to_owned())
    }

    fn describe(&self, id: TypeId) -> Option<String> {
        let program = self.program?;
        Some(program.types.describe(id, &program.definitions, |name| {
            let name = name.rsplit("::").next().unwrap_or(name);
            name.strip_prefix("<fresh:")
                .and_then(|name| name.strip_suffix('>'))
                .unwrap_or(name)
        }))
    }

    /// A generated struct can name a type through a module alias that
    /// exists only in the expansion. Show the resolved field type instead.
    fn generated_field_type(&self, owner: &str, field: Span) -> Option<String> {
        if !owner.starts_with('<') {
            return None;
        }
        self.describe(self.resolved.get(&field).copied().flatten()?)
    }

    fn declaration(&mut self, item: &ast::Item) {
        let span = item.span;
        let declaration = |kind, name: &str, name_span| {
            let mut symbol = Symbol::new(kind, name, name_span, span, String::new());
            symbol.exported = item.exported;
            symbol
        };
        match &item.kind {
            ItemKind::Struct(s) => {
                let symbol = declaration(Kind::Struct, &s.name, s.name_span);
                self.nominal(symbol);
                for field in &s.fields {
                    let mut member = Symbol::new(
                        Kind::Property,
                        &field.name,
                        field.name_span,
                        field.span,
                        self.text(field.span).into(),
                    );
                    member.exported = item.exported && !field.private;
                    member.owner = Some(s.name.clone());
                    if let Some(ty) = self.generated_field_type(&s.name, field.span) {
                        member.detail = format!("{}: {ty}", field.name);
                        member.ty = Some(ty);
                    } else {
                        member.ty = self.annotation(&field.ty);
                    }
                    self.add(member);
                }
            }
            ItemKind::Enum(e) => {
                let symbol = declaration(Kind::Enum, &e.name, e.name_span);
                self.nominal(symbol);
                for variant in &e.variants {
                    let detail = format!("{}::{}", e.name, self.text(variant.span));
                    let mut member = Symbol::new(
                        Kind::EnumMember,
                        &variant.name,
                        variant.name_span,
                        variant.span,
                        detail,
                    );
                    member.owner = Some(e.name.clone());
                    member.exported = item.exported;
                    self.add(member);
                }
            }
            ItemKind::Fn(f) | ItemKind::Interface(ast::InterfaceDef { function: f, .. }) => {
                let kind = if matches!(item.kind, ItemKind::Interface(_)) {
                    Kind::Interface
                } else {
                    Kind::Function
                };
                let symbol = declaration(kind, &f.name, f.name_span);
                self.callable(
                    symbol,
                    &f.generics,
                    &f.params,
                    Some(&f.result),
                    f.selector.as_ref(),
                    &f.body,
                );
            }
            ItemKind::Gen(g) => {
                let symbol = declaration(Kind::Function, &g.name, g.name_span);
                self.callable(
                    symbol,
                    &g.generics,
                    &g.params,
                    None,
                    g.selector.as_ref(),
                    &g.body,
                );
            }
            ItemKind::Marker(m) => {
                let mut symbol = declaration(Kind::Interface, &m.name, m.name_span);
                symbol.detail = self.text(span).into();
                self.add(symbol);
            }
            ItemKind::InterfaceAlias(a) => {
                let mut symbol = declaration(Kind::Interface, &a.name, a.name_span);
                symbol.detail = self.text(span).into();
                self.add(symbol);
            }
            ItemKind::Destructor(_)
            | ItemKind::Impl(_)
            | ItemKind::MarkerImpl(_)
            | ItemKind::Invalid => {}
        }
    }

    fn nominal(&mut self, mut symbol: Symbol) {
        let span = symbol.span;
        let text = self.text(span);
        symbol.detail = text
            .split_once('{')
            .map_or(text, |(header, _)| header.trim_end())
            .into();
        self.add(symbol);
    }

    fn callable(
        &mut self,
        mut symbol: Symbol,
        generics: &[ast::GenericParam],
        params: &[ast::Parameter],
        result: Option<&ast::Type>,
        selector: Option<&ast::ReceiverSelector>,
        body: &ast::Block,
    ) {
        symbol.detail = self
            .text(Span {
                end: body.span.start,
                ..symbol.span
            })
            .into();
        let result_param = result.and_then(|ty| type_parameter(ty, generics));
        if result_param.is_none() {
            symbol.ty = result.and_then(|ty| self.annotation(ty));
        }
        symbol.parameters = params
            .iter()
            .map(|p| self.text(p.span).to_owned())
            .collect();
        if let Some(selector) =
            selector.filter(|s| s.operator.is_none() && s.parameter < params.len())
        {
            let mut method = symbol.clone();
            method.name = selector.name.clone();
            method.name_span = selector.name_span;
            method.kind = Kind::Method;
            method.parameters.remove(selector.parameter);
            let receiver = &params[selector.parameter].ty;
            if let Some(param) = type_parameter(receiver, generics) {
                method.returns_receiver = result_param == Some(param);
            } else {
                method.owner = self.receiver(receiver);
            }
            self.add(method);
        }
        self.add(symbol);
    }

    fn receiver(&self, ty: &ast::Type) -> Option<String> {
        match &ty.kind {
            TypeKind::Reference { target, .. } => self.receiver(target),
            TypeKind::Path(path) | TypeKind::Dyn(path) => Some(path.segments.last()?.name.clone()),
            TypeKind::Invalid => None,
            _ => Some(self.text(ty.span).to_owned()),
        }
    }
}

fn type_parameter<'a>(mut ty: &'a ast::Type, generics: &[ast::GenericParam]) -> Option<&'a str> {
    while let TypeKind::Reference { target, .. } = &ty.kind {
        ty = target;
    }
    let TypeKind::Path(path) = &ty.kind else {
        return None;
    };
    let [segment] = path.segments.as_slice() else {
        return None;
    };
    ast::GenericParam::with_hidden(generics)
        .any(|param| param.name == segment.name)
        .then_some(&segment.name)
}
