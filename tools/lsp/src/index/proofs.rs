//! Proof context only affects lookup inside the declaration. A marker belongs
//! to one function even when a program proof refers to several functions.

use super::{Index, Kind, Module, Report, Span, Symbol, Token, TokenKind};
use some_lang::frontend::ast::{Import, ProofDeclKind};

impl Module {
    /// A leaf belongs to its Lean file. Keep the source import alias on
    /// the symbol so it is visible only after that final path segment.
    pub(super) fn law_exports(&mut self, report: &Report, imports: &[Import], local: bool) {
        for import in imports.iter().filter(|i| local || i.exported) {
            let span = report.sources.original_range(import.span);
            let Some(exports) = report.law_exports.get(&span) else {
                continue;
            };
            for leaf in exports {
                let mut symbol = Symbol::new(
                    Kind::Law,
                    &leaf.name,
                    leaf.span,
                    leaf.span,
                    format!(
                        "law {}({})  // {}",
                        leaf.name,
                        leaf.params.join(", "),
                        leaf.full_name
                    ),
                );
                symbol.exported = import.exported;
                symbol.owner = import.alias.clone();
                symbol.parameters.clone_from(&leaf.params);
                self.add(symbol);
            }
        }
    }
}

pub struct Scopes {
    declarations: Vec<(Span, Scope)>,
    goals: Vec<Goal>,
}

enum Scope {
    Law,
    Import,
    Program,
    Independent,
}

struct Goal {
    span: Span,
    function: String,
    reach: bool,
}

impl Scopes {
    pub(super) fn new(report: &Report) -> Self {
        let mut declarations = Vec::new();
        let mut goals = Vec::new();
        if let Some(file) = report.parsed.get(&report.entry) {
            for import in &file.proofs.law_imports {
                declarations.push((report.sources.original_range(import.span), Scope::Import));
            }
            for law in &file.proofs.laws {
                declarations.push((report.sources.original_range(law.span), Scope::Law));
            }
            for decl in &file.proofs.proofs {
                let scope = match &decl.kind {
                    ProofDeclKind::Law(_) => Scope::Law,
                    ProofDeclKind::Block(block) => {
                        for goal in &block.goals {
                            if let Some(target) = block.root.as_ref().or(goal.function.as_ref()) {
                                goals.push(Goal {
                                    span: report.sources.original_range(goal.span),
                                    function: target.name.clone(),
                                    reach: goal.reach,
                                });
                            }
                        }
                        if block.root.is_some() {
                            Scope::Independent
                        } else {
                            Scope::Program
                        }
                    }
                };
                declarations.push((report.sources.original_range(decl.span), scope));
            }
            declarations.sort_by_key(|(span, _)| span.start);
            goals.sort_by_key(|g| g.span.start);
        }
        Self {
            declarations,
            goals,
        }
    }

    fn at(&self, at: u32) -> Option<&(Span, Scope)> {
        let end = self
            .declarations
            .partition_point(|(span, _)| span.start <= at);
        self.declarations[..end]
            .last()
            .filter(|(span, _)| at <= span.end)
    }

    pub(super) fn contains(&self, at: u32) -> bool {
        self.at(at).is_some()
    }

    pub fn keyword(&self, tokens: &[Token], i: usize) -> bool {
        let TokenKind::Ident(word) = &tokens[i].kind else {
            return false;
        };
        let before = &tokens[..i];
        if word == "assert"
            && matches!(before, [.., hash, name] if hash.kind == TokenKind::Hash && name.kind.is_ident())
        {
            return true;
        }
        let Some((span, scope)) = self.at(tokens[i].span.start) else {
            return false;
        };
        let prev = before.last().map(|t| &t.kind);
        match word.as_str() {
            "law" if matches!(scope, Scope::Import) => matches!(prev, Some(TokenKind::Keyword(_))),
            "prove" | "law" => span.start == tokens[i].span.start,
            "given" | "holds" | "reach" => {
                matches!(prev, Some(TokenKind::LBrace | TokenKind::Semi))
            }
            "type" => matches!(prev, Some(TokenKind::Colon)),
            _ => false,
        }
    }

    pub fn completions(&self, at: u32) -> &'static [&'static str] {
        match self.at(at) {
            Some((_, Scope::Independent)) => &["given", "holds", "reach"],
            Some((_, Scope::Program)) => &["holds", "reach"],
            Some((_, Scope::Law)) => &["type"],
            _ => &["law", "prove"],
        }
    }
}

impl Index {
    pub(super) fn marker_candidates(&self, at: u32, name: Option<&str>) -> Vec<&Symbol> {
        let goals = &self.proofs.goals;
        let end = goals.partition_point(|g| g.span.start <= at);
        let Some(goal) = goals[..end].last().filter(|g| at <= g.span.end) else {
            return Vec::new();
        };
        let (aliases, function) = goal
            .function
            .rsplit_once("::")
            .unwrap_or(("", &goal.function));
        let mut path = aliases.split("::").filter(|s| !s.is_empty());
        let Some(root) = path.try_fold(self.entry, |root, alias| self.alias(root, alias)) else {
            return Vec::new();
        };
        self.visible(root)
            .flat_map(|module| module.matching(name))
            .filter(|s| {
                s.owner.as_deref() == Some(function)
                    && matches!(s.kind, Kind::Marker { assertion } if name.is_some() || assertion || goal.reach)
            })
            .collect()
    }
}
