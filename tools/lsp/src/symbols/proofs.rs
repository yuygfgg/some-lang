//! Index proof names without loading Lean. Runtime variables and markers
//! have distinct namespaces, including inside the function that owns them.

use super::{ast, Collector, ItemKind, Kind, Symbol};
use crate::signature::CallSite;
use std::collections::BTreeMap;

impl Collector<'_> {
    pub(super) fn proofs(&mut self, file: &ast::File, local: bool) {
        let proofs = &file.proofs;
        for import in &proofs.law_imports {
            if let (Some(name), Some(span)) = (&import.alias, import.alias_span) {
                let mut module = Symbol::new(
                    Kind::LawNamespace,
                    name,
                    span,
                    import.span,
                    self.text(import.span).into(),
                );
                module.exported = import.exported;
                self.add(module);
            }
        }
        for law in &proofs.laws {
            let mut symbol = Symbol::new(
                Kind::Law,
                &law.name.name,
                law.name.span,
                law.span,
                self.text(law.span).into(),
            );
            symbol.exported = law.exported;
            for p in &law.params {
                let detail = self.text(p.span).to_owned();
                symbol.parameters.push(detail.clone());
                if local {
                    let kind = match p.kind {
                        ast::LawParamKind::Type(_) => Kind::TypeParameter,
                        ast::LawParamKind::Callable(_) => Kind::Parameter,
                    };
                    let mut param = Symbol::new(kind, &p.name.name, p.name.span, p.span, detail);
                    param.scope = Some(law.span);
                    self.add(param);
                }
            }
            self.add(symbol);
            if local {
                self.references
                    .calls
                    .extend(law.members.iter().map(CallSite::from));
            }
        }
        if proofs.markers.is_empty() && proofs.proofs.is_empty() {
            return;
        }
        let mut functions = BTreeMap::new();
        for item in &file.items {
            if let ItemKind::Fn(f) = &item.kind {
                functions.insert(&f.name, f);
            }
            let Some(owner) = item.proof_owner() else {
                continue;
            };
            for m in proofs.markers_in(item) {
                let mut symbol = Symbol::new(
                    Kind::Marker {
                        assertion: m.assertion,
                    },
                    &m.name,
                    m.name_span,
                    m.span,
                    self.text(m.span).into(),
                );
                symbol.exported = item.exported;
                symbol.owner = Some(owner.to_owned());
                self.add(symbol);
            }
        }
        if !local {
            return;
        }
        for proof in &proofs.proofs {
            match &proof.kind {
                ast::ProofDeclKind::Law(call) => self.references.calls.push(call.into()),
                ast::ProofDeclKind::Block(block) => {
                    self.references
                        .calls
                        .extend(block.given.iter().map(CallSite::from));
                    let Some(root) = &block.root else { continue };
                    let Some(f) = functions.get(&root.name) else {
                        continue;
                    };
                    let mut scope = proof.span;
                    scope.start = root.span.end;
                    self.generics(&f.generics, scope);
                    for p in &f.params {
                        if matches!(p.ty.kind, ast::TypeKind::Function { .. }) {
                            self.parameter(&p.name, p.name_span, p.span, Some(&p.ty), scope);
                        }
                    }
                }
            }
        }
    }
}
