//! Compile source conjunctions once. References use parameter positions, so
//! renaming a parameter or importing a definition through an alias cannot
//! capture another argument with the same name.

use super::{located, Atom, Definition, Key, Leaf, Operand, Symbol};
use crate::driver::CompiledProgram;
use crate::frontend::ast::{
    ConstraintArg, ConstraintTerm, LawCall, LawDef, LawParam, LawParamKind, ProofName,
};
use crate::frontend::interfaces::proofs::source_type;
use crate::frontend::interfaces::registry::{same_type, substitute, Bindings};
use crate::ids::FileId;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone)]
enum Argument {
    Parameter(usize),
    Fixed {
        written: ProofName,
        canonical: String,
    },
}

struct Member {
    leaf: Arc<Leaf>,
    args: Vec<Argument>,
}

pub(super) struct Template {
    params: Vec<LawParam>,
    members: Vec<Member>,
}

impl Template {
    fn leaf(leaf: &Arc<Leaf>) -> Self {
        let args = (0..leaf.params.len()).map(Argument::Parameter).collect();
        Self {
            params: leaf.params.clone(),
            members: vec![Member {
                leaf: leaf.clone(),
                args,
            }],
        }
    }

    fn check_arity(&self, call: &LawCall) -> Result<(), String> {
        if call.args.len() != self.params.len() {
            return Err(format!(
                "law '{}' expects {} argument(s), found {}",
                call.law.name,
                self.params.len(),
                call.args.len()
            ));
        }
        Ok(())
    }

    pub(super) fn apply(&self, call: &LawCall) -> Result<Vec<Atom>, String> {
        self.check_arity(call)?;
        Ok(self
            .members
            .iter()
            .map(|member| {
                let leaf = &member.leaf;
                let args = member
                    .args
                    .iter()
                    .map(|arg| match arg {
                        Argument::Parameter(i) => Operand {
                            source: call.args[*i].clone(),
                            resolved: None,
                        },
                        Argument::Fixed { written, canonical } => Operand {
                            source: written.clone(),
                            resolved: Some(canonical.clone()),
                        },
                    })
                    .collect();
                Atom {
                    module: leaf.module.clone(),
                    full_name: leaf.full_name.clone(),
                    params: leaf.params.clone(),
                    args,
                }
            })
            .collect())
    }

    pub(super) fn description(&self, name: &str) -> String {
        let params: Vec<_> = self.params.iter().map(|p| p.name.name.as_str()).collect();
        let members = self
            .members
            .iter()
            .map(|member| {
                let args: Vec<_> = member
                    .args
                    .iter()
                    .map(|a| match a {
                        Argument::Parameter(i) => params[*i],
                        Argument::Fixed { written, .. } => &written.name,
                    })
                    .collect();
                format!("{}({})", member.leaf.full_name, args.join(", "))
            })
            .collect::<Vec<_>>();
        format!(
            "law  {name}({}) = {}\n",
            params.join(", "),
            members.join(" + ")
        )
    }

    fn compose(
        program: &CompiledProgram,
        owner: FileId,
        def: &LawDef,
        known: &BTreeMap<Key, Template>,
    ) -> Result<Self, String> {
        let positions: BTreeMap<_, _> = def
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| (&p.name.name, i))
            .collect();
        let mut members = Vec::new();
        let mut seen = BTreeSet::new();
        for call in &def.members {
            let child = &known[&(owner, call.law.name.clone())];
            child.check_arity(call)?;
            let mut actual = Vec::with_capacity(child.params.len());
            for (arg, param) in call.args.iter().zip(&child.params) {
                actual.push(if let Some(&i) = positions.get(&arg.name) {
                    Argument::Parameter(i)
                } else {
                    let kind = match param.kind {
                        LawParamKind::Type(_) => Symbol::Type,
                        LawParamKind::Callable(_) => Symbol::Function,
                    };
                    Argument::Fixed {
                        written: arg.clone(),
                        canonical: program.proof_name(owner, &arg.name, kind)?,
                    }
                });
            }
            for member in &child.members {
                let args: Vec<_> = member
                    .args
                    .iter()
                    .map(|a| match a {
                        Argument::Parameter(i) => actual[*i].clone(),
                        Argument::Fixed { .. } => a.clone(),
                    })
                    .collect();
                // A diamond of aliases needs each conjunct once. Keep source
                // order so a reusable law has a predictable conjunction.
                let key: Vec<_> = args
                    .iter()
                    .map(|arg| match arg {
                        Argument::Parameter(i) => (Some(*i), None),
                        Argument::Fixed { canonical, .. } => (None, Some(canonical.clone())),
                    })
                    .collect();
                if seen.insert((member.leaf.full_name.clone(), key)) {
                    members.push(Member {
                        leaf: member.leaf.clone(),
                        args,
                    });
                }
            }
        }
        let mut params = def.params.clone();
        program.bind_law_params(owner, &mut params)?;
        let template = Self { params, members };
        template.check_signature()?;
        Ok(template)
    }

    /// A composite can omit the bounds inherited from its members. An extra
    /// bound with no corresponding member would silently disappear after
    /// expansion, so diagnose it at the declaration.
    fn check_signature(&self) -> Result<(), String> {
        let mut used = vec![false; self.params.len()];
        let mut required: Vec<Vec<_>> = self
            .params
            .iter()
            .map(|p| match &p.kind {
                LawParamKind::Type(bounds) => bounds.iter().collect(),
                LawParamKind::Callable(_) => Vec::new(),
            })
            .collect();
        for member in &self.members {
            let bindings: Bindings = member
                .leaf
                .params
                .iter()
                .zip(&member.args)
                .filter(|(p, _)| matches!(p.kind, LawParamKind::Type(_)))
                .map(|(p, a)| {
                    let ty = match a {
                        Argument::Parameter(i) => source_type(&self.params[*i].name),
                        Argument::Fixed { written, canonical } => source_type(&ProofName {
                            name: canonical.clone(),
                            span: written.span,
                        }),
                    };
                    (p.name.name.clone(), ty)
                })
                .collect();
            for (param, arg) in member.leaf.params.iter().zip(&member.args) {
                let Argument::Parameter(i) = arg else {
                    continue;
                };
                let parent = &self.params[*i];
                match (&parent.kind, &param.kind) {
                    (LawParamKind::Type(_), LawParamKind::Type(bounds)) => {
                        required[*i].retain(|expected| {
                            !bounds
                                .iter()
                                .any(|actual| same_bound(expected, actual, &bindings))
                        });
                    }
                    (LawParamKind::Callable(written), LawParamKind::Callable(ty))
                        if same_type(written, &substitute(ty, &bindings)) => {}
                    _ => {
                        return Err(format!(
                            "parameter '{}' does not match parameter '{}' of law '{}'",
                            parent.name.name, param.name.name, member.leaf.name
                        ))
                    }
                }
                used[*i] = true;
            }
        }
        for (i, param) in self.params.iter().enumerate() {
            if !used[i] {
                return Err(format!("unused law parameter '{}'", param.name.name));
            }
            if let Some(bound) = required[i].first() {
                let name = bound.path.segments[0]
                    .name
                    .rsplit("::")
                    .next()
                    .unwrap_or_default();
                return Err(format!(
                    "no member requires '{}' for '{}'. Use a member with this bound or omit it",
                    name, param.name.name,
                ));
            }
        }
        Ok(())
    }
}

fn same_bound(expected: &ConstraintTerm, actual: &ConstraintTerm, bindings: &Bindings) -> bool {
    expected.kind == actual.kind
        && expected
            .path
            .segments
            .iter()
            .map(|part| &part.name)
            .eq(actual.path.segments.iter().map(|part| &part.name))
        && expected.args.len() == actual.args.len()
        && expected
            .args
            .iter()
            .zip(&actual.args)
            .all(|(a, b)| match (a, b) {
                (ConstraintArg::Type(a), ConstraintArg::Type(b)) => {
                    same_type(a, &substitute(b, bindings))
                }
                _ => false,
            })
}

/// Postorder traversal avoids recursion through user-defined declarations.
pub(super) fn compile(
    program: &CompiledProgram,
    root: FileId,
    definitions: BTreeMap<Key, Definition<'_>>,
) -> Result<BTreeMap<String, Template>, String> {
    let mut known = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    for key in definitions.keys() {
        let mut pending = vec![(key.clone(), false)];
        while let Some((key, finish)) = pending.pop() {
            if known.contains_key(&key) {
                continue;
            }
            let template = match &definitions[&key] {
                Definition::Lean(leaf) => Template::leaf(leaf),
                Definition::Source(owner, def) if !finish => {
                    if !visiting.insert(key.clone()) {
                        return Err(located(
                            program,
                            def.name.span,
                            format!("cyclic law definition '{}'", def.name.name),
                        ));
                    }
                    pending.push((key, true));
                    pending.extend(
                        def.members
                            .iter()
                            .rev()
                            .map(|call| ((*owner, call.law.name.clone()), false)),
                    );
                    continue;
                }
                Definition::Source(owner, def) => {
                    visiting.remove(&key);
                    Template::compose(program, *owner, def, &known).map_err(|e| {
                        located(
                            program,
                            def.span,
                            format!("in law '{}': {e}", def.name.name),
                        )
                    })?
                }
            };
            known.insert(key, template);
        }
    }
    Ok(known
        .into_iter()
        .filter_map(|((file, name), t)| (file == root).then_some((name, t)))
        .collect())
}
