//! Instantiate one proof without changing the executable. The interface
//! elaborator selects all operations, including the methods needed only by a
//! law. Target indices always refer to this particular captured program.

use super::laws::{Atom, Symbol};
use super::{abi, capture, list, nat, render, string, Owned};
use crate::driver::{build_runtime_program, proof_instance, CompiledProgram};
use crate::frontend::ast::{LawParamKind, ProofBlock, ProofName};
use crate::frontend::interfaces::proofs::{
    Argument, ProofPlan, Subject, Target, CHECK_CALL, PARAMETERS,
};
use crate::ids::{BodyId, Span, TypeId};
use crate::mir::{AggregateKind, OperationKind};
use crate::runtime::RuntimeProgram;
use crate::types::{TypeKind, TypeSubstitution, ValueDef};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

pub(super) struct Instance {
    pub branch: String,
    pub image: capture::Captured,
    pub domain: Domain,
    pub applications: Vec<Owned<abi::LawApp>>,
}

#[derive(Default)]
pub(super) struct Domain {
    family: Option<Owned<abi::Family>>,
    selections: Vec<(usize, usize)>,
    fixed: String,
}

impl Domain {
    pub fn apply(self, mut binding: Owned<abi::Binding>) -> Owned<abi::Binding> {
        if !self.fixed.is_empty() {
            binding = abi::fixed_parameters(binding, string(&self.fixed));
        }
        if let Some(family) = self.family {
            binding = abi::family_binding(binding, family);
        }
        for (position, tag) in self.selections {
            binding = abi::select_callback(binding, nat(position), nat(tag));
        }
        binding
    }
}

fn named(program: &CompiledProgram, n: &ProofName, kind: Symbol) -> Result<ProofName> {
    let name = program.proof_name(n.span.file, &n.name, kind)?;
    Ok(ProofName { name, span: n.span })
}

pub(super) fn function<'a>(
    program: &'a CompiledProgram,
    n: &ProofName,
) -> Result<(&'a ValueDef, String)> {
    let name = named(program, n, Symbol::Function)?.name;
    let f = program
        .definitions
        .value(&name)
        .ok_or_else(|| format!("unknown function '{}' in proof declaration", n.name))?;
    Ok((f, name))
}

fn plan(
    program: &CompiledProgram,
    span: Span,
    block: Option<&ProofBlock>,
    atoms: &[Atom],
) -> Result<ProofPlan> {
    let entry = block
        .and_then(|b| b.root.as_ref())
        .map(|r| function(program, r))
        .transpose()?;
    let mut types = BTreeSet::new();
    let mut functions = BTreeSet::new();
    if let Some((f, _)) = &entry {
        for t in &f.generics {
            types.insert(program.definitions.symbol_name(t.name).unwrap());
        }
        for p in &f.params {
            if matches!(program.types.resolve(p.ty), TypeKind::Function(_)) {
                functions.insert(program.definitions.symbol_name(p.name).unwrap());
            }
        }
    }
    let mut plan = ProofPlan::new(span, entry.map(|(_, name)| name));
    if let Some(block) = block {
        for b in &block.bindings {
            let name = &b.parameter.name;
            let value = if types.contains(name.as_str()) {
                named(program, &b.value, Symbol::Type)?
            } else if functions.contains(name.as_str()) {
                named(program, &b.value, Symbol::Function)?
            } else {
                return Err(format!(
                    "'{name}' is not a type or function parameter of the proof entry"
                ));
            };
            plan.fixed.insert(name.clone(), value);
        }
    }
    for atom in atoms {
        let mut args = vec![];
        for (mut param, operand) in atom.params.iter().cloned().zip(&atom.args) {
            let arg = &operand.source;
            let (binders, kind) = match &mut param.kind {
                LawParamKind::Type(bounds) => {
                    for term in bounds {
                        term.path.span = arg.span;
                        term.span = arg.span;
                    }
                    (&types, Symbol::Type)
                }
                LawParamKind::Callable(_) => (&functions, Symbol::Function),
            };
            let binder = operand.resolved.is_none() && binders.contains(arg.name.as_str());
            let name = if let Some(canonical) = &operand.resolved {
                ProofName {
                    name: canonical.clone(),
                    span: arg.span,
                }
            } else if binder {
                arg.clone()
            } else {
                named(program, arg, kind)?
            };
            args.push(Argument {
                parameter: param,
                name,
                binder,
            });
        }
        plan.calls.push(args);
    }
    Ok(plan)
}

struct Ids<'a> {
    program: &'a CompiledProgram,
    types: Vec<TypeId>,
}

impl Ids<'_> {
    fn target(&self, t: &Target) -> Result<(BodyId, Vec<TypeId>)> {
        let f = self
            .program
            .definitions
            .value(&t.name)
            .ok_or_else(|| format!("missing proof target {}", t.name))?;
        let body = *self
            .program
            .body_of
            .get(&f.def_id)
            .ok_or_else(|| format!("'{}' has no capturable body", t.name))?;
        Ok((body, t.types.iter().map(|&ix| self.types[ix]).collect()))
    }

    fn key(&self, runtime: &RuntimeProgram, t: &Target) -> Result<(BodyId, TypeSubstitution)> {
        let (body, args) = self.target(t)?;
        Ok((
            body,
            runtime
                .body_bindings(body, &args)
                .map_err(|e| e.to_string())?,
        ))
    }
}

struct SubjectTable<'a> {
    ids: Ids<'a>,
    runtime: &'a RuntimeProgram,
    image: &'a capture::Captured,
    callbacks: Vec<Owned<abi::LawArg>>,
}

impl SubjectTable<'_> {
    fn index(&self, t: &Target) -> Result<usize> {
        let (body, bindings) = self.ids.key(self.runtime, t)?;
        self.image
            .indices
            .get(&body)
            .and_then(|i| i.get(&bindings))
            .copied()
            .ok_or_else(|| format!("operation '{}' was not captured", t.name))
    }

    fn argument(&self, subject: &Subject) -> Result<Owned<abi::LawArg>> {
        Ok(match subject {
            Subject::Type(i, methods) => {
                let ty = self
                    .image
                    .layouts
                    .lookup(self.ids.types[*i])
                    .ok_or("missing law argument type")?;
                let methods = methods
                    .iter()
                    .map(|(name, t)| Ok(abi::named_op(string(name), nat(self.index(t)?))))
                    .collect::<Result<Vec<_>>>()?;
                abi::law_type(ty, list(methods.into_iter()))
            }
            Subject::Function(t) => abi::law_operation(nat(self.index(t)?)),
            Subject::Callback(i) => self.callbacks[*i].share(),
        })
    }

    fn application(&self, atom: &Atom, args: &[Subject]) -> Result<Owned<abi::LawApp>> {
        let args = args
            .iter()
            .map(|arg| self.argument(arg))
            .collect::<Result<Vec<_>>>()?;
        Ok(abi::law_app(
            string(&atom.module),
            string(&atom.full_name),
            list(args.into_iter()),
        ))
    }

    fn domain(&mut self, plan: &ProofPlan) -> Result<Domain> {
        let mut domain = Domain::default();
        let mut methods = BTreeSet::new();
        for (&def, id) in &self.ids.program.body_of {
            if self.ids.program.def_name[&def].starts_with("<interface:") {
                if let Some(instances) = self.image.indices.get(id) {
                    methods.extend(instances.values().copied());
                }
            }
        }
        let mut open = vec![];
        for callback in &plan.callbacks {
            let (maker, bindings) = self.ids.key(self.runtime, &callback.provider)?;
            let adapter = self
                .runtime
                .body(maker)
                .ok_or("missing function provider")?
                .iter_blocks()
                .flat_map(|(_, block)| block.operations.iter())
                .find_map(|op| match op.kind {
                    OperationKind::Construct {
                        kind: AggregateKind::ClosureEnvironment { body },
                        ..
                    } => Some(body),
                    _ => None,
                })
                .ok_or("function parameter has no closure adapter")?;
            let envs = &self.image.layouts.environments;
            let identity = envs.identity(adapter, &bindings)?;
            let layout = self.image.layouts.indices[&identity.signature];
            let id = self.image.indices[&adapter][&bindings];
            // Signature-compatible closures share a tag space. Each argument
            // must select its own tag, including in the universal family.
            if envs.implementations(identity.signature).len() > 1 {
                domain.selections.push((callback.position, identity.tag));
            }
            let arg = if let Some(t) = &callback.function {
                abi::law_operation(nat(self.index(t)?))
            } else {
                methods.insert(id);
                open.push((layout, identity.tag, id));
                abi::law_callback(
                    nat(layout),
                    nat(identity.tag),
                    nat(id),
                    string(&callback.parameter),
                )
            };
            self.callbacks.push(arg);
        }
        if plan.parameters.is_empty() && methods.is_empty() {
            return Ok(domain);
        }
        let types = plan
            .parameters
            .iter()
            .map(|&i| nat(self.image.layouts.indices[&self.ids.types[i]]));
        let mut family = abi::family(list(types), list(methods.into_iter().map(nat)));
        for (layout, tag, id) in open {
            family = abi::family_callback(family, nat(layout), nat(tag), nat(id));
        }
        domain.family = Some(family);
        Ok(domain)
    }
}

/// A marker-dependent call can have several concrete bodies. Keep one
/// family for each branch of ordinary interface selection. A generic proof
/// must cover all branches, even those absent from the current executable.
pub(super) fn for_each(
    original: &CompiledProgram,
    span: Span,
    block: Option<&ProofBlock>,
    atoms: &[Atom],
    mut emit: impl FnMut(&CompiledProgram, Instance) -> Result<()>,
) -> Result<()> {
    let mut pending = vec![BTreeMap::new()];
    let mut explored = 0;
    while let Some(cases) = pending.pop() {
        explored += 1;
        if explored > crate::frontend::interfaces::INSTANCE_LIMIT {
            return Err("proof exceeds the interface specialization limit".into());
        }
        let mut request = plan(original, span, block, atoms)?;
        request.cases = cases;
        let program =
            proof_instance(original, &mut request).map_err(|e| render(e, &original.sources))?;
        if let Some(key) = request.split.take() {
            if request.cases.contains_key(&key) {
                return Err(format!("could not specialize marker '{}'", key.1));
            }
            for evidence in crate::frontend::interfaces::registry::marker_cases(&key.1).rev() {
                let mut branch = request.cases.clone();
                branch.insert(key.clone(), evidence);
                pending.push(branch);
            }
            continue;
        }
        let mut data = capture_instance(&program, request, atoms)?;
        // Keep source aliases and declaration order in the template. The
        // captured body uses the compiler symbols resolved by the plan.
        if let Some(block) = block {
            data.domain.fixed = block
                .bindings
                .iter()
                .map(|b| format!("{} = {}", b.parameter.name, b.value.name))
                .collect::<Vec<_>>()
                .join(", ");
        }
        emit(&program, data)?;
    }
    Ok(())
}

fn capture_instance(
    program: &CompiledProgram,
    plan: ProofPlan,
    atoms: &[Atom],
) -> Result<Instance> {
    let mut runtime = build_runtime_program(program);
    let anchor = program
        .definitions
        .value(PARAMETERS)
        .ok_or("missing proof signature")?;
    let types: Vec<_> = anchor.params.iter().map(|p| p.ty).collect();
    let ids = Ids { program, types };
    let mut operations = Vec::new();
    for s in plan.subjects.iter().flatten() {
        match s {
            Subject::Type(_, methods) => {
                for (_, t) in methods {
                    operations.push(ids.target(t)?);
                }
            }
            Subject::Function(t) => operations.push(ids.target(t)?),
            Subject::Callback(_) => {}
        }
    }
    for c in &plan.callbacks {
        operations.push(ids.target(&c.provider)?);
    }
    let (root, arguments) = if let Some(t) = &plan.entry {
        ids.target(t)?
    } else {
        operations
            .first()
            .cloned()
            .unwrap_or_else(|| (program.body_of[&anchor.def_id], vec![]))
    };
    let request = capture::ProofInputs {
        arguments,
        operations,
        types: ids.types.clone(),
        parameters: plan.parameters.iter().map(|&i| ids.types[i]).collect(),
    };
    // A law is a logical premise, not a way to bypass ownership checks
    // for a concrete independent invocation.
    if let Some(entry) = &plan.entry {
        let root = if plan.check_call() {
            Some(CHECK_CALL)
        } else if plan.parameters.is_empty() && plan.callbacks.is_empty() {
            Some(entry.name.as_str())
        } else {
            None
        };
        if let Some(name) = root {
            let def = program
                .definitions
                .value(name)
                .ok_or("missing ownership check entry")?;
            crate::driver::analyze_function(program, def.def_id, &Default::default())
                .map_err(|errors| render(errors, &program.sources))?;
        }
    }
    let image = capture::compile_instance(program, &mut runtime, root, &request)?;
    let mut table = SubjectTable {
        ids,
        runtime: &runtime,
        image: &image,
        callbacks: vec![],
    };
    let domain = table.domain(&plan)?;
    let applications = atoms
        .iter()
        .zip(&plan.subjects)
        .map(|(atom, args)| table.application(atom, args))
        .collect::<Result<Vec<_>>>()?;
    let mut branch = String::new();
    for ((ty, marker), value) in plan.cases {
        let ty = ty
            .strip_prefix("<proof:type:")
            .and_then(|s| s.strip_suffix('>'))
            .unwrap_or(&ty);
        let name = marker.rsplit("::").next().unwrap_or(&marker);
        let evidence = match value {
            Some(true) => "has",
            Some(false) => "without",
            None => "erased",
        };
        branch.push_str(&format!(".{ty}_{evidence}_{name}"));
    }
    Ok(Instance {
        branch,
        image,
        domain,
        applications,
    })
}
