//! A closure carries its code and captures through moves, including a
//! coercion to another signature. Assign one tag space to each connected
//! set of signatures that can receive the same closure.

use crate::ids::{BodyId, LocalId, PlaceId, TypeId};
use crate::mir::verify::VerifyContext;
use crate::mir::{
    ArgumentConvention, BodyKind, CallTarget, LocalRole, Operand, Projection, SignatureTable,
    TerminatorKind, TypedBody,
};
use crate::runtime::RuntimeProgram;
use crate::types::{
    as_callable, field_type, variant_payload, Definitions, TypeInterner, TypeKind, TypeSubstitution,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
pub struct Identity {
    pub signature: TypeId,
    pub tag: usize,
}

#[derive(Clone)]
pub struct Implementation {
    pub body: BodyId,
    pub bindings: TypeSubstitution,
    pub fields: Vec<TypeId>,
}

#[derive(Default)]
pub struct Environments {
    implementations: BTreeMap<TypeId, Vec<Implementation>>,
    instances: BTreeMap<BodyId, BTreeMap<TypeSubstitution, Identity>>,
    aliases: BTreeMap<TypeId, TypeId>,
}

/// Closure types name the body and its parameters, but omit the result.
/// Resolve the result in the creator's context before passing a closure
/// through a generic argument. The callee has different type bindings.
pub fn concrete(
    runtime: &mut RuntimeProgram,
    root: TypeId,
    bindings: &TypeSubstitution,
) -> Result<TypeId> {
    concrete_type(
        &mut runtime.types,
        &runtime.bodies,
        &runtime.signatures,
        root,
        bindings,
    )
}

pub fn concrete_type(
    types: &mut TypeInterner,
    bodies: &BTreeMap<BodyId, TypedBody>,
    signatures: &SignatureTable,
    root: TypeId,
    bindings: &TypeSubstitution,
) -> Result<TypeId> {
    // Types form a DAG. Expand each node once and rebuild its parents in
    // postorder. Deeply nested boxes do not require a recursive call stack.
    enum Work {
        Visit(TypeId),
        Finish { original: TypeId, shape: TypeId },
    }
    let mut work = vec![Work::Visit(root)];
    let mut active = BTreeSet::new();
    let mut resolved = BTreeMap::new();
    let mut changed = false;
    while let Some(job) = work.pop() {
        match job {
            Work::Visit(id) => {
                if resolved.contains_key(&id) {
                    continue;
                }
                let shape = match *types.resolve(id) {
                    TypeKind::Parameter(p) => {
                        // Call arguments were already resolved in the caller.
                        let ty = bindings.get(p).unwrap_or(id);
                        changed |= ty != id;
                        resolved.insert(id, ty);
                        continue;
                    }
                    TypeKind::Closure { body, .. } => {
                        changed = true;
                        closure_signature(types, bodies, signatures, body)?
                    }
                    _ => id,
                };
                if !active.insert(id) {
                    return Err("recursive closure signature".into());
                }
                work.push(Work::Finish {
                    original: id,
                    shape,
                });
                match types.resolve(shape) {
                    TypeKind::Function(sig) => {
                        let signature = types.callable(*sig).ok_or("missing callable signature")?;
                        work.push(Work::Visit(signature.result));
                        work.extend(
                            signature
                                .parameters
                                .iter()
                                .map(|p| Work::Visit(p.passing_type)),
                        );
                    }
                    TypeKind::Tuple(items)
                    | TypeKind::GeneratorFrame {
                        arguments: items, ..
                    }
                    | TypeKind::Nominal {
                        arguments: items, ..
                    } => {
                        work.extend(items.iter().copied().map(Work::Visit));
                    }
                    TypeKind::Reference { target, .. }
                    | TypeKind::InlineArray {
                        element: target, ..
                    }
                    | TypeKind::Slice { element: target } => work.push(Work::Visit(*target)),
                    _ => {}
                }
            }
            Work::Finish { original, shape } => {
                active.remove(&original);
                let ty = if changed {
                    rebuild(types, shape, &resolved)?
                } else {
                    shape
                };
                resolved.insert(original, ty);
            }
        }
    }
    Ok(resolved[&root])
}

fn rebuild(
    types: &mut TypeInterner,
    shape: TypeId,
    resolved: &BTreeMap<TypeId, TypeId>,
) -> Result<TypeId> {
    let fields = |items: Vec<TypeId>| items.into_iter().map(|item| resolved[&item]).collect();
    Ok(match types.resolve(shape).clone() {
        TypeKind::Function(id) => {
            let mut signature = types
                .callable(id)
                .ok_or("missing callable signature")?
                .clone();
            for param in &mut signature.parameters {
                param.passing_type = resolved[&param.passing_type];
            }
            types.intern_function_shape(signature.parameters, resolved[&signature.result])
        }
        TypeKind::Tuple(items) => types.tuple(fields(items)),
        TypeKind::GeneratorFrame { body, arguments } => {
            types.generator_frame(body, fields(arguments))
        }
        TypeKind::InlineArray { element, length } => types.inline_array(resolved[&element], length),
        TypeKind::Slice { element } => types.slice(resolved[&element]),
        TypeKind::Reference { mode, target } => types.reference(mode, resolved[&target]),
        TypeKind::Nominal {
            definition,
            arguments,
        } => types.nominal(definition, fields(arguments)),
        _ => shape,
    })
}

fn closure_signature(
    types: &mut TypeInterner,
    bodies: &BTreeMap<BodyId, TypedBody>,
    signatures: &SignatureTable,
    closure: BodyId,
) -> Result<TypeId> {
    let body = bodies.get(&closure).ok_or("missing closure body")?;
    if body.kind != BodyKind::Closure {
        return Err("environment refers to a non-closure body".into());
    }
    let signature = signatures
        .get(body.signature)
        .ok_or("missing closure signature")?;
    let params = signature.parameters.iter().skip(1).cloned().collect();
    Ok(types.intern_function_shape(params, signature.result))
}

impl Environments {
    fn family(&self, mut ty: TypeId) -> TypeId {
        while let Some(&parent) = self.aliases.get(&ty) {
            ty = parent;
        }
        ty
    }

    /// The MIR can move an entire container without visiting its closures.
    /// For example, a function returning never can move into a slot whose
    /// function returns an integer. Both slots must decode its tag alike.
    /// Keep the declared signature on each environment for type checking.
    pub fn link(&mut self, runtime: &RuntimeProgram, reachable: &BTreeSet<TypeId>) {
        let verifier = VerifyContext::new(&runtime.signatures).with_types(&runtime.types);
        for &dst in reachable {
            if !matches!(runtime.types.resolve(dst), TypeKind::Function(_)) {
                continue;
            }
            for &src in self.implementations.keys() {
                if src == dst || !verifier.store_type_compatible(dst, src, None) {
                    continue;
                }
                let (a, b) = (self.family(src), self.family(dst));
                if a != b {
                    self.aliases.insert(a.max(b), a.min(b));
                }
            }
        }
        if self.aliases.is_empty() {
            return;
        }
        for (signature, entries) in std::mem::take(&mut self.implementations) {
            let family = self.family(signature);
            let table = self.implementations.entry(family).or_default();
            for entry in entries {
                let tag = table.len();
                self.instances
                    .entry(entry.body)
                    .or_default()
                    .insert(entry.bindings.clone(), Identity { signature, tag });
                table.push(entry);
            }
        }
    }

    // Empty arrays and inactive variants can mention a function signature
    // with no constructed closure. Such a layout has no valid runtime tag.
    pub fn implementations(&self, ty: TypeId) -> &[Implementation] {
        self.implementations
            .get(&self.family(ty))
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    pub fn identity(&self, body: BodyId, bindings: &TypeSubstitution) -> Result<Identity> {
        self.instances
            .get(&body)
            .and_then(|map| map.get(bindings))
            .copied()
            .ok_or_else(|| format!("missing environment for closure {body}"))
    }

    /// The closure keeps the bindings of its creator. Its first parameter
    /// is a hidden environment reference, outside the source signature.
    pub fn register(
        &mut self,
        runtime: &mut RuntimeProgram,
        closure: BodyId,
        bindings: &TypeSubstitution,
        ty: TypeId,
        fields: Vec<TypeId>,
    ) -> Result<()> {
        let signature = closure_signature(
            &mut runtime.types,
            &runtime.bodies,
            &runtime.signatures,
            closure,
        )?;
        let signature = concrete(runtime, signature, bindings)?;
        let types = &runtime.types;
        // Function adapters can inhabit a wider return type or accept a
        // wider parameter type. Their tags belong to the destination layout.
        let signature = match types.resolve(ty) {
            TypeKind::Closure { body, .. } if *body == closure => signature,
            TypeKind::Function(_)
                if VerifyContext::new(&runtime.signatures)
                    .with_types(types)
                    .store_type_compatible(ty, signature, None) =>
            {
                ty
            }
            _ => return Err("closure destination does not match its signature".into()),
        };
        let instances = self.instances.entry(closure).or_default();
        let implementations = self.implementations.entry(signature).or_default();
        if let Some(old) = instances.get(bindings) {
            if old.signature != signature || implementations[old.tag].fields != fields {
                return Err("inconsistent capture types for a closure".into());
            }
            return Ok(());
        }
        let tag = implementations.len();
        implementations.push(Implementation {
            body: closure,
            bindings: bindings.clone(),
            fields,
        });
        instances.insert(bindings.clone(), Identity { signature, tag });
        Ok(())
    }

    /// Resolve the type of each hidden environment parameter and temporary.
    pub fn ports(
        &self,
        runtime: &mut RuntimeProgram,
        defs: &Definitions,
        body: &TypedBody,
        bindings: &TypeSubstitution,
    ) -> Result<BTreeMap<LocalId, TypeId>> {
        let mut ports = BTreeMap::new();
        for (local, decl) in body.iter_locals() {
            if decl.role == LocalRole::Environment {
                ports.insert(local, self.identity(body.id, bindings)?.signature);
            }
        }
        for (_, block) in body.iter_blocks() {
            let TerminatorKind::Call {
                target: CallTarget::Callable(place),
                arguments,
                ..
            } = &block.terminator.kind
            else {
                continue;
            };
            let env = arguments
                .first()
                .filter(|arg| arg.convention == ArgumentConvention::CallableEnvironment)
                .and_then(|arg| arg.operand.as_local())
                .ok_or("missing callable environment")?;
            let ty = place_type(runtime, defs, body, bindings, *place)?;
            let ty = concrete(runtime, ty, bindings)?;
            if ports.insert(env, ty).is_some_and(|old| old != ty) {
                return Err("incompatible callable environments share one temporary".into());
            }
        }
        Ok(ports)
    }

    pub fn captures(
        runtime: &mut RuntimeProgram,
        body: &TypedBody,
        bindings: &TypeSubstitution,
        operands: &[Operand],
    ) -> Result<Vec<TypeId>> {
        operands
            .iter()
            .map(|arg| {
                let ty = match *arg {
                    Operand::Local(id) => body.local_type(id).copied(),
                    Operand::Constant(id) => runtime
                        .constants
                        .get(id)
                        .and_then(|c| c.type_id(&runtime.types)),
                }
                .ok_or("missing closure capture type")?;
                concrete(runtime, ty, bindings)
            })
            .collect()
    }

    /// Indirect calls put the environment before the source parameters.
    pub fn permits_vacancy(
        &self,
        runtime: &mut RuntimeProgram,
        defs: &Definitions,
        body: &TypedBody,
        bindings: &TypeSubstitution,
        target: &CallTarget,
        index: usize,
    ) -> Result<bool> {
        let parameter = match target {
            CallTarget::Direct(id) | CallTarget::GeneratorConstructor(id) => runtime
                .body(*id)
                .and_then(|callee| runtime.signatures.get(callee.signature))
                .and_then(|sig| sig.parameters.get(index)),
            CallTarget::Callable(place) => {
                let ty = place_type(runtime, defs, body, bindings, *place)?;
                let ty = concrete(runtime, ty, bindings)?;
                as_callable(&runtime.types, ty)
                    .and_then(|sig| sig.parameters.get(index.checked_sub(1)?))
            }
            _ => None,
        };
        Ok(parameter.is_some_and(|p| p.permits_vacancy_on_error))
    }
}

pub fn place_type(
    runtime: &mut RuntimeProgram,
    defs: &Definitions,
    body: &TypedBody,
    bindings: &TypeSubstitution,
    id: PlaceId,
) -> Result<TypeId> {
    let path = body.place(id).ok_or("missing callable place")?;
    let local = body.local(path.base).ok_or("missing callable local")?;
    let (base, steps) = match (local.role, path.projections.as_slice()) {
        (
            LocalRole::Environment,
            [Projection::Dereference, Projection::TupleField(i), rest @ ..],
        ) => {
            let capture = defs
                .closure_capture_type(body.id, *i)
                .ok_or_else(|| format!("missing capture {i} in {}", body.id))?;
            (capture, rest)
        }
        (_, steps) => (local.ty, steps),
    };
    // A generic field can introduce a function signature that has never
    // been interned. Instantiate each owner before projecting its members.
    let types = &mut runtime.types;
    let mut ty = types.substitute(base, bindings);
    for step in steps {
        ty = match *step {
            Projection::Field(field) => {
                let subst = runtime
                    .layouts
                    .bindings(types, ty)
                    .map_err(|e| e.to_string())?;
                field_type(defs, types, ty, field, &subst).map_err(|e| e.to_string())?
            }
            Projection::VariantPayload(tag, i) => {
                let subst = runtime
                    .layouts
                    .bindings(types, ty)
                    .map_err(|e| e.to_string())?;
                *variant_payload(defs, types, ty, tag, &subst)
                    .map_err(|e| e.to_string())?
                    .get(i as usize)
                    .ok_or("missing callable variant payload")?
            }
            _ => crate::analysis::prepare::projected_value_type(types, defs, ty, step)
                .ok_or_else(|| format!("invalid callable projection {step:?} in {}", body.id))?,
        }
    }
    Ok(ty)
}
