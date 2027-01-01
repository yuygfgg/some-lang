//! Translate the checked call graph directly into Lean values.
//! The entry is body zero. Direct calls allocate the remaining indices
//! in discovery order, including calls on untested control-flow paths.

use crate::ids::{BodyId, ConstantId, PlaceId, SourceRef, Span, TypeId};
use crate::lean::abi::{self as lean, list, nat, string, Owned};
use crate::lean::callable::{concrete, Environments};
use crate::lean::layout::{LayoutPath, Layouts};
use crate::mir::{
    AggregateKind, ArgumentConvention, BodyKind, CallTarget, Constant, LocalRole, NumericType,
    Operand, Operation, OperationKind as Op, Projection, TerminatorKind as Term, TypedBody,
};
use crate::runtime::RuntimeProgram;
use crate::source::SourceMap;
use crate::types::ffi::{ForeignParam, ForeignSignature};
use crate::types::{
    Definitions, FloatType, IntType, RefMode, TypeKind, TypeSubstitution, ValueDef,
};
use crate::CompiledProgram;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

type Result<T> = std::result::Result<T, String>;

pub(super) fn display_name((prefix, name): (&str, &str)) -> String {
    if prefix.is_empty() {
        return name.to_owned();
    }
    let module = Path::new(prefix)
        .file_stem()
        .and_then(|n| n.to_str())
        .unwrap_or(prefix);
    format!("{module}::{name}")
}

pub fn select(program: &CompiledProgram, selector: &str) -> Result<crate::ids::DefId> {
    if selector == "main" {
        return program
            .entry_main()
            .map(|v| v.def_id)
            .ok_or_else(|| "no main function in the entry module".into());
    }
    // An unqualified entry declaration takes precedence over imports.
    // Qualified names can also be exact compiler symbols.
    let qualified = selector.contains("::");
    let entry = if qualified {
        None
    } else {
        program.entry_value(selector)
    };
    if let Some(def) = entry.or_else(|| program.definitions.value(selector)) {
        if program.body_of.contains_key(&def.def_id) {
            return Ok(def.def_id);
        }
    }
    // A source function and an interface implementation can have the same
    // written identifier. Keep the declared function selectable by name.
    let mut declarations = Vec::new();
    let mut instances = Vec::new();
    for (&def, &body) in &program.body_of {
        let Some((prefix, name)) = program.function_name(body) else {
            continue;
        };
        if name != selector && (!qualified || display_name((prefix, name)) != selector) {
            continue;
        }
        if program
            .module_value(prefix, name)
            .is_some_and(|value| value.def_id == def)
        {
            declarations.push(def);
        } else {
            instances.push(def);
        }
    }
    let candidates = if declarations.is_empty() {
        instances
    } else {
        declarations
    };
    match candidates.as_slice() {
        [id] => Ok(*id),
        [] => Err(format!("unknown MIR function `{selector}`")),
        _ => Err(format!(
            "ambiguous function `{selector}`, select a qualified name or a non-generic wrapper"
        )),
    }
}

/// Instances have concrete arguments. A layout summary can erase arguments
/// behind indirection and cannot identify an executable instance.
pub type Instances = BTreeMap<BodyId, BTreeMap<TypeSubstitution, usize>>;
type Instance = (BodyId, TypeSubstitution);

pub struct Captured {
    pub value: Owned<lean::Image>,
    pub entry: BodyId,
    pub indices: Instances,
    pub layouts: Layouts,
}

pub fn compile(
    program: &CompiledProgram,
    runtime: &mut RuntimeProgram,
    root: BodyId,
) -> Result<Captured> {
    build(program, runtime, root, false, &Default::default())
}

pub fn compile_for_proof(
    program: &CompiledProgram,
    runtime: &mut RuntimeProgram,
    root: BodyId,
) -> Result<Captured> {
    build(program, runtime, root, true, &Default::default())
}

/// A proof may bind operations that the entry does not call directly.
/// Register them before discovery, so the same body reached by a call
/// and by a law receives exactly one identity.
#[derive(Default)]
pub(super) struct ProofInputs {
    pub parameters: Vec<TypeId>,
    pub arguments: Vec<TypeId>,
    pub types: Vec<TypeId>,
    pub operations: Vec<(BodyId, Vec<TypeId>)>,
}

pub(super) fn compile_instance(
    program: &CompiledProgram,
    runtime: &mut RuntimeProgram,
    root: BodyId,
    inputs: &ProofInputs,
) -> Result<Captured> {
    build(program, runtime, root, true, inputs)
}

fn build(
    program: &CompiledProgram,
    runtime: &mut RuntimeProgram,
    root: BodyId,
    proof: bool,
    inputs: &ProofInputs,
) -> Result<Captured> {
    let externals: BTreeMap<_, _> = program
        .foreign_functions()
        .map(|(id, binding, def)| (id, (binding.symbol.as_str(), def)))
        .collect();
    let mut graph = Graph {
        program: runtime,
        sources: &program.sources,
        definitions: &program.definitions,
        layouts: Layouts::new(&program.definitions)?,
        hooks: BTreeMap::new(),
        generators: BTreeMap::new(),
        order: Vec::new(),
        indices: BTreeMap::new(),
    };
    graph.layouts.reserve_parameters(&inputs.parameters);
    graph.index(root, &inputs.arguments)?;
    for &(id, ref args) in &inputs.operations {
        graph.index(id, args)?;
    }
    for &id in &inputs.types {
        graph.layouts.ty(&graph.program.types, id)?;
    }
    let by_id: BTreeMap<_, _> = program.bodies.iter().map(|b| (b.id, b)).collect();
    let mut constructors = graph.discover(program, &by_id)?;
    let mut bodies = Vec::new();
    let mut sources = Vec::new();
    let mut closures = 0;
    while let Some((id, bindings)) = graph.order.get(bodies.len()).cloned() {
        let body = by_id.get(&id).ok_or_else(|| format!("missing {id}"))?;
        let name = if body.kind == BodyKind::Closure {
            let name = format!("closure{closures}");
            closures += 1;
            name
        } else {
            program
                .function_name(id)
                .map(display_name)
                .unwrap_or_else(|| id.to_string())
        };
        let (code, info) = if let Some(&(symbol, def)) = externals.get(&id) {
            if !proof {
                return Err(format!(
                    "cannot execute a foreign implementation in Lean: {name}"
                ));
            }
            graph.external(symbol, def, &name)?
        } else {
            graph.body(body, &bindings, &name)?
        };
        bodies.push(code);
        sources.push(info);
        // A closure can contain assertions even when no call reaches it.
        // Append these instances after all targets of the executable graph
        // so that an unused constructor cannot renumber the existing code.
        if bodies.len() == graph.order.len() {
            for (id, bindings) in constructors.drain(..) {
                graph.enqueue(id, bindings);
            }
        }
    }
    let mut destructors = Vec::new();
    for (ty, hook) in graph.hooks {
        let ty = graph.layouts.ty(&graph.program.types, ty)?;
        destructors.push(lean::destructor(ty, nat(hook)));
    }
    let Graph {
        mut layouts,
        generators,
        indices,
        ..
    } = graph;
    let (layout_values, resources) = layouts.build(
        &mut runtime.types,
        &runtime.layouts,
        &program.definitions,
        &generators,
    )?;
    let prelude = runtime.prelude();
    let option = prelude.option.ok_or("missing Option declaration")?;
    let result = prelude.result.ok_or("missing Result declaration")?;
    let parse = prelude.parse_i64.ok_or("missing ParseError declaration")?;
    let tags = lean::tags(
        nat(option.some_variant.index()),
        nat(option.none_variant.index()),
        nat(result.ok_variant.index()),
        nat(result.err_variant.index()),
        nat(parse.invalid_variant.index()),
        nat(result.layout_source_mismatch.index()),
        nat(result.layout_mismatch.index()),
        nat(result.layout_incomplete_coverage.index()),
    );
    Ok(Captured {
        value: lean::capture(
            list(bodies.into_iter()),
            list(sources.into_iter()),
            layout_values,
            layouts.names(&runtime.types, &program.definitions),
            layouts.variant_names(&runtime.types, &program.definitions),
            list(destructors.into_iter()),
            resources,
            tags,
        ),
        entry: root,
        indices,
        layouts,
    })
}

struct Graph<'a> {
    program: &'a mut RuntimeProgram,
    definitions: &'a Definitions,
    sources: &'a SourceMap,
    layouts: Layouts,
    hooks: BTreeMap<TypeId, usize>,
    generators: BTreeMap<TypeId, usize>,
    order: Vec<Instance>,
    indices: Instances,
}

impl Graph<'_> {
    fn bindings(&self, id: BodyId, args: &[TypeId]) -> Result<TypeSubstitution> {
        for &ty in args {
            self.layouts
                .check_type(&self.program.types, self.definitions, ty)?;
        }
        self.program
            .body_bindings(id, args)
            .map_err(|e| e.to_string())
    }

    fn enqueue(&mut self, id: BodyId, bindings: TypeSubstitution) -> usize {
        let table = self.indices.entry(id).or_default();
        *table.entry(bindings.clone()).or_insert_with(|| {
            self.order.push((id, bindings));
            self.order.len() - 1
        })
    }

    fn index(&mut self, id: BodyId, args: &[TypeId]) -> Result<usize> {
        let bindings = self.bindings(id, args)?;
        Ok(self.enqueue(id, bindings))
    }

    /// Find each constructed environment before assigning body numbers.
    /// An erased function parameter can be called before a later block
    /// supplies another implementation. The second pass visits callees
    /// in terminator order, including every target of an indirect call.
    fn discover(
        &mut self,
        program: &CompiledProgram,
        bodies: &BTreeMap<BodyId, &TypedBody>,
    ) -> Result<Vec<Instance>> {
        let mut seen = BTreeSet::new();
        let mut visited_types = BTreeSet::new();
        let mut inline_types = BTreeSet::new();
        let mut remaining = crate::analysis::SpecializationLimits::default().max_states;
        let mut queue = VecDeque::from(self.order.clone());
        while let Some((id, bindings)) = queue.pop_front() {
            if !seen.insert((id, bindings.clone())) {
                continue;
            }
            // A generic cycle can add another Box on every call. Charge
            // concrete argument depths to the specialization graph only.
            // A deeply nested value in a single body is not a call cycle.
            for (_, ty) in bindings.iter() {
                let depth = self
                    .layouts
                    .check_type(&self.program.types, self.definitions, ty)?;
                remaining = remaining
                    .checked_sub(depth)
                    .ok_or("concrete call graph exceeds the specialization budget")?;
            }
            let body = bodies.get(&id).ok_or_else(|| format!("missing {id}"))?;
            if self.program.is_foreign_body(id) {
                // A callback that returns never can flow into a wider ABI
                // parameter. Link both signatures even when the wider one
                // occurs only here. Ignore the ownership model's instructions.
                let signature = self
                    .program
                    .signatures
                    .get(body.signature)
                    .ok_or("missing foreign signature")?;
                for param in &signature.parameters {
                    let ty = param.passing_type;
                    if matches!(self.program.types.resolve(ty), TypeKind::Function(_)) {
                        visited_types.insert(ty);
                    }
                }
                continue;
            }
            // Every produced aggregate has either local storage (including
            // parameters and call results) or a projected construction site.
            // Copy, move and handle operations transfer existing values.
            // Treat each producer as a fresh root, even if another body
            // already mentioned its type behind a recursive handle.
            let mut types = Vec::new();
            for (_, local) in body.iter_locals() {
                let ty = concrete(self.program, local.ty, &bindings)?;
                types.push((ty, LayoutPath::default()));
            }
            for (_, block) in body.iter_blocks() {
                for op in &block.operations {
                    let Op::Construct { destination, .. } = op.kind else {
                        continue;
                    };
                    if body.place(destination).is_some_and(|p| p.is_direct()) {
                        continue;
                    }
                    let ty = super::callable::place_type(
                        self.program,
                        self.definitions,
                        body,
                        &bindings,
                        destination,
                    )
                    .map_err(|e| self.at(op.source, &e))?;
                    types.push((
                        concrete(self.program, ty, &bindings)?,
                        LayoutPath::default(),
                    ));
                }
            }
            // Destructors and generators can be reached through a value
            // even when the current function contains no direct call to them.
            while let Some((ty, mut path)) = types.pop() {
                // Revisit an indirect shape once if it also occurs inline.
                // A partially initialized record can create its inline
                // fields without a separate Construct for each field.
                let promote = path.inline() && inline_types.insert(ty);
                if (!promote && visited_types.contains(&ty))
                    || !self
                        .layouts
                        .expand(&self.program.types, self.definitions, ty, &mut path)?
                {
                    continue;
                }
                visited_types.insert(ty);
                let child = |id| (id, path.clone());
                match self.program.types.resolve(ty).clone() {
                    TypeKind::GeneratorFrame { body, arguments } => {
                        let index = self.index(body, &arguments)?;
                        self.generators.insert(ty, index);
                        queue.push_back(self.order[index].clone());
                    }
                    TypeKind::Nominal {
                        definition,
                        arguments,
                    } => {
                        if let Some(hook) = self.definitions.destructor(definition) {
                            let index = self.index(program.body_of[&hook], &arguments)?;
                            self.hooks.insert(ty, index);
                            queue.push_back(self.order[index].clone());
                        }
                        if self
                            .definitions
                            .type_def(definition)
                            .and_then(|d| d.builtin())
                            .is_some()
                        {
                            types.extend(arguments.into_iter().map(child));
                            continue;
                        }
                        let tables = &self.program.layouts;
                        let subst = tables
                            .bindings(&self.program.types, ty)
                            .map_err(|e| e.to_string())?;
                        if let Some(record) = tables.record(definition) {
                            types.extend(
                                record
                                    .fields
                                    .iter()
                                    .map(|f| child(self.program.types.substitute(f.ty, &subst))),
                            );
                        } else if let Some(variants) = self
                            .definitions
                            .type_def(definition)
                            .and_then(|d| d.variants())
                        {
                            for v in variants {
                                let layout =
                                    tables.variant(v.id).ok_or("missing variant layout")?;
                                types.extend(
                                    layout
                                        .payload
                                        .iter()
                                        .map(|t| child(self.program.types.substitute(*t, &subst))),
                                );
                            }
                        }
                    }
                    TypeKind::Tuple(items) => types.extend(items.into_iter().map(child)),
                    TypeKind::Reference { target, .. } => types.push(child(target)),
                    TypeKind::InlineArray { element, .. } | TypeKind::Slice { element } => {
                        types.push(child(element))
                    }
                    _ => {}
                }
            }
            for (_, block) in body.iter_blocks() {
                for op in &block.operations {
                    let Op::Construct {
                        kind: AggregateKind::ClosureEnvironment { body: closure },
                        ref fields,
                        destination,
                    } = op.kind
                    else {
                        continue;
                    };
                    let ty = super::callable::place_type(
                        self.program,
                        self.definitions,
                        body,
                        &bindings,
                        destination,
                    )?;
                    let captures = Environments::captures(self.program, body, &bindings, fields)
                        .map_err(|e| self.at(op.source, &e))?;
                    self.layouts
                        .environments
                        .register(self.program, closure, &bindings, ty, captures)
                        .map_err(|e| self.at(op.source, &e))?;
                    queue.push_back((closure, bindings.clone()));
                }
                if let Term::Call {
                    target: CallTarget::Direct(next) | CallTarget::GeneratorConstructor(next),
                    ref type_arguments,
                    ..
                } = block.terminator.kind
                {
                    let args: Vec<_> = type_arguments
                        .iter()
                        .map(|&ty| concrete(self.program, ty, &bindings))
                        .collect::<Result<_>>()?;
                    let subst = self
                        .bindings(next, &args)
                        .map_err(|e| self.at(block.terminator.source, &e))?;
                    queue.push_back((next, subst));
                }
            }
        }
        self.layouts.environments.link(self.program, &visited_types);
        Ok(seen
            .into_iter()
            .filter(|(id, _)| bodies[id].kind == BodyKind::Closure)
            .collect())
    }

    fn location(&self, source: SourceRef) -> Owned<lean::Location> {
        let (file, line, column) = self.position(source.primary);
        lean::location(string(file), nat(line), nat(column))
    }

    fn position(&self, span: Span) -> (&str, usize, usize) {
        let span = self.sources.original_span(span);
        let file = self.sources.file_name(span.file).unwrap_or("<generated>");
        match self.sources.line_col(span.file, span.start) {
            Some(p) => (file, p.display_line() as usize, p.display_column() as usize),
            None => (file, 0, 0),
        }
    }

    fn at(&self, source: SourceRef, message: &str) -> String {
        let (file, line, column) = self.position(source.primary);
        format!("{file}:{line}:{column}: {message}")
    }

    /// Capture only the declared ABI and callback targets. None of the
    /// instructions in an ownership model can enter an assertion theorem.
    fn external(
        &mut self,
        symbol: &str,
        def: &ValueDef,
        name: &str,
    ) -> Result<(Owned<lean::Body>, Owned<lean::BodyInfo>)> {
        let signature = ForeignSignature::from_value(&self.program.types, self.definitions, def)?;
        let mut types = Vec::new();
        let mut callbacks = Vec::new();
        for (i, param) in signature.parameters.iter().enumerate() {
            let ty = def.params[i].ty;
            types.push(self.layouts.ty(&self.program.types, ty)?);
            if matches!(param, ForeignParam::Callback { .. }) {
                callbacks.push(lean::ffi_targets(
                    nat(i),
                    self.targets(ty, &TypeSubstitution::new())?,
                ));
            }
        }
        let body = lean::ffi_body(
            string(symbol),
            super::foreign::signature(&signature),
            list(callbacks.into_iter()),
            list(types.into_iter()),
            self.layouts.ty(&self.program.types, def.result)?,
        );
        let info = lean::body_info(
            string(name),
            list(std::iter::empty()),
            list(std::iter::empty()),
            list(std::iter::empty()),
            list(std::iter::empty()),
        );
        Ok((body, info))
    }

    fn body(
        &mut self,
        body: &TypedBody,
        bindings: &TypeSubstitution,
        name: &str,
    ) -> Result<(Owned<lean::Body>, Owned<lean::BodyInfo>)> {
        if !matches!(
            body.kind,
            BodyKind::Function | BodyKind::Closure | BodyKind::Generator
        ) {
            return Err(format!("expected a function, found {name}"));
        }
        let ports =
            self.layouts
                .environments
                .ports(self.program, self.definitions, body, bindings)?;
        let signature = self
            .program
            .signatures
            .get(body.signature)
            .ok_or("missing MIR signature")?
            .clone();
        let mut params = signature.parameters.iter();
        let mut locals = Vec::new();
        let mut locations = Vec::new();
        let mut labels = Vec::new();
        for (slot, decl) in body.iter_locals() {
            let ty = if let Some(&target) = ports.get(&slot) {
                lean::type_ref(
                    RefMode::Exclusive.into(),
                    self.layouts.ty(&self.program.types, target)?,
                    false.into(),
                )
            } else {
                let concrete = concrete(self.program, decl.ty, bindings)?;
                self.layouts
                    .ty(&self.program.types, concrete)
                    .map_err(|e| self.at(decl.source, &e))?
            };
            let local = match decl.role {
                LocalRole::Environment | LocalRole::Parameter => {
                    let contract = params.next().ok_or("missing parameter contract")?;
                    if contract.permits_vacancy_on_error {
                        let prelude = self.program.prelude();
                        let result = self.program.types.substitute(signature.result, bindings);
                        let result_id = match self.program.types.resolve(result) {
                            TypeKind::Nominal { definition, .. } => Some(*definition),
                            _ => None,
                        };
                        let err = prelude
                            .result
                            .filter(|_| {
                                result_id.is_some() && result_id == prelude.result_definition
                            })
                            .ok_or_else(|| {
                                self.at(decl.source, "vacant parameter requires Result")
                            })?
                            .err_variant;
                        lean::vacant_parameter(ty, nat(err.index()))
                    } else {
                        lean::parameter(ty)
                    }
                }
                LocalRole::Binding => lean::binding_local(ty),
                LocalRole::Temporary => lean::temporary(ty),
                LocalRole::Return => lean::return_local(ty),
                LocalRole::Frame => lean::binding_local(ty),
            };
            locals.push(local);
            locations.push(self.location(decl.source));
            // Lowering records the identifier span for each written binding.
            // Keep the expanded spelling separate from its original location.
            if matches!(decl.role, LocalRole::Parameter | LocalRole::Binding) {
                if let Some(name) = self.sources.span_text(decl.source.primary) {
                    if !name.is_empty() && name != "_" {
                        labels.push(lean::binding(string(name), nat(slot.index())));
                    }
                }
            }
        }
        let mut blocks = Vec::new();
        let mut points = Vec::new();
        for (_, block) in body.iter_blocks() {
            let mut ops = Vec::new();
            let mut spans = Vec::new();
            for op in &block.operations {
                ops.push(
                    self.operation(body, op, bindings)
                        .map_err(|e| self.at(op.source, &e))?,
                );
                spans.push(self.location(op.source));
            }
            let term = &block.terminator;
            let end = self
                .terminator(body, &term.kind, bindings)
                .map_err(|e| self.at(term.source, &e))?;
            spans.push(self.location(term.source));
            blocks.push(lean::block(list(ops.into_iter()), end));
            points.push(list(spans.into_iter()));
        }
        let (order, headers) = crate::mir::flow_order(body);
        let loops = order
            .into_iter()
            .filter(|id| headers.contains(id))
            .map(|id| nat(id.index()));
        let body = lean::body(
            list(locals.into_iter()),
            nat(body.entry.index()),
            nat(body.return_local.index()),
            list(blocks.into_iter()),
        );
        let info = lean::body_info(
            string(name),
            list(locations.into_iter()),
            list(labels.into_iter()),
            list(points.into_iter()),
            list(loops),
        );
        Ok((body, info))
    }

    fn constant(&self, id: ConstantId) -> Result<Owned<lean::Value>> {
        Ok(
            match *self
                .program
                .constants
                .get(id)
                .ok_or("missing MIR constant")?
            {
                Constant::Bool(v) => lean::value_bool(v.into()),
                Constant::ByteString { .. } => {
                    let bytes = self
                        .program
                        .constants
                        .bytes(id)
                        .ok_or("missing byte string")?;
                    let fields = bytes.iter().rfold(lean::fields_nil(), |rest, &byte| {
                        lean::fields_present(lean::value_int(IntType::U8.into(), byte.into()), rest)
                    });
                    lean::frozen_slice(lean::type_int(IntType::U8.into()), fields)
                }
                Constant::Unit => lean::value_unit(),
                Constant::Int { ty, bits } => {
                    let Some(TypeKind::Integer(t)) = self.program.types.get(ty) else {
                        return Err("invalid integer constant type".into());
                    };
                    lean::value_int((*t).into(), bits as u64)
                }
                Constant::Float32Bits(bits) => {
                    lean::value_float(FloatType::F32.into(), bits.into())
                }
                Constant::Float64Bits(bits) => lean::value_float(FloatType::F64.into(), bits),
            },
        )
    }

    fn operand(&self, input: Operand) -> Result<Owned<lean::Operand>> {
        Ok(match input {
            Operand::Local(l) => lean::operand_local(nat(l.index())),
            Operand::Constant(id) => lean::operand_constant(self.constant(id)?),
        })
    }

    fn operation(
        &self,
        body: &TypedBody,
        op: &Operation,
        bindings: &TypeSubstitution,
    ) -> Result<Owned<lean::Op>> {
        let place = |p| self.place(body, bindings, p);
        let claims = || {
            list(op.assumptions.iter().map(|claim| {
                lean::assumption(
                    claim.kind.into(),
                    list(claim.anchors.iter().map(|id| nat(id.index()))),
                )
            }))
        };
        Ok(match op.kind {
            Op::ProofStart { site, .. } => lean::proof_start(nat(site.index())),
            Op::ProofAssert { site, condition } => {
                lean::proof_assert(nat(site.index()), self.operand(condition)?)
            }
            Op::StorageLive(l) => lean::storage_live(nat(l.index())),
            Op::StorageDead(l) => lean::storage_dead(nat(l.index())),
            Op::CheckPlace(p) => lean::check_place(place(p)?),
            Op::Constant { value, destination } => {
                lean::constant(self.constant(value)?, place(destination)?)
            }
            Op::Copy {
                source,
                destination,
            }
            | Op::Move {
                source,
                destination,
            } => {
                let take = matches!(op.kind, Op::Move { .. });
                let src = place(source)?;
                let dst = place(destination)?;
                if !op.assumptions.is_empty() {
                    lean::assumed_read(claims(), take.into(), src, dst)
                } else if take {
                    lean::move_value(src, dst)
                } else {
                    lean::copy(src, dst)
                }
            }
            Op::Unary {
                op,
                argument,
                destination,
            } => lean::unary(op.into(), self.operand(argument)?, place(destination)?),
            Op::Binary {
                op,
                left,
                right,
                destination,
            } => lean::binary(
                op.into(),
                self.operand(left)?,
                self.operand(right)?,
                place(destination)?,
            ),
            Op::Convert {
                argument,
                target,
                destination,
            } => {
                let ty = match target {
                    NumericType::Integer(t) => lean::num_int(t.into()),
                    NumericType::Float(t) => lean::num_float(t.into()),
                };
                lean::convert(self.operand(argument)?, ty, place(destination)?)
            }
            Op::Store {
                destination,
                incoming,
            } => lean::store(nat(destination.index()), self.operand(incoming)?),
            Op::Drop { target, reason } => lean::drop_value(place(target)?, reason.into()),
            Op::Cleanup { set, reason } => {
                let data = self
                    .program
                    .cleanup_set(set)
                    .filter(|s| s.body == body.id)
                    .ok_or("invalid MIR cleanup set")?;
                let roots = data
                    .roots
                    .iter()
                    .copied()
                    .map(|p| slot(body, p))
                    .collect::<Result<Vec<_>>>()?;
                lean::cleanup(list(roots.into_iter()), reason.into())
            }
            Op::Construct {
                ref kind,
                ref fields,
                destination,
            } => {
                let tag = match *kind {
                    AggregateKind::Tuple(_)
                    | AggregateKind::Array { .. }
                    | AggregateKind::Box(_)
                    | AggregateKind::InlineArray { .. }
                    | AggregateKind::Record(_) => lean::no_tag(),
                    AggregateKind::Variant(id, _) => lean::tag(nat(id.index())),
                    AggregateKind::ClosureEnvironment { body: closure } => {
                        let selected = self.layouts.environments.identity(closure, bindings)?;
                        lean::tag(nat(selected.tag))
                    }
                };
                let args = fields
                    .iter()
                    .map(|&arg| self.operand(arg))
                    .collect::<Result<Vec<_>>>()?;
                lean::construct(tag, list(args.into_iter()), place(destination)?)
            }
            Op::Borrow {
                source,
                mode,
                destination,
            } => {
                if op.assumptions.is_empty() {
                    lean::borrow(mode.into(), place(source)?, place(destination)?)
                } else {
                    lean::assumed_borrow(claims(), mode.into(), place(source)?, place(destination)?)
                }
            }
        })
    }

    fn targets(
        &mut self,
        ty: TypeId,
        bindings: &TypeSubstitution,
    ) -> Result<lean::List<lean::Nat>> {
        let ty = concrete(self.program, ty, bindings)?;
        if !matches!(self.program.types.resolve(ty), TypeKind::Function(_)) {
            return Err("expected a callable target".into());
        }
        let implementations = self.layouts.environments.implementations(ty).to_vec();
        // Number instances in tag order before the reverse traversal that
        // constructs the Lean list.
        let ids: Vec<_> = implementations
            .into_iter()
            .map(|imp| nat(self.enqueue(imp.body, imp.bindings)))
            .collect();
        Ok(list(ids.into_iter()))
    }

    fn terminator(
        &mut self,
        body: &TypedBody,
        term: &Term,
        bindings: &TypeSubstitution,
    ) -> Result<Owned<lean::Term>> {
        Ok(match *term {
            Term::Goto(b) => lean::goto_block(nat(b.index())),
            Term::Branch {
                condition,
                then_block,
                else_block,
            } => lean::branch(
                self.operand(condition)?,
                nat(then_block.index()),
                nat(else_block.index()),
            ),
            Term::Return => lean::ret(),
            Term::Abort => lean::abort(),
            Term::Unreachable => lean::unreachable(),
            Term::Call {
                ref target,
                ref arguments,
                destination,
                continuation,
                ref type_arguments,
                ..
            } => {
                let type_arguments: Vec<_> = type_arguments
                    .iter()
                    .map(|&ty| concrete(self.program, ty, bindings))
                    .collect::<Result<_>>()?;
                let mut args = Vec::new();
                for (index, arg) in arguments.iter().enumerate() {
                    match arg.convention {
                        ArgumentConvention::Value | ArgumentConvention::Reference(_) => {}
                        ArgumentConvention::Vacant => {
                            if !self.layouts.environments.permits_vacancy(
                                self.program,
                                self.definitions,
                                body,
                                bindings,
                                target,
                                index,
                            )? {
                                return Err(format!("argument {index} cannot be vacant"));
                            }
                        }
                        ArgumentConvention::CallableEnvironment => {
                            if index != 0 || !matches!(target, CallTarget::Callable(_)) {
                                return Err("misplaced callable environment".into());
                            }
                        }
                    }
                    args.push(self.operand(arg.operand)?);
                }
                let dst = slot(body, destination)?;
                let next = nat(continuation.index());
                let target = match target {
                    CallTarget::Direct(id) => lean::direct(nat(self.index(*id, &type_arguments)?)),
                    CallTarget::Callable(callee) => {
                        let ty = super::callable::place_type(
                            self.program,
                            self.definitions,
                            body,
                            bindings,
                            *callee,
                        )?;
                        lean::invoke(
                            self.place(body, bindings, *callee)?,
                            self.targets(ty, bindings)?,
                        )
                    }
                    CallTarget::Intrinsic(id) => {
                        let kind = self
                            .program
                            .intrinsic_kind(*id)
                            .ok_or("unknown intrinsic")?;
                        lean::intrinsic(lean::builtin(kind)?)
                    }
                    CallTarget::GeneratorConstructor(id) => {
                        lean::generator_constructor(nat(self.index(*id, &type_arguments)?))
                    }
                    CallTarget::GeneratorResume { frame } => {
                        lean::generator_resume(self.place(body, bindings, *frame)?)
                    }
                    CallTarget::Spawn | CallTarget::SpawnIn => {
                        let work = arguments
                            .last()
                            .and_then(|arg| arg.operand.as_local())
                            .and_then(|id| body.local_type(id))
                            .ok_or("spawn requires a callable")?;
                        let targets = self.targets(*work, bindings)?;
                        if matches!(target, CallTarget::Spawn) {
                            lean::spawn(targets)
                        } else {
                            lean::spawn_in(targets)
                        }
                    }
                    CallTarget::Join => lean::join(),
                };
                lean::call(target, list(args.into_iter()), dst, next)
            }
            Term::SwitchTag { value, ref targets } => {
                let cases = targets
                    .iter()
                    .map(|(tag, block)| lean::target(nat(tag.index()), nat(block.index())));
                lean::switch_tag(self.place(body, bindings, value)?, list(cases))
            }
            Term::Suspend {
                yielded,
                state,
                continuation,
            } => {
                let frame = self
                    .program
                    .frame_layout(body.id)
                    .and_then(|layout| layout.states.get(state.index()))
                    .ok_or("missing suspended frame")?;
                let active: Vec<_> = body
                    .iter_locals()
                    .filter(|(_, d)| frame.active_scopes.contains(&d.scope))
                    .map(|(i, _)| nat(i.index()))
                    .collect();
                lean::suspend(
                    self.operand(yielded)?,
                    nat(continuation.index()),
                    list(active.into_iter()),
                )
            }
            Term::CompleteGenerator => lean::complete_generator(),
        })
    }
}

pub fn slot(body: &TypedBody, id: PlaceId) -> Result<Owned<lean::Nat>> {
    let place = body.place(id).ok_or("unknown MIR place")?;
    if !place.is_direct() {
        return Err(format!("unsupported projected place {place}"));
    }
    Ok(nat(place.base.index()))
}

impl Graph<'_> {
    fn place(
        &self,
        body: &TypedBody,
        bindings: &TypeSubstitution,
        id: PlaceId,
    ) -> Result<Owned<lean::Place>> {
        let place = body.place(id).ok_or("unknown MIR place")?;
        let mut path = Vec::new();
        for (index, component) in place.iter_projections().enumerate() {
            path.push(match *component {
                Projection::Dereference => lean::projection_deref(),
                Projection::Subslice { start, end } => {
                    let bound = |v: Option<crate::ids::LocalId>| {
                        v.map_or_else(lean::no_tag, |l| lean::tag(nat(l.index())))
                    };
                    lean::projection_slice(bound(start), bound(end))
                }
                Projection::Index(slot) => lean::projection_index(nat(slot.index())),
                Projection::IndexCursor(slot) => lean::projection_cursor(nat(slot.index())),
                Projection::Field(id) => lean::projection_field(nat(id.index())),
                Projection::TupleField(idx)
                    if index == 1
                        && body
                            .local(place.base)
                            .is_some_and(|d| d.role == LocalRole::Environment) =>
                {
                    let env = self.layouts.environments.identity(body.id, bindings)?;
                    lean::projection_variant(nat(env.tag), nat(idx as usize))
                }
                Projection::TupleField(idx) => lean::projection_tuple(nat(idx as usize)),
                Projection::VariantPayload(tag, idx) => {
                    lean::projection_variant(nat(tag.index()), nat(idx as usize))
                }
            });
        }
        Ok(lean::place(nat(place.base.index()), list(path.into_iter())))
    }
}
