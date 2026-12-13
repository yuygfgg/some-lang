//! Lower each reachable MIR instance to an LLVM function using LLVM's C API.

mod body;
mod llvm;
mod products;
mod scalar;

use super::debug::DebugInfo;
use crate::analysis::specialization::{summary_from_type, TypeSummary};
use crate::analysis::{ContextData, PreparedBodyShape};
use crate::driver::CheckedProgram;
use crate::ids::{BodyId, CallSiteId, GenericParamId, LocalId, ProgramPoint, TypeDefId, TypeId};
use crate::mir::{BodyKind, CallTarget, TerminatorKind, TypedBody};
use crate::types::prelude::IntrinsicKind;
use crate::types::TypeInterner;
use llvm::{Abi::*, Ir, Value};
use llvm_sys::prelude::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Result<T> = std::result::Result<T, String>;

#[derive(Eq, PartialEq, Ord, PartialOrd)]
struct InstanceKey {
    body: BodyId,
    bindings: Vec<(GenericParamId, TypeSummary)>,
}

struct PendingFunction {
    body: BodyId,
    bindings: Vec<(GenericParamId, TypeId)>,
    function: Value,
}

struct Module<'a> {
    checked: &'a CheckedProgram,
    ir: Ir,
    debug: &'a mut DebugInfo,
    types: TypeInterner,
    bodies: BTreeMap<BodyId, &'a TypedBody>,
    lowered: &'a BTreeMap<BodyId, products::Lowered>,
    functions: BTreeMap<InstanceKey, Value>,
    pending: VecDeque<PendingFunction>,
    hooks: BTreeMap<Value, Value>,
    frame_cleanups: BTreeMap<BodyId, Value>,
    foreign: BTreeSet<BodyId>,
    unverified_callbacks: BTreeMap<BodyId, String>,
    scalars: BTreeMap<BodyId, Option<Value>>,
    track_loans: bool,
    no_park_calls: BTreeMap<BodyId, BTreeSet<CallSiteId>>,
}

pub(super) fn emit(
    checked: &CheckedProgram,
    raw: LLVMModuleRef,
    debug: &mut DebugInfo,
) -> Result<()> {
    let program = &checked.program;
    let foreign: BTreeSet<_> = program.foreign_functions().map(|(id, _, _)| id).collect();
    let mut contexts = BTreeMap::<BodyId, Vec<&ContextData>>::new();
    for (_, context) in checked.report.analysis.contexts.iter() {
        contexts
            .entry(context.key().body)
            .or_default()
            .push(context);
    }
    let mut replacements = BTreeMap::new();
    for body in program.bodies.iter().filter(|b| !foreign.contains(&b.id)) {
        let entries = contexts
            .get(&body.id)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let pruned = checked
            .report
            .bodies_prepared
            .get(body.id)
            .and_then(|prepared| prune_unreachable(body, prepared, entries));
        if let Some(pruned) = pruned {
            replacements.insert(body.id, pruned);
        }
    }
    let original = program
        .bodies
        .iter()
        .map(|b| (b.id, replacements.get(&b.id).unwrap_or(b)))
        .collect::<BTreeMap<_, _>>();
    // First allow products across all direct edges. Candidate selection
    // closes the scalar call graph, including mutually recursive functions.
    let mut lowered = BTreeMap::new();
    for (&id, &body) in &original {
        if !foreign.contains(&id) {
            if let Some(split) = products::replace(program, body, true, |_| true)? {
                lowered.insert(id, split);
            }
        }
    }
    fn bodies<'a>(
        original: &BTreeMap<BodyId, &'a TypedBody>,
        lowered: &'a BTreeMap<BodyId, products::Lowered>,
    ) -> BTreeMap<BodyId, &'a TypedBody> {
        original
            .iter()
            .map(|(&id, &body)| (id, lowered.get(&id).map_or(body, |l| &l.body)))
            .collect::<BTreeMap<_, _>>()
    }
    let scalars = scalar::candidates(checked, &bodies(&original, &lowered), &foreign);
    // Mixed functions keep their original ABI but can pass split locals
    // directly to a scalar callee. Other edges still require owning cells.
    for id in lowered.keys().copied().collect::<Vec<_>>() {
        if !scalars.contains_key(&id) {
            if let Some(split) = products::replace(program, original[&id], false, |callee| {
                scalars.contains_key(&callee)
            })? {
                lowered.insert(id, split);
            } else {
                lowered.remove(&id);
            }
        }
    }
    let bodies = bodies(&original, &lowered);
    // Each synchronous callback returns into a live C frame. Check the work
    // described by its model independently of the opaque C implementation.
    let mut unverified_callbacks = BTreeMap::new();
    for (body, binding, _) in program.foreign_functions() {
        let entries = contexts.get(&body).map(Vec::as_slice).unwrap_or_default();
        if let Err(error) = checked.check_callback(body, &binding.symbol, entries) {
            unverified_callbacks.insert(body, error);
        }
    }
    let mut module = Module {
        checked,
        debug,
        ir: Ir::new(raw)?,
        types: program.types.clone(),
        bodies,
        lowered: &lowered,
        functions: BTreeMap::new(),
        pending: VecDeque::new(),
        hooks: BTreeMap::new(),
        frame_cleanups: BTreeMap::new(),
        foreign,
        unverified_callbacks,
        scalars,
        track_loans: false,
        no_park_calls: checked.report.analysis.no_park_calls(),
    };
    let main = program.entry_main().ok_or("missing main")?;
    let main_id = program.body_of[&main.def_id];
    let entry = module.instance(main_id, Vec::new())?;
    let f = module.ir.function("main", I32, &[], false);
    module.debug.wrapper(module.ir.builder, f, main_id, checked);
    let block = module.ir.block(f, "entry");
    module.ir.position(block);
    let ids = [
        ("Option", "Some"),
        ("Option", "None"),
        ("Result", "Ok"),
        ("Result", "Err"),
        ("ParseError", "Invalid"),
        ("LayoutError", "LayoutMismatch"),
        ("LayoutError", "IncompleteCoverage"),
    ]
    .into_iter()
    .map(|(ty, name)| {
        program
            .definitions
            .type_def_id(ty)
            .and_then(|id| program.definitions.variant_by_name(id, name))
            .map(|v| module.ir.i32(v.id.index()))
            .ok_or_else(|| format!("missing {ty}::{name}"))
    })
    .collect::<Result<Vec<_>>>()?;
    module.ir.call("rt_variant_ids", Void, &ids);
    // Only consuming slice recombination can observe the loan graph.
    module.track_loans = module.bodies.values().any(|body| {
        body.iter_blocks().any(|(_, block)| {
            matches!(block.terminator.kind, TerminatorKind::Call {
                target: CallTarget::Intrinsic(id), ..
            } if program.definitions.intrinsic(id).is_some_and(|i|
                i.intrinsic_kind == IntrinsicKind::RecombineSlices))
        })
    });
    if module.track_loans {
        module.ir.call("rt_track_loans", Void, &[]);
    }
    if module.scalars.contains_key(&main_id) {
        let main_body = module.bodies[&main_id];
        let scalar_entry = scalar::declare(&mut module, main_body);
        module.ir.invoke(scalar_entry, &[]);
    } else {
        let out = module.ir.cell_slot();
        let null = module.ir.null();
        module
            .ir
            .call("sl_run_root", Void, &[out, null, null, entry]);
        module.ir.call("rt_drop", Void, &[out]);
    }
    module.ir.ret(Some(module.ir.i32(0)));
    while let Some(instance) = module.pending.pop_front() {
        let body = module.bodies[&instance.body];
        if module.scalars.contains_key(&body.id) {
            scalar::emit(&mut module, body, instance.function)?;
        } else {
            body::Function::new(&mut module, body, &instance.bindings, instance.function).emit()?;
        }
    }
    module.debug.clear(module.ir.builder);
    for (&id, &function) in &module.frame_cleanups {
        let body = module.bodies[&id];
        let layout = &program.frame_layouts[&id];
        let ir = &mut module.ir;
        let entry = ir.block(function, "entry");
        let done = ir.block(function, "done");
        ir.position(entry);
        let frame = ir.param(function, 0);
        let capacity = layout
            .states
            .iter()
            .filter_map(|state| program.cleanup_sets.get(state.cleanup_set))
            .map(|set| set.roots.len())
            .max()
            .unwrap_or(0);
        let argv = ir.array_slot(capacity);
        let state = ir.call("sl_frame_state", I32, &[frame]);
        let states = layout
            .states
            .iter()
            .enumerate()
            .map(|(i, _)| (i, ir.block(function, &format!("state{i}"))))
            .collect::<Vec<_>>();
        ir.switch(state, done, &states);
        for (index, block) in states {
            ir.position(block);
            let set = program
                .cleanup_sets
                .get(layout.states[index].cleanup_set)
                .ok_or("missing frame cleanup set")?;
            let roots = set
                .roots
                .iter()
                .map(|id| {
                    let place = &body.places[*id];
                    debug_assert!(place.is_direct());
                    ir.call("sl_frame_local", Ptr, &[frame, ir.i32(place.base.index())])
                })
                .collect::<Vec<_>>();
            if !roots.is_empty() {
                ir.store_array(argv, &roots);
                // Dropping the frame destroys its live fields in layout order.
                ir.call(
                    "rt_cleanup_components",
                    Void,
                    &[ir.i64(roots.len() as u64), argv],
                );
            }
            ir.br(done);
        }
        ir.position(done);
        ir.ret(None);
    }
    for (&function, &hook) in &module.hooks {
        let ir = &mut module.ir;
        let block = ir.block(hook, "entry");
        ir.position(block);
        let reference = ir.cell_slot();
        let owner = ir.param(hook, 0);
        ir.call("rt_ref", Void, &[reference, owner]);
        let args = ir.array_slot(1);
        ir.store_array(args, &[reference]);
        let ret = ir.cell_slot();
        ir.invoke(function, &[ret, ir.null(), args]);
        ir.call("rt_drop", Void, &[reference]);
        ir.call("rt_drop", Void, &[ret]);
        ir.ret(None);
    }
    Ok(())
}

/// Shared native code must retain every instruction reached by any caller.
/// A block's reached operations form a prefix ending at its first divergent
/// instruction or at the terminator.
fn prune_unreachable(
    body: &TypedBody,
    prepared: &PreparedBodyShape,
    contexts: &[&ContextData],
) -> Option<TypedBody> {
    let opaque_entry = contexts.is_empty() || contexts.iter().any(|ctx| ctx.has_opaque_entry);
    let possible = opaque_entry.then(|| prepared.possible_blocks(body));
    let mut pruned = None;
    for (id, block) in body.iter_blocks() {
        let reached = |index: usize| {
            if let Some(blocks) = &possible {
                return blocks.contains(&id);
            }
            let point = ProgramPoint::new(id, index as u32);
            contexts.iter().any(|ctx| ctx.nodes.contains_key(&point))
        };
        if reached(block.operations.len()) {
            continue;
        }
        let live_ops = (0..block.operations.len())
            .take_while(|&i| reached(i))
            .count();
        let block = &mut pruned.get_or_insert_with(|| body.clone()).blocks[id];
        block.operations.truncate(live_ops);
        block.terminator.kind = TerminatorKind::Unreachable;
    }
    pruned
}

impl<'a> Module<'a> {
    fn product(&self, body: BodyId, local: LocalId) -> Option<&'a products::Product> {
        self.lowered.get(&body)?.products.get(&local)
    }
    fn abort(&mut self, reason: &str, span: crate::ids::Span) {
        let location = self.checked.program.sources.display_location(span);
        let detail = location.map(|at| format!("{reason} at {at}"));
        let message = self
            .ir
            .bytes(detail.as_deref().unwrap_or(reason).as_bytes());
        self.ir.call("rt_abort", Void, &[message]);
        self.ir.unreachable();
    }

    fn frame_cleanup(&mut self, id: BodyId) -> Result<Value> {
        if let Some(&f) = self.frame_cleanups.get(&id) {
            return Ok(f);
        }
        let f = self
            .ir
            .function(&format!("sl_frame_drop_{}", id.index()), Void, &[Ptr], true);
        self.frame_cleanups.insert(id, f);
        Ok(f)
    }
    fn instance(&mut self, body: BodyId, bindings: Vec<(GenericParamId, TypeId)>) -> Result<Value> {
        if let Some(error) = self.unverified_callbacks.get(&body) {
            return Err(error.clone());
        }
        if self.foreign.contains(&body) {
            return self.ir.defined_function(&super::ffi::adapter_name(body));
        }
        // Payload cells carry their own destruction and copy behavior. Passing
        // Box<Box<T>> to a rigid parameter needs the same code as passing Box<T>.
        // All callables use the same cell-array ABI. Their stored code pointer
        // selects the body, which fixes the capture layout and copy behavior.
        let key = InstanceKey {
            body,
            bindings: bindings
                .iter()
                .map(|&(param, ty)| {
                    (
                        param,
                        summary_from_type(&self.types, &self.checked.program.definitions, ty),
                    )
                })
                .collect(),
        };
        if let Some(f) = self.functions.get(&key) {
            return Ok(*f);
        }
        let callee = self.bodies.get(&body).ok_or("missing MIR body")?;
        let name = format!("sl_body_{}_{}", body.index(), self.functions.len());
        let f = if callee.kind == BodyKind::Generator {
            self.ir.function(&name, I32, &[Ptr, Ptr], true)
        } else {
            self.ir.function(&name, Void, &[Ptr, Ptr, Ptr], true)
        };
        self.pending.push_back(PendingFunction {
            body,
            bindings,
            function: f,
        });
        self.functions.insert(key, f);
        Ok(f)
    }
    fn direct(&mut self, body: BodyId, args: Vec<TypeId>) -> Result<Value> {
        let callee = self.bodies.get(&body).ok_or("missing callee")?;
        let sig = self
            .checked
            .program
            .signatures
            .get(callee.signature)
            .ok_or("missing callee signature")?;
        if args.len() != sig.generic_params.len() {
            return Err(format!("wrong instantiation arity for body {body}"));
        }
        self.instance(body, sig.generic_params.iter().copied().zip(args).collect())
    }
    fn hook(&mut self, def: TypeDefId, args: Vec<TypeId>) -> Result<Value> {
        let Some(hook) = self.checked.program.definitions.destructor(def) else {
            return Ok(self.ir.null());
        };
        let f = self.direct(self.checked.program.body_of[&hook], args)?;
        if let Some(wrapper) = self.hooks.get(&f) {
            return Ok(*wrapper);
        }
        let wrapper = self.ir.function(
            &format!("sl_destructor_{}", self.hooks.len()),
            Void,
            &[Ptr],
            true,
        );
        self.hooks.insert(f, wrapper);
        Ok(wrapper)
    }
}
