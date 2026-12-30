//! Typed calls, control-transfer gates and the prelude boundary.
use super::*;

impl Function<'_, '_> {
    pub(super) fn call(
        &mut self,
        site: CallSiteId,
        target: &CallTarget,
        arguments: &[CallArgument],
        destination: PlaceId,
        dst: Storage,
        types: Vec<TypeId>,
    ) -> Result<()> {
        if let CallTarget::Direct(id) = target {
            if self.module.scalars.contains_key(id) {
                return self.call_scalar(*id, arguments, destination, dst);
            }
        }
        if self.module.poll_workers && self.module.task_calls.may_park(self.body.id, site, target) {
            self.module.ir.call("sl_poll", Void, &[]);
        }
        let args = arguments
            .iter()
            .map(|arg| self.operand(arg.operand))
            .collect::<Result<Vec<_>>>()?;
        match target {
            CallTarget::Direct(body) => {
                let wrapper = self.module.direct(*body, types)?;
                // Direct calls still get the machine-frame gate after
                // optimization. Dynamic dispatch keeps its parking summary.
                if let Some(entry) = self.module.entries.get(&wrapper).filter(|e| e.direct) {
                    let ptrs = args.iter().map(|v| v.addr).collect::<Vec<_>>();
                    entry.call(&self.module.ir, dst.addr, &ptrs);
                } else {
                    let argv = self.argv(&args);
                    self.invoke_callable(site, wrapper, dst.addr, self.module.ir.null(), argv);
                }
                if self.module.foreign.contains(body) {
                    self.end_args(&args)?;
                }
            }
            CallTarget::Callable(id) => {
                let closure = self.place(*id)?;
                let (env, params) = args
                    .split_first()
                    .ok_or("callable has no hidden environment")?;
                let argv = self.argv(params);
                let dispatch = self.module.ir.defined_function("sl_call")?;
                self.invoke_callable(site, dispatch, dst.addr, self.referent(closure), argv);
                self.drop_value(*env)?;
            }
            CallTarget::GeneratorConstructor(id) => {
                let generator = self.module.bodies[id];
                let sig = self
                    .module
                    .checked
                    .program
                    .signatures
                    .get(generator.signature)
                    .ok_or("missing generator signature")?;
                let subst = TypeSubstitution::from_pairs(
                    sig.generic_params
                        .iter()
                        .copied()
                        .zip(types.iter().copied()),
                );
                let locals = generator
                    .iter_locals()
                    .map(|(_, l)| self.module.types.substitute(l.ty, &subst))
                    .collect::<Vec<_>>();
                let step = self.module.direct(*id, types)?;
                let cleanup = self.module.frame_cleanup(*id, step, &locals)?;
                let desc = self.module.record_descriptor(locals)?;
                let frame =
                    self.module
                        .ir
                        .call("sl_generator", Ptr, &[dst.addr, step, cleanup, desc]);
                for ((id, _), &src) in generator
                    .iter_locals()
                    .filter(|(_, d)| d.role == LocalRole::Parameter)
                    .zip(&args)
                {
                    let ir = &mut self.module.ir;
                    let addr = ir.call("sl_frame_local", Ptr, &[frame, ir.i32(id.index())]);
                    self.transfer(Storage::new(addr, src.ty), src, true)?;
                }
            }
            CallTarget::GeneratorResume { frame } => {
                let receiver = self.place(*frame)?;
                let owner = self.referent(receiver);
                let item_ty = self.first_type_arg(dst.ty)?;
                let item = self.module.storage(item_ty)?;
                let desc = self.module.descriptor(dst.ty)?;
                self.module
                    .ir
                    .call("sl_resume", Void, &[dst.addr, owner, item, desc]);
                if matches!(
                    self.module.types.resolve(receiver.ty),
                    TypeKind::Reference { .. }
                ) {
                    self.drop_value(receiver)?;
                }
            }
            CallTarget::Spawn => {
                let result = self.first_type_arg(dst.ty)?;
                let desc = self.module.descriptor(result)?;
                let entry = if self.worker_stack(site) {
                    "sl_spawn_sync"
                } else {
                    "sl_spawn"
                };
                self.module
                    .ir
                    .call(entry, Void, &[dst.addr, args[0].addr, desc]);
            }
            CallTarget::SpawnIn => {
                let group = self.module.ir.load(Ptr, self.referent(args[0]));
                let entry = if self.worker_stack(site) {
                    "sl_scope_spawn_sync"
                } else {
                    "sl_scope_spawn"
                };
                self.module.ir.call(entry, Void, &[group, args[1].addr]);
                self.end_args(&args)?;
            }
            CallTarget::Join => {
                self.module
                    .ir
                    .call("sl_join", Void, &[dst.addr, args[0].addr]);
            }
            CallTarget::Intrinsic(id) => {
                let intrinsic = self
                    .module
                    .checked
                    .program
                    .definitions
                    .intrinsic(*id)
                    .ok_or("unregistered intrinsic")?;
                match intrinsic.intrinsic_kind {
                    IntrinsicKind::TaskGroupNew => {
                        let group = self.module.ir.call("sl_scope_new", Ptr, &[]);
                        self.module.ir.store(dst.addr, group);
                    }
                    IntrinsicKind::TaskGroupWait => {
                        let ir = &mut self.module.ir;
                        let group = ir.load(Ptr, args[0].addr);
                        ir.store(args[0].addr, ir.null());
                        ir.call("sl_scope_close", Void, &[group]);
                    }
                    IntrinsicKind::RequestCancel => {
                        let task = self.referent(args[0]);
                        self.module.ir.call("sl_request_cancel", Void, &[task]);
                    }
                    IntrinsicKind::CancelRequested => {
                        let v = self.module.ir.call("sl_cancel_requested", I32, &[]);
                        self.write_bits(dst, self.module.ir.extend32(v))?;
                    }
                    IntrinsicKind::BitCast => self.write_bits(dst, self.read_bits(args[0])?)?,
                    IntrinsicKind::Len => {
                        let view = self.view(args[0])?;
                        self.module.ir.store(dst.addr, view.len);
                    }
                    IntrinsicKind::Array => self.module.ir.zero(dst.addr, 24),
                    IntrinsicKind::Push => {
                        let array = self.referent(args[0]);
                        let src = args[1];
                        let element = self.module.descriptor(src.ty)?;
                        let ir = &mut self.module.ir;
                        let item = ir.call("rt_array_append", Ptr, &[array, element]);
                        self.transfer(Storage::new(item, src.ty), src, true)?;
                    }
                    IntrinsicKind::AppendBytes => {
                        let array = self.referent(args[0]);
                        let src = self.view(args[1])?;
                        let element = self.module.descriptor(src.element)?;
                        self.module.ir.call(
                            "rt_append_bytes",
                            Void,
                            &[array, element, src.data, src.len],
                        );
                    }
                    _ => self.prelude(intrinsic.name, dst, types.first().copied(), &args)?,
                }
                self.end_args(&args)?;
            }
        }
        Ok(())
    }

    fn first_type_arg(&self, ty: TypeId) -> Result<TypeId> {
        if let TypeKind::Nominal { arguments, .. } = self.module.types.resolve(ty) {
            if let Some(&item) = arguments.first() {
                return Ok(item);
            }
        }
        Err(format!(
            "missing payload type for {:?}",
            self.module.types.resolve(ty)
        ))
    }

    // Intrinsics and C adapters borrow argument storage for the call. An
    // intrinsic which takes ownership resets the corresponding input.
    fn end_args(&mut self, args: &[Storage]) -> Result<()> {
        for &arg in args.iter().rev() {
            self.drop_value(arg)?;
        }
        Ok(())
    }

    pub(super) fn prelude(
        &mut self,
        name: &str,
        dst: Storage,
        item: Option<TypeId>,
        args: &[Storage],
    ) -> Result<()> {
        let out = self.module.descriptor(dst.ty)?;
        let desc = if let Some(ty) = item {
            self.module.descriptor(ty)?
        } else {
            self.module.ir.null()
        };
        let mut inputs = vec![dst.addr, out, desc, self.argv(args)];
        if matches!(name, "atomic_fetch_add" | "atomic_fetch_sub") {
            let TypeKind::Integer(i) = self
                .module
                .types
                .resolve(item.ok_or("missing atomic type")?)
            else {
                return Err("atomic update requires an integer".into());
            };
            inputs.push(self.module.ir.i32(i.is_signed().into()));
        }
        self.module
            .ir
            .runtime_call(&format!("prelude_{name}"), &inputs)?;
        Ok(())
    }

    fn call_scalar(
        &mut self,
        id: BodyId,
        args: &[CallArgument],
        destination: PlaceId,
        dst: Storage,
    ) -> Result<()> {
        self.module.instance(id, vec![])?;
        let body = self.module.bodies[&id];
        let callee = scalar::declare(self.module, body);
        let params = body
            .iter_locals()
            .filter(|(_, l)| l.role == LocalRole::Parameter);
        let mut values = Vec::with_capacity(args.len());
        for (arg, (param, _)) in args.iter().zip(params) {
            if let Operand::Local(src) = arg.operand {
                if let Some(product) = self.module.product(self.body.id, src) {
                    for &field in &product.fields {
                        let value = self.local(field);
                        let ty = scalar::scalar_type(self.module, value.ty);
                        values.push(ty.load(&self.module.ir, value.addr));
                    }
                    continue;
                }
            }
            let src = self.operand(arg.operand)?;
            scalar::take_argument(self.module, body, param, src.addr, &mut values)?;
        }
        let result = self.module.ir.invoke(callee, &values);
        if self.module.product(id, body.return_local).is_some() {
            let place = &self.body.places[destination];
            if let Some(product) = self
                .module
                .product(self.body.id, place.base)
                .filter(|_| place.is_direct())
            {
                let ir = &self.module.ir;
                for (i, &field) in product.fields.iter().enumerate() {
                    ir.store(self.local(field).addr, ir.extract(result, i));
                }
            } else {
                scalar::write_product(self.module, body, dst.addr, result)?;
            }
        } else if !matches!(self.module.types.resolve(dst.ty), TypeKind::Void) {
            self.module.ir.store(dst.addr, result);
        }
        Ok(())
    }

    fn worker_stack(&self, site: CallSiteId) -> bool {
        self.module.task_calls.synchronous(self.body.id, site)
    }

    fn invoke_callable(
        &mut self,
        site: CallSiteId,
        target: Value,
        out: Value,
        env: Value,
        args: Value,
    ) {
        let gate = if self.worker_stack(site) {
            "sl_on_worker_stack"
        } else {
            "sl_call_on_stacklet"
        };
        self.module.ir.call(gate, Void, &[out, env, args, target]);
    }
}
