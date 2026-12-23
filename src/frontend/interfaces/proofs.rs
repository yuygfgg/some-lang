//! Resolve proof subjects using the ordinary interface registry. A proof
//! instantiation has its own compilation unit. Unknown operations keep their
//! interface signatures until the proof host quantifies over implementations.

use super::*;

pub(crate) const PARAMETERS: &str = "<proof:parameters>";
pub(crate) const CHECK_CALL: &str = "<proof:validate>";

/// Target and type arguments after interface resolution. Each type index
/// denotes a parameter of PARAMETERS in the finalized signature table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Target {
    pub name: String,
    pub types: Vec<usize>,
}

/// A name in the proof block can refer to a binder. A fixed name in a
/// composite always resolves in its declaring module, even if it has the
/// same spelling as a parameter of the proof entry.
pub(crate) struct Argument {
    pub parameter: LawParam,
    pub name: ProofName,
    pub binder: bool,
}

pub(crate) enum Subject {
    Type(usize, Vec<(String, Target)>),
    Function(Target),
    Callback(usize),
}

pub(crate) struct Callback {
    pub provider: Target,
    pub function: Option<Target>,
    pub parameter: String,
    pub position: usize,
}

/// The driver qualifies references before passing them to the registry.
/// Each row represents one leaf after conjunction expansion.
pub(crate) struct ProofPlan {
    pub span: Span,
    pub function: Option<String>,
    pub fixed: BTreeMap<String, ProofName>,
    pub calls: Vec<Vec<Argument>>,
    pub entry: Option<Target>,
    pub subjects: Vec<Vec<Subject>>,
    pub callbacks: Vec<Callback>,
    pub parameters: Vec<usize>,
    pub cases: BTreeMap<(String, String), Option<bool>>,
    pub split: Option<(String, String)>,
    types: Vec<Type>,
    indices: BTreeMap<String, usize>,
}

impl ProofPlan {
    pub fn new(span: Span, function: Option<String>) -> Self {
        Self {
            span,
            function,
            fixed: BTreeMap::new(),
            calls: vec![],
            entry: None,
            subjects: vec![],
            callbacks: vec![],
            parameters: vec![],
            cases: Default::default(),
            split: None,
            types: vec![],
            indices: BTreeMap::new(),
        }
    }

    pub fn check_call(&self) -> bool {
        self.parameters.is_empty()
            && !self.callbacks.is_empty()
            && self.callbacks.iter().all(|c| c.function.is_some())
    }

    fn index(&mut self, t: Type) -> usize {
        *self.indices.entry(type_key(&t)).or_insert_with(|| {
            self.types.push(t);
            self.types.len() - 1
        })
    }

    fn target(&mut self, callee: Expr) -> Outcome<Target> {
        let name = expr_name(&callee)
            .and_then(|p| p.segments.first())
            .ok_or_else(|| error(callee.span, "invalid proof operation"))?
            .name
            .clone();
        let types = if let ExprKind::Generic(g) = callee.kind {
            g.args.into_iter().map(|t| self.index(t)).collect()
        } else {
            vec![]
        };
        Ok(Target { name, types })
    }
}

pub(crate) fn source_type(name: &ProofName) -> Type {
    if let Some(p) = PrimitiveType::from_spelling(&name.name) {
        primitive(p, name.span)
    } else {
        named(&name.name, vec![], name.span)
    }
}

fn parameter(index: usize, ty: Type) -> Parameter {
    let span = ty.span;
    Parameter {
        name: format!("<arg:{index}>"),
        name_span: span,
        mutable: false,
        vacant: ty.vacant,
        ty,
        span,
    }
}

fn helper(
    name: String,
    params: Vec<Type>,
    result: Type,
    expr: Option<Expr>,
    generics: &[GenericParam],
    span: Span,
) -> FnDef {
    let stmts = expr
        .into_iter()
        .map(|expr| {
            build::statement(
                StmtKind::Expr {
                    expr,
                    semicolon: false,
                },
                span,
            )
        })
        .collect();
    FnDef {
        name,
        name_span: span,
        selector: None,
        foreign: None,
        generics: generics.to_owned(),
        params: params
            .into_iter()
            .enumerate()
            .map(|(i, t)| parameter(i, t))
            .collect(),
        result,
        body: build::block(stmts, span),
        span,
    }
}

fn substitute_bounds(bounds: &mut [ConstraintTerm], env: &Bindings) {
    for term in bounds {
        for arg in &mut term.args {
            match arg {
                ConstraintArg::Type(t) => *t = substitute(t, env),
                ConstraintArg::Hidden(p) => substitute_bounds(&mut p.bounds, env),
            }
        }
    }
}

struct ProofScope {
    scope: Scope,
    types: Bindings,
    callbacks: BTreeMap<String, (usize, Type)>,
}

impl Elaborator {
    pub(super) fn proof_type_args(&self) -> Vec<Type> {
        self.proof_parameters
            .iter()
            .map(|p| named(&p.name, vec![], p.span))
            .collect()
    }

    /// Inject a constructor for each callable input into the proof graph.
    /// A named function goes through the standard closure adapter. An open
    /// parameter reserves a body with the same ABI; Family replaces this
    /// body and the environment before any execution is quantified.
    fn proof_callable(
        &mut self,
        position: usize,
        p: &Parameter,
        actual: &Type,
        scope: &Scope,
        plan: &mut ProofPlan,
        out: &mut Vec<Item>,
    ) -> Outcome<usize> {
        let TypeKind::Function { params, result } = &actual.kind else {
            unreachable!()
        };
        let index = plan.callbacks.len();
        let span = p.span;
        let name = format!("<proof:callback:{index}>");
        let gs = self.registry.lowered_parameters(&scope.assumptions)?;
        let types = self.proof_type_args();
        let fixed = plan.fixed.get(&p.name).cloned();
        let call = if let Some(f) = &fixed {
            self.proof_function(f, actual, scope)?
        } else {
            let slot = format!("<proof:slot:{index}>");
            let stop = build::call(expr_path("abort", span), vec![], span);
            out.push(fn_item(helper(
                slot.clone(),
                params.clone(),
                *result.clone(),
                Some(stop),
                &gs,
                span,
            )));
            set_callee(&slot, types.clone(), span)
        };
        let function = if fixed.is_some() {
            Some(plan.target(call.clone())?)
        } else {
            None
        };
        out.push(fn_item(helper(
            name.clone(),
            vec![],
            actual.clone(),
            Some(call),
            &gs,
            span,
        )));
        let types = types.into_iter().map(|t| plan.index(t)).collect();
        plan.callbacks.push(Callback {
            provider: Target { name, types },
            function,
            parameter: p.name.clone(),
            position,
        });
        Ok(index)
    }

    fn proof_function(&mut self, f: &ProofName, expected: &Type, scope: &Scope) -> Outcome<Expr> {
        let fun = self
            .functions
            .get(&f.name)
            .ok_or_else(|| error(f.span, format!("unknown function '{}' in proof", f.name)))?
            .clone();
        let mut bindings = Bindings::new();
        let shape = callable_values::signature(&fun);
        if !registry::match_type(&shape, expected, &param_names(&fun), &mut bindings)
            || !registry::same_type(&substitute(&shape, &bindings), expected)
        {
            return Err(error(
                f.span,
                format!(
                    "function '{}' does not match the expected signature {}",
                    f.name,
                    type_key(expected)
                ),
            ));
        }
        self.registry
            .check_bounds_in(&fun.generics, &mut bindings, &scope.assumptions, f.span)?;
        self.proof_target(&fun, &mut bindings, scope, f.span)
    }

    fn proof_target(
        &mut self,
        fun: &FnDef,
        env: &mut Bindings,
        scope: &Scope,
        span: Span,
    ) -> Outcome<Expr> {
        if self.registry.operation(&fun.name).is_some() || !fun.generics.is_empty() {
            let expr =
                self.resolve_callable_target(fun, env, scope, span, span, &Bindings::new())?;
            if let Some(builtin) = operators::builtin_callee(&expr) {
                self.witnesses.insert(builtin.to_owned());
            }
            Ok(expr)
        } else {
            Ok(expr_path(&fun.name, span))
        }
    }

    fn proof_scope(&mut self, plan: &mut ProofPlan, out: &mut Vec<Item>) -> Outcome<ProofScope> {
        let mut ctx = ProofScope {
            scope: Scope::default(),
            types: Bindings::new(),
            callbacks: BTreeMap::new(),
        };
        let Some(name) = &plan.function else {
            return Ok(ctx);
        };
        let f = self
            .functions
            .get(name)
            .ok_or_else(|| error(plan.span, format!("unknown proof entry '{name}'")))?
            .clone();
        if self.generators.contains(name) || f.foreign.is_some() {
            return Err(error(
                plan.span,
                "an independent proof needs an ordinary function",
            ));
        }
        for key in plan.fixed.keys() {
            if !f.generics.iter().any(|p| &p.name == key)
                && !f
                    .params
                    .iter()
                    .any(|p| &p.name == key && matches!(p.ty.kind, TypeKind::Function { .. }))
            {
                return Err(error(
                    plan.span,
                    format!("'{key}' is not a type or function parameter of '{name}'"),
                ));
            }
        }
        for p in &f.generics {
            let t = if let Some(n) = plan.fixed.get(&p.name) {
                source_type(n)
            } else {
                let mut free = p.clone();
                free.name = format!("<proof:type:{}>", p.name);
                let t = named(&free.name, vec![], p.span);
                ctx.scope.assumptions.push(free);
                let index = plan.index(t.clone());
                plan.parameters.push(index);
                t
            };
            ctx.types.insert(p.name.clone(), t);
        }
        for free in &mut ctx.scope.assumptions {
            substitute_bounds(&mut free.bounds, &ctx.types);
        }
        for ((ty, op), evidence) in &plan.cases {
            let generic = ctx
                .scope
                .assumptions
                .iter_mut()
                .find(|p| p.name == *ty)
                .ok_or_else(|| {
                    error(plan.span, "unknown type in marker-dependent implementation")
                })?;
            if let Some(positive) = evidence {
                generic.bounds.push(ConstraintTerm {
                    kind: if *positive {
                        ConstraintKind::Require
                    } else {
                        ConstraintKind::Exclude
                    },
                    path: build::path(&[op], plan.span),
                    args: vec![],
                    span: plan.span,
                });
            } else {
                self.registry
                    .erased_markers
                    .insert((ty.clone(), op.clone()));
            }
        }
        self.proof_parameters = ctx.scope.assumptions.clone();
        self.registry.check_bounds_in(
            &f.generics,
            &mut ctx.types,
            &ctx.scope.assumptions,
            plan.span,
        )?;
        let entry = self.proof_target(&f, &mut ctx.types, &ctx.scope, plan.span)?;
        plan.entry = Some(plan.target(entry.clone())?);
        for (position, p) in f.params.iter().enumerate() {
            let t = substitute(&p.ty, &ctx.types);
            if matches!(t.kind, TypeKind::Function { .. }) {
                let index = self.proof_callable(position, p, &t, &ctx.scope, plan, out)?;
                ctx.callbacks.insert(p.name.clone(), (index, t));
            }
        }
        if plan.check_call() {
            // Ownership analysis needs concrete closure constructors at the
            // call site. This caller is never the entry of the assertion.
            let mut params = Vec::new();
            let mut args = Vec::new();
            for p in &f.params {
                let value = if let Some(&(index, _)) = ctx.callbacks.get(&p.name) {
                    let maker = &plan.callbacks[index].provider;
                    build::call(expr_path(&maker.name, p.span), vec![], p.span)
                } else {
                    let mut ty = substitute(&p.ty, &ctx.types);
                    ty.vacant = p.vacant;
                    let value = parameter(params.len(), ty.clone());
                    params.push(ty);
                    build::unary(UnaryOp::Move, expr_path(&value.name, p.span))
                };
                args.push(build::argument(value, p.vacant));
            }
            let body = build::call(entry, args, plan.span);
            out.push(fn_item(helper(
                CHECK_CALL.into(),
                params,
                substitute(&f.result, &ctx.types),
                Some(body),
                &[],
                plan.span,
            )));
        }
        Ok(ctx)
    }

    fn proof_subjects(
        &mut self,
        args: Vec<Argument>,
        ctx: &ProofScope,
        plan: &mut ProofPlan,
    ) -> Outcome<Vec<Subject>> {
        let mut actual = Bindings::new();
        let mut params = Vec::new();
        for Argument {
            parameter: param,
            name: arg,
            binder,
        } in &args
        {
            if let LawParamKind::Type(bounds) = &param.kind {
                let t = if *binder {
                    ctx.types
                        .get(&arg.name)
                        .cloned()
                        .ok_or_else(|| error(arg.span, "unknown proof type parameter"))?
                } else {
                    source_type(arg)
                };
                actual.insert(param.name.name.clone(), t);
                params.push(GenericParam {
                    name: param.name.name.clone(),
                    bounds: bounds.clone(),
                    span: arg.span,
                });
            }
        }
        self.registry
            .check_bounds_in(&params, &mut actual, &ctx.scope.assumptions, plan.span)?;
        let mut subjects = vec![];
        for Argument {
            parameter: param,
            name: arg,
            binder,
        } in args
        {
            match param.kind {
                LawParamKind::Callable(signature) => {
                    let expected = substitute(&signature, &actual);
                    if binder {
                        let (index, ty) = ctx
                            .callbacks
                            .get(&arg.name)
                            .ok_or_else(|| error(arg.span, "unknown proof function parameter"))?;
                        if !registry::same_type(&expected, ty) {
                            return Err(error(
                                arg.span,
                                format!(
                                    "function parameter '{}' does not match the law signature",
                                    arg.name
                                ),
                            ));
                        }
                        subjects.push(Subject::Callback(*index));
                    } else {
                        let callee = self.proof_function(&arg, &expected, &ctx.scope)?;
                        subjects.push(Subject::Function(plan.target(callee)?));
                    }
                }
                LawParamKind::Type(bounds) => {
                    let t = &actual[&param.name.name];
                    let mut methods = BTreeMap::new();
                    for term in bounds {
                        if term.kind != ConstraintKind::Require {
                            return Err(error(
                                arg.span,
                                "law type parameters need positive interface bounds",
                            ));
                        }
                        let interface = &term.path.segments[0].name;
                        let types = term
                            .args
                            .iter()
                            .map(|x| match x {
                                ConstraintArg::Type(t) => Ok(substitute(t, &actual)),
                                ConstraintArg::Hidden(_) => Err(error(
                                    arg.span,
                                    "hidden type parameters in a law signature",
                                )),
                            })
                            .collect::<Outcome<Vec<_>>>()?;
                        for (op, rest) in self.registry.view(interface, &types, arg.span)? {
                            let fun = self.functions[&op].clone();
                            let mut env = fun
                                .generics
                                .iter()
                                .map(|g| g.name.clone())
                                .zip(std::iter::once(t.clone()).chain(rest))
                                .collect();
                            let expr = self.proof_target(&fun, &mut env, &ctx.scope, arg.span)?;
                            let short = op.rsplit("::").next().unwrap().to_owned();
                            let binding = (op, plan.target(expr)?);
                            if methods.get(&short).is_some_and(|other| other != &binding) {
                                return Err(error(
                                    arg.span,
                                    format!("ambiguous law operation '{short}'"),
                                ));
                            }
                            methods.insert(short, binding);
                        }
                    }
                    subjects.push(Subject::Type(
                        plan.index(t.clone()),
                        methods.into_iter().map(|(n, (_, m))| (n, m)).collect(),
                    ));
                }
            }
        }
        Ok(subjects)
    }

    pub(super) fn resolve_proof(
        &mut self,
        plan: &mut ProofPlan,
        out: &mut Vec<Item>,
    ) -> Outcome<()> {
        let ctx = self.proof_scope(plan, out)?;
        for args in std::mem::take(&mut plan.calls) {
            let subjects = self.proof_subjects(args, &ctx, plan)?;
            plan.subjects.push(subjects);
        }
        // Let normal source type resolution assign all type IDs, including
        // nested generic arguments that occur only in an imported predicate.
        let params = self.registry.lowered_parameters(&ctx.scope.assumptions)?;
        out.push(fn_item(helper(
            PARAMETERS.into(),
            std::mem::take(&mut plan.types),
            primitive(PrimitiveType::Void, plan.span),
            None,
            &params,
            plan.span,
        )));
        Ok(())
    }
}
