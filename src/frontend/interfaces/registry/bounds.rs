//! Expand interface aliases and discharge bounds against the whole-program impl table.
use super::*;

#[derive(Clone)]
struct Term {
    op: String,
    args: Vec<Type>,
    excluded: bool,
}

impl Term {
    fn key(&self) -> (String, Vec<String>) {
        (self.op.clone(), self.args.iter().map(type_key).collect())
    }
}

#[derive(Clone)]
struct Fact {
    receiver: Type,
    term: Term,
}

enum Failure {
    Missing(Diagnostic),
    Invalid(Diagnostic),
}
impl Failure {
    fn diagnostic(self) -> Diagnostic {
        match self {
            Self::Missing(e) | Self::Invalid(e) => e,
        }
    }
}

#[derive(Default)]
struct Context {
    assumptions: Vec<Fact>,
    rigid: BTreeSet<String>,
    visiting: BTreeSet<(String, Vec<Option<String>>)>,
    steps: usize,
}

impl Registry {
    fn terms(
        &self,
        terms: &[ConstraintTerm],
        bindings: &Bindings,
        aliases: &mut Vec<String>,
    ) -> Result<Vec<Term>, Diagnostic> {
        let mut out: BTreeMap<(String, Vec<String>), Term> = BTreeMap::new();
        for t in terms {
            let args = t
                .args
                .iter()
                .map(|a| match a {
                    ConstraintArg::Type(t) => substitute(t, bindings),
                    ConstraintArg::Hidden(p) => bindings
                        .get(&p.name)
                        .cloned()
                        .unwrap_or_else(|| named(&p.name, p.span)),
                })
                .collect::<Vec<_>>();
            let name = path_name(&t.path);
            let offset = self.term(&name, &args, t.span, aliases)?;
            for mut flat in offset {
                let key = flat.key();
                match t.kind {
                    ConstraintKind::Remove => {
                        if out
                            .get(&key)
                            .is_some_and(|entry| entry.excluded == flat.excluded)
                        {
                            out.remove(&key);
                        }
                    }
                    ConstraintKind::Exclude | ConstraintKind::Require => {
                        if t.kind == ConstraintKind::Exclude {
                            if flat.excluded {
                                continue;
                            }
                            flat.excluded = true;
                        }
                        if out
                            .get(&key)
                            .is_some_and(|prev| prev.excluded != flat.excluded)
                        {
                            return Err(error(
                                t.span,
                                format!(
                                    "contradictory positive and negative bounds on `{}`",
                                    flat.op
                                ),
                            ));
                        }
                        out.insert(key, flat);
                    }
                }
            }
        }
        Ok(out.into_values().collect())
    }

    fn term(
        &self,
        name: &str,
        args: &[Type],
        span: Span,
        stack: &mut Vec<String>,
    ) -> Result<Vec<Term>, Diagnostic> {
        if let Some(op) = self.operations.get(name) {
            if op.function.generics.len() != args.len() + 1 {
                return Err(error(
                    span,
                    format!("wrong number of interface arguments for `{name}`"),
                ));
            }
            return Ok(vec![Term {
                op: name.to_owned(),
                args: args.to_vec(),
                excluded: false,
            }]);
        }
        let alias = self
            .aliases
            .get(name)
            .ok_or_else(|| error(span, format!("unknown interface `{name}`")))?;
        if alias.generics.len() != args.len() {
            return Err(error(
                span,
                format!("wrong number of interface alias arguments for `{name}`"),
            ));
        }
        if stack.len() >= 128 || stack.iter().any(|n| n == name) {
            return Err(error(
                span,
                format!("cyclic or excessively nested interface alias `{name}`"),
            ));
        }
        stack.push(name.to_owned());
        let bindings = alias
            .generics
            .iter()
            .zip(args)
            .map(|(p, t)| (p.name.clone(), t.clone()))
            .collect();
        let result = self.terms(&alias.terms, &bindings, stack);
        stack.pop();
        result
    }

    pub(crate) fn view(
        &self,
        name: &str,
        args: &[Type],
        span: Span,
    ) -> Result<Vec<(String, Vec<Type>)>, Diagnostic> {
        Ok(self
            .term(name, args, span, &mut Vec::new())?
            .into_iter()
            .filter(|t| !t.excluded)
            .map(|t| (t.op, t.args))
            .collect())
    }

    pub(crate) fn view_contains(
        &self,
        source: (&str, &[Type]),
        target: (&str, &[Type]),
        span: Span,
    ) -> Result<bool, Diagnostic> {
        let members = |name, args: &[Type]| -> Result<BTreeSet<_>, Diagnostic> {
            Ok(self
                .term(name, args, span, &mut Vec::new())?
                .into_iter()
                .map(|t| (t.excluded, t.key()))
                .collect())
        };
        Ok(members(target.0, target.1)?.is_subset(&members(source.0, source.1)?))
    }

    pub(crate) fn check_view_in(
        &self,
        name: &str,
        args: &[Type],
        receiver: &Type,
        assumptions: &[GenericParam],
        span: Span,
    ) -> Result<(), Diagnostic> {
        let mut ctx = self.context(assumptions)?;
        for term in self.term(name, args, span, &mut Vec::new())? {
            let types = std::iter::once(receiver)
                .chain(&term.args)
                .cloned()
                .map(Some)
                .collect::<Vec<_>>();
            self.prove(&term, &types, span, &mut ctx)
                .map_err(Failure::diagnostic)?;
        }
        Ok(())
    }

    pub(super) fn validate_bounds(&self, params: &[GenericParam]) -> Result<(), Diagnostic> {
        let all = all_params(params);
        let mut names = BTreeSet::new();
        for param in &all {
            if !names.insert(param.name.clone()) {
                return Err(error(
                    param.span,
                    format!("duplicate generic parameter `{}`", param.name),
                ));
            }
            for term in &param.bounds {
                if term.kind != ConstraintKind::Require
                    && term
                        .args
                        .iter()
                        .any(|arg| matches!(arg, ConstraintArg::Hidden(_)))
                {
                    return Err(error(
                        term.span,
                        "a hidden type requires a positive determined interface bound",
                    ));
                }
            }
        }
        let mut known = params.iter().map(|p| p.name.clone()).collect();
        self.extend_determined(params, &mut known)?;
        if let Some(p) = all.iter().find(|p| !known.contains(&p.name)) {
            return Err(error(
                p.span,
                format!(
                    "hidden parameter `{}` is not fixed by a functional dependency",
                    p.name
                ),
            ));
        }
        Ok(())
    }

    pub(super) fn extend_determined(
        &self,
        params: &[GenericParam],
        known: &mut BTreeSet<String>,
    ) -> Result<(), Diagnostic> {
        let all = all_params(params);
        let vars = all.iter().map(|p| p.name.clone()).collect::<BTreeSet<_>>();
        let mut deps = Vec::new();
        for p in &all {
            for term in self.terms(&p.bounds, &Bindings::new(), &mut Vec::new())? {
                let Some(n) = self.operations[&term.op].determined_from else {
                    continue;
                };
                if term.excluded {
                    continue;
                }
                let mut inputs = BTreeSet::from([p.name.clone()]);
                let mut outputs = BTreeSet::new();
                for (i, arg) in term.args.iter().enumerate() {
                    names_in(arg, if i + 1 < n { &mut inputs } else { &mut outputs });
                }
                inputs.retain(|n| vars.contains(n));
                outputs.retain(|n| vars.contains(n));
                deps.push((inputs, outputs));
            }
        }
        loop {
            let n = known.len();
            for (inputs, outputs) in &deps {
                if inputs.is_subset(known) {
                    known.extend(outputs.iter().cloned());
                }
            }
            if n == known.len() {
                return Ok(());
            }
        }
    }

    fn context(&self, params: &[GenericParam]) -> Result<Context, Diagnostic> {
        let mut result = Context::default();
        for p in all_params(params) {
            result.rigid.insert(p.name.clone());
            for term in self.terms(&p.bounds, &Bindings::new(), &mut Vec::new())? {
                result.assumptions.push(Fact {
                    receiver: named(&p.name, p.span),
                    term,
                });
            }
        }
        Ok(result)
    }

    #[cfg(test)]
    pub(crate) fn check_bounds(
        &self,
        params: &[GenericParam],
        env: &mut Bindings,
        span: Span,
    ) -> Result<(), Diagnostic> {
        self.check_bounds_in(params, env, &[], span)
    }

    pub(crate) fn check_bounds_in(
        &self,
        params: &[GenericParam],
        env: &mut Bindings,
        assumptions: &[GenericParam],
        span: Span,
    ) -> Result<(), Diagnostic> {
        self.bounds(params, env, span, &mut self.context(assumptions)?)
            .map_err(Failure::diagnostic)
    }

    pub(crate) fn select_in(
        &self,
        op: &str,
        args: &[Option<Type>],
        assumptions: &[GenericParam],
        span: Span,
    ) -> Result<(Option<Selection>, Vec<Type>), Diagnostic> {
        let ctx = &mut self.context(assumptions)?;
        self.solve(op, args, span, ctx).map_err(Failure::diagnostic)
    }

    pub(crate) fn select(
        &self,
        op: &str,
        args: &[Option<Type>],
        span: Span,
    ) -> Result<Selection, Diagnostic> {
        let (selection, _) = self.select_in(op, args, &[], span)?;
        selection.ok_or_else(|| error(span, "unresolved generic interface selection"))
    }

    fn solve(
        &self,
        op: &str,
        args: &[Option<Type>],
        span: Span,
        ctx: &mut Context,
    ) -> Result<(Option<Selection>, Vec<Type>), Failure> {
        let key = (
            op.to_owned(),
            args.iter()
                .map(|a| a.as_ref().map(type_key))
                .collect::<Vec<_>>(),
        );
        ctx.steps += 1;
        if ctx.visiting.len() >= 64 || ctx.steps > 16384 || !ctx.visiting.insert(key.clone()) {
            return Err(Failure::Invalid(error(
                span,
                format!("cyclic or excessively complex interface obligation for `{op}`"),
            )));
        }
        let result = self.candidates(op, args, span, ctx);
        ctx.visiting.remove(&key);
        result
    }

    fn candidates(
        &self,
        op: &str,
        args: &[Option<Type>],
        span: Span,
        ctx: &mut Context,
    ) -> Result<(Option<Selection>, Vec<Type>), Failure> {
        let sig = self
            .operations
            .get(op)
            .ok_or_else(|| Failure::Invalid(error(span, format!("unknown interface `{op}`"))))?;
        if args.len() != sig.function.generics.len() {
            return Err(Failure::Invalid(error(
                span,
                format!("wrong interface arity for `{op}`"),
            )));
        }
        let mut assumed: Option<Vec<Type>> = None;
        for fact in &ctx.assumptions {
            if fact.term.op != op {
                continue;
            }
            let full = std::iter::once(&fact.receiver)
                .chain(&fact.term.args)
                .collect::<Vec<_>>();
            if full
                .iter()
                .zip(args)
                .all(|(t, a)| a.as_ref().is_none_or(|a| same_type(t, a)))
            {
                if fact.term.excluded {
                    if args.iter().all(Option::is_some) {
                        return Err(Failure::Missing(error(
                            span,
                            format!("interface `{op}` is excluded by a bound"),
                        )));
                    }
                    continue;
                }
                let values = full.into_iter().cloned().collect::<Vec<_>>();
                if assumed
                    .as_ref()
                    .is_some_and(|old| old.iter().zip(&values).any(|(a, b)| !same_type(a, b)))
                {
                    return Err(Failure::Invalid(error(
                        span,
                        format!("ambiguous interface obligation `{op}`"),
                    )));
                }
                assumed = Some(values);
            }
        }
        if let Some(args) = assumed {
            return Ok((None, args));
        }
        let mut selected: Option<(Selection, Span)> = None;
        if let Some((_, decl_span)) = self.frame_step.as_ref().filter(|(name, _)| name == op) {
            if let Some(Some(
                frame @ Type {
                    kind: TypeKind::GeneratorFrame { yielded, .. },
                    ..
                },
            )) = args.first()
            {
                if args[1].as_ref().is_none_or(|item| same_type(item, yielded)) {
                    selected = Some((
                        Selection {
                            function: super::super::frames::FRAME_NEXT.into(),
                            generics: vec![],
                            arguments: vec![frame.clone(), (**yielded).clone()],
                        },
                        *decl_span,
                    ));
                }
            }
        }
        for implementation in self.impls.get(op).into_iter().flatten() {
            let mut env = Bindings::new();
            if !implementation.head.iter().zip(args).all(|(p, a)| {
                a.as_ref()
                    .is_none_or(|a| match_type(p, a, &implementation.vars, &mut env))
            }) {
                continue;
            }
            match self.bounds(&implementation.function.generics, &mut env, span, ctx) {
                Ok(()) => {}
                Err(Failure::Missing(_)) => continue,
                Err(e) => return Err(e),
            }
            let Some(generics) = implementation
                .function
                .generics
                .iter()
                .map(|p| env.get(&p.name).cloned())
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let arguments = implementation
                .head
                .iter()
                .map(|t| substitute(t, &env))
                .collect::<Vec<_>>();
            if let Some((_, previous)) = selected {
                return Err(Failure::Invalid(
                    error(span, format!("ambiguous impl for interface `{op}`"))
                        .with_related(previous, "first applicable impl")
                        .with_related(implementation.function.span, "other applicable impl"),
                ));
            }
            selected = Some((
                Selection {
                    function: implementation.function.name.clone(),
                    generics,
                    arguments,
                },
                implementation.function.span,
            ));
        }
        match selected {
            Some((s, _)) => {
                let args = s.arguments.clone();
                Ok((Some(s), args))
            }
            None => Err(Failure::Missing(error(
                span,
                format!("no matching impl or declared bound for interface `{op}`"),
            ))),
        }
    }

    fn prove(
        &self,
        term: &Term,
        args: &[Option<Type>],
        span: Span,
        ctx: &mut Context,
    ) -> Result<Option<Vec<Type>>, Failure> {
        let solved = self.solve(&term.op, args, span, ctx);
        if !term.excluded {
            return solved.map(|(_, types)| Some(types));
        }
        match solved {
            Ok(_) => Err(Failure::Missing(error(
                span,
                format!("negative bound `!{}` is not satisfied", term.op),
            ))),
            Err(Failure::Invalid(e)) => Err(Failure::Invalid(e)),
            Err(Failure::Missing(e)) => {
                let mut vars = BTreeSet::new();
                for t in args.iter().flatten() {
                    names_in(t, &mut vars);
                }
                if !vars.is_disjoint(&ctx.rigid)
                    && !ctx.assumptions.iter().any(|fact| {
                        fact.term.excluded
                            && fact.term.op == term.op
                            && std::iter::once(&fact.receiver)
                                .chain(&fact.term.args)
                                .zip(args)
                                .all(|(f, arg)| arg.as_ref().is_some_and(|a| same_type(a, f)))
                    })
                {
                    return Err(Failure::Missing(e));
                }
                Ok(None)
            }
        }
    }

    fn bounds(
        &self,
        params: &[GenericParam],
        env: &mut Bindings,
        span: Span,
        ctx: &mut Context,
    ) -> Result<(), Failure> {
        let all = all_params(params);
        let vars = all.iter().map(|p| p.name.clone()).collect::<BTreeSet<_>>();
        let mut pending = Vec::new();
        for p in &all {
            for term in self
                .terms(&p.bounds, &Bindings::new(), &mut Vec::new())
                .map_err(Failure::Invalid)?
            {
                pending.push((p.name.clone(), term));
            }
        }
        while !pending.is_empty() {
            let before = pending.len();
            let mut later = Vec::new();
            for (receiver, term) in pending {
                let Some(receiver_ty) = env.get(&receiver).cloned() else {
                    later.push((receiver, term));
                    continue;
                };
                let mut args = vec![Some(receiver_ty)];
                let input_count = self.operations[&term.op]
                    .determined_from
                    .unwrap_or(term.args.len() + 1);
                for arg in &term.args {
                    let mut names = BTreeSet::new();
                    names_in(arg, &mut names);
                    let known = names.intersection(&vars).all(|n| env.contains_key(n));
                    args.push(known.then(|| substitute(arg, env)));
                }
                if args
                    .iter()
                    .take(if term.excluded {
                        args.len()
                    } else {
                        input_count
                    })
                    .any(Option::is_none)
                {
                    later.push((receiver, term));
                    continue;
                }
                if let Some(solved) = self.prove(&term, &args, span, ctx)? {
                    for (pat, res) in term.args.iter().zip(solved.iter().skip(1)) {
                        if !match_type(pat, res, &vars, env) {
                            return Err(Failure::Missing(error(
                                span,
                                format!("inconsistent determined argument of `{}`", term.op),
                            )));
                        }
                    }
                }
            }
            if before == later.len() {
                return Err(Failure::Missing(error(
                    span,
                    "interface determinant types cannot be inferred",
                )));
            }
            pending = later;
        }
        Ok(())
    }
}
