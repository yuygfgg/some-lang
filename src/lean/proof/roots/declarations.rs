//! Resolve named proof blocks against real MIR sites. A label can be the
//! subject of both a reach theorem and a visit theorem, with the same start.

use super::super::instance;
use super::*;
use crate::driver::ProofSymbol;
use crate::frontend::ast::{LawCall, ProofBlock, ProofDeclKind, ProofGoal, ProofName};
use crate::ids::Span;

type Result<T> = std::result::Result<T, String>;
type Goal = (Span, Owned<abi::Marker>);

fn symbol(name: &str) -> String {
    name.replace("::", "_")
}

fn law_name(call: &LawCall) -> String {
    let mut base = format!("laws.{}", symbol(&call.law.name));
    for arg in &call.args {
        base.push('_');
        base.push_str(&symbol(&arg.name));
    }
    base
}

fn root_name(f: &ProofName, block: &ProofBlock) -> String {
    let mut name = symbol(&f.name);
    for b in &block.bindings {
        name.push('_');
        name.push_str(&b.parameter.name);
        name.push('_');
        name.push_str(&symbol(&b.value.name));
    }
    format!("{name}.independent")
}

fn goal_at(goal: &ProofGoal, target: usize, site: ProofSiteId, marker: Marker) -> Result<Goal> {
    let label = &goal.marker.name;
    if !goal.reach && marker.kind != ProofKind::Assert {
        return Err(format!(
            "'holds #{label}' requires a marker on an assertion"
        ));
    }
    Ok((
        marker.span,
        abi::marker_goal(
            nat(target),
            nat(site.index()),
            string(label),
            goal.reach.into(),
        ),
    ))
}

impl Bindings {
    pub(super) fn push(
        &mut self,
        prefix: String,
        image: &capture::Captured,
        target: usize,
        goals: Vec<Goal>,
        independent: Option<instance::Domain>,
        siblings: Option<usize>,
    ) {
        let (locations, sites): (Vec<_>, Vec<_>) = goals.into_iter().unzip();
        let name = self.unique(prefix);
        let binding = abi::runtime_binding(
            string(&name),
            image.value.share(),
            list(sites.into_iter()),
            nat(target),
            independent.is_some().into(),
        );
        let binding = independent.unwrap_or_default().apply(binding);
        if let Some(first) = siblings {
            if self.values[first..]
                .iter()
                .any(|b| b.same_obligation(&binding))
            {
                self.names.remove(&name);
                return;
            }
        }
        self.locations.extend(locations);
        self.values.push(binding);
    }

    fn bind_law(&mut self, program: &CompiledProgram, call: &LawCall) -> Result<()> {
        let atoms = self.laws.expand(call)?;
        instance::for_each(program, call.span, None, &atoms, |current, data| {
            self.include_bodies(program, current, &data.image);
            let site = abi::law_site(string("holds"), list(data.applications.into_iter()));
            self.push(
                law_name(call),
                &data.image,
                0,
                vec![(call.span, site)],
                Some(data.domain),
                None,
            );
            Ok(())
        })
    }

    /// An isolated elaboration has its own body numbers. Match imports by
    /// declaration provenance so a law cannot select an unrelated provider.
    fn include_bodies(
        &mut self,
        original: &CompiledProgram,
        instance: &CompiledProgram,
        image: &capture::Captured,
    ) {
        let ids: BTreeSet<_> = image
            .indices
            .keys()
            .filter_map(|b| instance.function_identifier(*b))
            .collect();
        for &b in original.body_of.values() {
            if original
                .function_identifier(b)
                .is_some_and(|name| ids.contains(&name))
            {
                self.bodies.insert(b);
            }
        }
    }

    fn independent_block(
        &mut self,
        program: &CompiledProgram,
        span: Span,
        f: &ProofName,
        block: &ProofBlock,
    ) -> Result<()> {
        let (function, _) = instance::function(program, f)?;
        let id = *program
            .body_of
            .get(&function.def_id)
            .ok_or("proof function has no body")?;
        let atoms = block
            .given
            .iter()
            .map(|call| self.laws.expand(call))
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        let first = self.values.len();
        if function.generics.is_empty()
            && atoms.is_empty()
            && block.bindings.is_empty()
            && !function.params.iter().any(|p| {
                matches!(
                    program.types.resolve(p.ty),
                    crate::types::TypeKind::Function(_)
                )
            })
        {
            let (mut runtime, _) = prepare_entry(program, function.def_id)
                .map_err(|e| format!("cannot check independent entry '{}': {e}", f.name))?;
            let image = capture::compile_for_proof(program, &mut runtime, id)?;
            self.bodies.extend(image.indices.keys().copied());
            return self.bind_instance(
                program,
                program,
                instance::Instance {
                    image,
                    domain: Default::default(),
                    applications: Vec::new(),
                    branch: String::new(),
                },
                root_name(f, block),
                block,
                first,
            );
        }
        instance::for_each(program, span, Some(block), &atoms, |current, selected| {
            self.include_bodies(program, current, &selected.image);
            self.bind_instance(
                program,
                current,
                selected,
                root_name(f, block),
                block,
                first,
            )
        })
    }

    fn bind_instance(
        &mut self,
        program: &CompiledProgram,
        current: &CompiledProgram,
        selected: instance::Instance,
        mut name: String,
        block: &ProofBlock,
        first: usize,
    ) -> Result<()> {
        let instance::Instance {
            image,
            branch,
            applications: given,
            domain,
        } = selected;
        name.push_str(&branch);
        let mut sites = vec![];
        for body in &current.bodies {
            let Some(indices) = image.indices.get(&body.id) else {
                continue;
            };
            for &target in indices.values() {
                for (site, m) in markers(body) {
                    if m.kind == ProofKind::Requires
                        && (target == 0
                            || program.entry_modules.contains(&m.span.file)
                            || program.package_inputs.proofs.checks(m.span.file))
                    {
                        sites.push((m.span, abi::require_site(nat(target), nat(site.index()))));
                    }
                }
            }
        }
        let entry = current
            .bodies
            .iter()
            .find(|b| b.id == image.entry)
            .ok_or("missing proof entry")?;
        for goal in &block.goals {
            let label = &goal.marker.name;
            let (id, site) = markers(entry)
                .find(|(_, m)| named(program, m.span).is_some_and(|p| p.name == *label))
                .ok_or_else(|| format!("unknown proof marker '#{label}' in selected function"))?;
            sites.push(goal_at(goal, 0, id, site)?);
        }
        if !given.is_empty() {
            let hypotheses = list(given.into_iter());
            for (_, s) in &mut sites {
                *s = abi::site_laws(s.share(), hypotheses.share());
            }
        }
        self.push(name, &image, 0, sites, Some(domain), Some(first));
        Ok(())
    }

    fn program_block(
        &mut self,
        program: &CompiledProgram,
        image: &capture::Captured,
        block: &ProofBlock,
    ) -> Result<()> {
        // Resolve the source marker first. A single marker can appear in
        // several bodies, including closures and specialized implementations.
        let (source, _) = program
            .proof_source
            .as_deref()
            .ok_or("missing proof source")?;
        let mut targets = BTreeMap::<Span, Vec<_>>::new();
        for body in &program.bodies {
            let Some(indices) = image.indices.get(&body.id) else {
                continue;
            };
            for (site, marker) in markers(body) {
                targets
                    .entry(marker.span)
                    .or_default()
                    .push((body.id, indices, site, marker));
            }
        }
        let mut groups = BTreeMap::<String, BTreeMap<usize, Vec<Goal>>>::new();
        for goal in &block.goals {
            let owner = goal
                .function
                .as_ref()
                .ok_or("specify function#marker in a program proof")?;
            let resolve = |kind| program.proof_name(owner.span.file, &owner.name, kind);
            let name = resolve(ProofSymbol::Function)
                .or_else(|err| resolve(ProofSymbol::Interface).map_err(|_| err))?;
            let mut declared = false;
            let mut found = false;
            for item in source
                .items
                .iter()
                .filter(|item| item.proof_owner() == Some(&name))
            {
                let Some(module) = program.proof_modules.get(&item.span.file) else {
                    continue;
                };
                for mark in module
                    .markers_in(item)
                    .iter()
                    .filter(|m| m.name == goal.marker.name)
                {
                    declared = true;
                    for &(body, instances, id, site) in
                        targets.get(&mark.span).into_iter().flatten()
                    {
                        for &target in instances.values() {
                            groups
                                .entry(symbol(&owner.name))
                                .or_default()
                                .entry(target)
                                .or_default()
                                .push(goal_at(goal, target, id, site)?);
                        }
                        if !goal.reach {
                            self.program_assertions.insert((body, id));
                        }
                        found = true;
                    }
                }
            }
            if !declared {
                return Err(format!(
                    "unknown proof marker '{}#{}'",
                    owner.name, goal.marker.name
                ));
            }
            if !found {
                return Err(format!(
                    "no concrete call to '{}#{}' from the selected program entry",
                    owner.name, goal.marker.name
                ));
            }
        }
        self.bodies.extend(image.indices.keys().copied());
        for (name, instances) in groups {
            let count = instances.len();
            let prefix = format!("{name}.program");
            for (index, (target, sites)) in instances.into_iter().enumerate() {
                self.push(
                    instance_name(&prefix, index, count),
                    image,
                    target,
                    sites,
                    None,
                    None,
                );
            }
        }
        Ok(())
    }
}

impl AssertionGraph<'_> {
    pub(super) fn declarations(&mut self, file: FileId, out: &mut Bindings) -> Result<()> {
        let program = self.program;
        let Some(module) = program.proof_modules.get(&file) else {
            return Ok(());
        };
        for decl in &module.proofs {
            match &decl.kind {
                ProofDeclKind::Law(call) => out.bind_law(program, call)?,
                ProofDeclKind::Block(block) => {
                    let mut seen = BTreeSet::new();
                    for goal in &block.goals {
                        let name = goal.function.as_ref().map(|f| &f.name);
                        if !seen.insert((name, goal.reach, &goal.marker.name)) {
                            let keyword = if goal.reach { "reach" } else { "holds" };
                            return Err(format!(
                                "duplicate {keyword} goal for '#{}'",
                                goal.marker.name
                            ));
                        }
                    }
                    if let Some(root) = &block.root {
                        out.independent_block(program, decl.span, root, block)?;
                    } else {
                        out.program_block(program, self.executable()?, block)?;
                    }
                }
            }
        }
        Ok(())
    }
}
