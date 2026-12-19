//! Check whether one instantiation can satisfy both impls. Ordinary selection
//! requires an implementation valid for every remaining input.
use super::*;
use crate::types::markers::Marker;
use types::Equations;

/// All sources of positive evidence share the same input form. A marker
/// grant has no result. A frame's yield type stays open until specialization.
struct Rule<'a> {
    head: &'a [Type],
    vars: &'a BTreeSet<String>,
    requirements: &'a [Requirement],
}

impl<'a> From<&'a Implementation> for Rule<'a> {
    fn from(imp: &'a Implementation) -> Self {
        Self {
            head: &imp.head,
            vars: &imp.vars,
            requirements: &imp.requirements,
        }
    }
}

#[derive(Clone, Copy)]
struct Goal<'a> {
    requirement: &'a Requirement,
    vars: &'a BTreeSet<String>,
    scope: usize,
}

impl<'a> Goal<'a> {
    fn arguments(self) -> impl Iterator<Item = Pattern<'a>> {
        self.requirement
            .args
            .iter()
            .map(move |t| Pattern::new(t, self.vars, self.scope))
    }

    fn needs_witness(self, registry: &Registry, eq: &Equations<'a>) -> bool {
        let req = self.requirement;
        if req.excluded || Marker::from_name(&req.op).is_some() {
            return false;
        }
        // For a known nominal constructor, the ordinary marker query already
        // gives an exact answer independent of its type arguments.
        !registry.markers.contains(&req.op) || self.arguments().next().unwrap().unresolved(eq)
    }
}

impl Implementation {
    /// A failed match can still succeed after a caller specializes a rigid type.
    pub(super) fn can_specialize(&self, args: &[Option<Type>], rigid: &BTreeSet<String>) -> bool {
        let mut eq = Equations::new();
        self.head.iter().zip(args).all(|(head, arg)| {
            arg.as_ref().is_none_or(|t| {
                Pattern::new(head, &self.vars, 0).unify(Pattern::new(t, rigid, 1), &mut eq)
            })
        })
    }
}

impl<'a> Rule<'a> {
    fn goals(self, scope: usize) -> impl Iterator<Item = Goal<'a>> {
        self.requirements.iter().map(move |requirement| Goal {
            requirement,
            vars: self.vars,
            scope,
        })
    }
}

impl Registry {
    fn rules(&self, op: &str) -> impl Iterator<Item = Rule<'_>> {
        let impls = self.impls.get(op).into_iter().flatten().map(Rule::from);
        let grants = self.markers.grants(op).map(|(receiver, vars)| Rule {
            head: std::slice::from_ref(receiver),
            vars,
            requirements: &[],
        });
        let step = self
            .frame_step
            .as_ref()
            .filter(|s| s.op == op)
            .map(|s| Rule {
                head: &s.head,
                vars: &s.vars,
                requirements: &[],
            });
        impls.chain(grants).chain(step)
    }

    pub(super) fn check_coherence(&self, diagnostics: &mut Vec<Diagnostic>) {
        for (name, entries) in &self.impls {
            for (index, right) in entries.iter().enumerate() {
                for left in &entries[..index] {
                    if let Err(e) = self.compare_impls(name, left, right) {
                        diagnostics.push(e);
                        break;
                    }
                }
            }
        }
    }

    fn compare_impls(
        &self,
        name: &str,
        left: &Implementation,
        right: &Implementation,
    ) -> Result<(), Diagnostic> {
        let a = |i| Pattern::new(&left.head[i], &left.vars, 0);
        let b = |i| Pattern::new(&right.head[i], &right.vars, 1);
        let mut solution = BTreeMap::new();
        let arity = left.head.len();
        let n = self.operations[name].determined_from.unwrap_or(arity);
        if !(0..n).all(|i| a(i).unify(b(i), &mut solution)) {
            return Ok(());
        }
        let conflict = |reason: &str| {
            error(
                right.function.span,
                format!("{reason} for interface `{name}`"),
            )
            .with_related(left.function.span, "other impl")
        };
        let outputs = (n..arity).map(|i| (a(i), b(i))).collect::<Vec<_>>();
        if !outputs.is_empty() {
            let goals = Rule::from(left)
                .goals(0)
                .chain(Rule::from(right).goals(1))
                .collect();
            let mut proof = Proof {
                registry: self,
                outputs,
                remaining: MAX_PROOF_STEPS,
            };
            if proof.can_disagree(goals, solution, 0) {
                return Err(conflict(
                    "overlapping impls with conflicting determined parameters",
                ));
            }
        }
        // Concrete duplicates and alpha-equivalent unconstrained templates can never be distinguished.
        let canonical = |i: &Implementation| {
            let rename = i
                .function
                .generics
                .iter()
                .enumerate()
                .map(|(n, p)| (p.name.clone(), named(&format!("<{n}>"), p.span)))
                .collect();
            i.head
                .iter()
                .map(|t| type_key(&substitute(t, &rename)))
                .collect::<Vec<_>>()
        };
        if (left.vars.is_empty() && right.vars.is_empty())
            || (left
                .function
                .generics
                .iter()
                .chain(&right.function.generics)
                .all(|p| p.bounds.is_empty())
                && canonical(left) == canonical(right))
        {
            return Err(conflict("duplicate impl"));
        }
        Ok(())
    }
}

struct Proof<'a> {
    registry: &'a Registry,
    outputs: Vec<(Pattern<'a>, Pattern<'a>)>,
    remaining: usize,
}

impl<'a> Proof<'a> {
    /// Each positive operation needs at least one matching impl. Try every
    /// head in a fresh scope, sharing the new equations with all other goals.
    /// An unknown result or an exhausted proof budget preserves the conflict.
    fn can_disagree(&mut self, mut goals: Vec<Goal<'a>>, eq: Equations<'a>, cursor: usize) -> bool {
        // An associated type in a bound can make two outputs equal.
        if self.outputs.iter().all(|(x, y)| x.same(*y, &eq)) || self.contradictory(&goals, &eq) {
            return false;
        }
        if cursor >= MAX_PROOF_DEPTH || self.remaining == 0 {
            return true;
        }
        let pending = goals
            .iter()
            .enumerate()
            .skip(cursor)
            .filter(|(_, goal)| goal.needs_witness(self.registry, &eq));
        let Some((i, &goal)) =
            pending.min_by_key(|(_, goal)| self.registry.rules(&goal.requirement.op).count())
        else {
            return true;
        };
        goals.swap(cursor, i);
        // The two impl heads own scopes 0 and 1. Each solved goal owns one more.
        let scope = cursor + 2;
        for candidate in self.registry.rules(&goal.requirement.op) {
            if self.remaining == 0 {
                return true;
            }
            self.remaining -= 1;
            let mut branch = eq.clone();
            if !goal.arguments().zip(candidate.head).all(|(arg, head)| {
                arg.unify(Pattern::new(head, candidate.vars, scope), &mut branch)
            }) {
                continue;
            }
            let mut branch_goals = goals.clone();
            branch_goals.extend(candidate.goals(scope));
            if self.can_disagree(branch_goals, branch, cursor + 1) {
                return true;
            }
        }
        false
    }

    fn contradictory(&mut self, goals: &[Goal<'a>], eq: &Equations<'a>) -> bool {
        let mut rigid = BTreeSet::new();
        let mut facts = Vec::new();
        let excluded: BTreeSet<_> = goals
            .iter()
            .filter(|g| g.requirement.excluded)
            .map(|g| &g.requirement.op)
            .collect();
        for &goal in goals {
            if !excluded.contains(&goal.requirement.op)
                && !self.registry.markers.contains(&goal.requirement.op)
            {
                continue;
            }
            let Some(args) = goal
                .arguments()
                .map(|t| t.instantiate(eq, &mut rigid, &mut self.remaining))
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            facts.push(Requirement {
                op: goal.requirement.op.clone(),
                excluded: goal.requirement.excluded,
                args,
            });
        }
        self.registry.contradictory(facts, rigid)
    }
}
