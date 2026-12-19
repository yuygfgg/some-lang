use crate::frontend::ast::{PathType, Type, TypeKind, TypePathSegment};
use crate::ids::Span;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) type Bindings = BTreeMap<String, Type>;

pub(crate) fn named(name: &str, span: Span) -> Type {
    Type {
        kind: TypeKind::Path(PathType {
            segments: vec![TypePathSegment {
                name: name.to_owned(),
                name_span: span,
                args: Vec::new(),
                args_span: None,
            }],
            span,
        }),
        span,
        vacant: false,
    }
}

pub(crate) fn bare_name(ty: &Type) -> Option<&str> {
    let TypeKind::Path(path) = &ty.kind else {
        return None;
    };
    let [segment] = &path.segments[..] else {
        return None;
    };
    segment.args.is_empty().then_some(&segment.name)
}

// A constructor and its ordered children describe a type without source spans.
// Module binding has already given nominal and interface names their identities.
fn constructor(ty: &Type) -> String {
    let path_name = |path: &PathType| {
        path.segments
            .iter()
            .map(|s| format!("{}#{}", s.name, s.args.len()))
            .collect::<Vec<_>>()
            .join("::")
    };
    let name = match &ty.kind {
        TypeKind::Primitive(p) => p.as_str().into(),
        TypeKind::Path(p) => path_name(p),
        TypeKind::Dyn(p) => format!("dyn {}", path_name(p)),
        TypeKind::GeneratorFrame { .. } => "Frame#1".into(),
        TypeKind::Tuple(elements) if elements.is_empty() => "void".into(),
        TypeKind::Tuple(_) => "tuple".into(),
        TypeKind::InlineArray { length, .. } => format!("array:{:?}", length.value),
        TypeKind::Slice(_) => "slice".into(),
        TypeKind::Reference { mutable, .. } => if *mutable { "&mut" } else { "&" }.into(),
        TypeKind::Function { .. } => "fn".into(),
        TypeKind::Invalid => "<invalid>".into(),
    };
    if ty.vacant {
        format!("vacant {name}")
    } else {
        name
    }
}

fn children(ty: &Type) -> Vec<&Type> {
    match &ty.kind {
        TypeKind::Path(p) | TypeKind::Dyn(p) => p.segments.iter().flat_map(|s| &s.args).collect(),
        TypeKind::Tuple(v) => v.iter().collect(),
        TypeKind::GeneratorFrame { identity, .. } => vec![identity],
        TypeKind::InlineArray { element, .. }
        | TypeKind::Slice(element)
        | TypeKind::Reference {
            target: element, ..
        } => vec![element],
        TypeKind::Function { params, result } => {
            params.iter().chain(std::iter::once(&**result)).collect()
        }
        _ => Vec::new(),
    }
}

pub(crate) fn substitute(ty: &Type, env: &Bindings) -> Type {
    rewrite(ty, &mut |t| bare_name(t).and_then(|n| env.get(n)).cloned())
}

pub(super) fn rewrite(ty: &Type, transform: &mut impl FnMut(&Type) -> Option<Type>) -> Type {
    fn apply(ty: &mut Type, transform: &mut impl FnMut(&Type) -> Option<Type>) {
        if let Some(mut replacement) = transform(ty) {
            replacement.vacant |= ty.vacant;
            *ty = replacement;
        } else {
            for_each_child(ty, &mut |child| apply(child, transform));
        }
    }
    let mut result = ty.clone();
    apply(&mut result, transform);
    result
}

pub(super) fn for_each_child(ty: &mut Type, replace: &mut impl FnMut(&mut Type)) {
    match &mut ty.kind {
        TypeKind::Path(p) | TypeKind::Dyn(p) => p
            .segments
            .iter_mut()
            .flat_map(|s| &mut s.args)
            .for_each(replace),
        TypeKind::Tuple(v) => v.iter_mut().for_each(replace),
        TypeKind::GeneratorFrame {
            identity,
            arguments,
            yielded,
            ..
        } => {
            replace(identity);
            arguments.iter_mut().for_each(&mut *replace);
            replace(yielded);
        }
        TypeKind::InlineArray { element, .. }
        | TypeKind::Slice(element)
        | TypeKind::Reference {
            target: element, ..
        } => replace(element),
        TypeKind::Function { params, result } => {
            params.iter_mut().for_each(&mut *replace);
            replace(result);
        }
        _ => {}
    }
}

pub(crate) fn type_key(ty: &Type) -> String {
    let mut remaining = usize::MAX;
    bounded_type_key(ty, &mut remaining, usize::MAX).expect("a materialized type fits in memory")
}

/// A recursive impl can double its arguments at every step. Check the size
/// while building the key, before the next round of matching and substitution.
pub(super) fn bounded_type_key(ty: &Type, remaining: &mut usize, depth: usize) -> Option<String> {
    fn append(key: &mut String, ty: &Type, remaining: &mut usize, depth: usize) -> Option<()> {
        if *remaining == 0 || depth == 0 {
            return None;
        }
        *remaining -= 1;
        key.push_str(&constructor(ty));
        let terms = children(ty);
        if !terms.is_empty() {
            key.push('(');
            for (index, term) in terms.iter().enumerate() {
                if index != 0 {
                    key.push(',');
                }
                append(key, term, remaining, depth - 1)?;
            }
            key.push(')');
        }
        Some(())
    }
    let mut key = String::new();
    append(&mut key, ty, remaining, depth)?;
    Some(key)
}

pub(crate) fn same_type(a: &Type, b: &Type) -> bool {
    type_key(a) == type_key(b)
}

pub(crate) fn match_type(
    pattern: &Type,
    actual: &Type,
    variables: &BTreeSet<String>,
    env: &mut Bindings,
) -> bool {
    if let Some(var) = bare_name(pattern).filter(|v| variables.contains(*v)) {
        if let Some(value) = env.get(var) {
            return same_type(value, actual);
        }
        env.insert(var.to_owned(), actual.clone());
        return true;
    }
    let a = children(pattern);
    let b = children(actual);
    constructor(pattern) == constructor(actual)
        && a.len() == b.len()
        && a.into_iter()
            .zip(b)
            .all(|(p, t)| match_type(p, t, variables, env))
}

pub(in crate::frontend::interfaces) fn names_in(ty: &Type, into: &mut BTreeSet<String>) {
    if let Some(name) = bare_name(ty) {
        into.insert(name.to_owned());
    }
    for child in children(ty) {
        names_in(child, into);
    }
}

// Unlike one-way matching, coherence unifies two types. Each occurrence of
// an implementation gets its own scope, even during recursive proof search.
#[derive(Clone, Copy)]
pub(super) struct Pattern<'a> {
    ty: &'a Type,
    vars: &'a BTreeSet<String>,
    scope: usize,
}

type Variable<'a> = (usize, &'a str);
pub(super) type Equations<'a> = BTreeMap<Variable<'a>, Pattern<'a>>;

impl<'a> Pattern<'a> {
    pub fn new(ty: &'a Type, vars: &'a BTreeSet<String>, scope: usize) -> Self {
        Self { ty, vars, scope }
    }

    fn variable(self) -> Option<Variable<'a>> {
        bare_name(self.ty)
            .filter(|name| self.vars.contains(*name))
            .map(|name| (self.scope, name))
    }

    fn root(mut self, eq: &Equations<'a>) -> Self {
        while let Some(&bound) = self.variable().and_then(|v| eq.get(&v)) {
            self = bound;
        }
        self
    }

    pub fn unresolved(self, eq: &Equations<'a>) -> bool {
        self.root(eq).variable().is_some()
    }

    fn children(self) -> impl ExactSizeIterator<Item = Self> {
        children(self.ty)
            .into_iter()
            .map(move |ty| Self { ty, ..self })
    }

    // Repeated fields can share a variable. Visit each binding once even
    // when expanding all field types would take exponential space.
    fn contains(self, var: Variable<'a>, eq: &Equations<'a>) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = vec![self];
        while let Some(value) = pending.pop() {
            if let Some(key) = value.variable() {
                if key == var {
                    return true;
                }
                if seen.insert(key) {
                    pending.extend(eq.get(&key).copied());
                }
            } else {
                pending.extend(value.children());
            }
        }
        false
    }

    pub fn same(self, other: Self, eq: &Equations<'a>) -> bool {
        // Equality requires unification without adding any equations.
        let mut probe = eq.clone();
        self.unify(other, &mut probe) && probe.len() == eq.len()
    }

    pub fn unify(self, other: Self, eq: &mut Equations<'a>) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            let a = left.root(eq);
            let b = right.root(eq);
            let (variable, value) = match (a.variable(), b.variable()) {
                (Some(v), Some(w)) if v == w => continue,
                (Some(v), _) => (v, b),
                (_, Some(w)) => (w, a),
                (None, None) => {
                    if constructor(a.ty) != constructor(b.ty) {
                        return false;
                    }
                    // Only a substitution can revisit a pair of subtrees.
                    // Fingerprint the written types before any expansion.
                    if left.variable().is_some() || right.variable().is_some() {
                        let pair = ((a.scope, type_key(a.ty)), (b.scope, type_key(b.ty)));
                        if !seen.insert(pair) {
                            continue;
                        }
                    }
                    let (xs, ys) = (a.children(), b.children());
                    if xs.len() != ys.len() {
                        return false;
                    }
                    pending.extend(xs.zip(ys));
                    continue;
                }
            };
            if value.contains(variable, eq) {
                return false;
            }
            eq.insert(variable, value);
        }
        true
    }

    /// Bound the size and depth of the expanded type before allocating it.
    pub fn instantiate(
        self,
        eq: &Equations<'a>,
        rigid: &mut BTreeSet<String>,
        remaining: &mut usize,
    ) -> Option<Type> {
        let mut pending = vec![(self, 0)];
        while let Some((value, depth)) = pending.pop() {
            if *remaining == 0 || depth >= super::MAX_TYPE_DEPTH {
                return None;
            }
            *remaining -= 1;
            pending.extend(value.root(eq).children().map(|child| (child, depth + 1)));
        }
        Some(self.materialize(eq, rigid))
    }

    fn materialize(self, eq: &Equations<'a>, rigid: &mut BTreeSet<String>) -> Type {
        let value = self.root(eq);
        rewrite(value.ty, &mut |ty| {
            let param = bare_name(ty).filter(|p| value.vars.contains(*p))?;
            if let Some(bound) = eq.get(&(value.scope, param)) {
                return Some(bound.materialize(eq, rigid));
            }
            let fresh = format!("<overlap:{}:{param}>", value.scope);
            rigid.insert(fresh.clone());
            Some(named(&fresh, ty.span))
        })
    }
}
