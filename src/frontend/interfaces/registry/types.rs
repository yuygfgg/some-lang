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
    let head = constructor(ty);
    let terms = children(ty);
    if terms.is_empty() {
        return head;
    }
    format!(
        "{head}({})",
        terms
            .into_iter()
            .map(type_key)
            .collect::<Vec<_>>()
            .join(",")
    )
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

// Unlike matching, coherence unifies two patterns, with distinct binders.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Pattern {
    Var(bool, String),
    App(String, Vec<Pattern>),
}

impl Pattern {
    pub fn new(ty: &Type, variables: &BTreeSet<String>, right: bool) -> Self {
        match bare_name(ty).filter(|n| variables.contains(*n)) {
            Some(n) => Self::Var(right, n.into()),
            None => Self::App(
                constructor(ty),
                children(ty)
                    .into_iter()
                    .map(|t| Self::new(t, variables, right))
                    .collect(),
            ),
        }
    }
    pub fn resolve(&self, bindings: &BTreeMap<Pattern, Pattern>) -> Self {
        match self {
            Self::Var(..) => bindings
                .get(self)
                .map_or_else(|| self.clone(), |p| p.resolve(bindings)),
            Self::App(head, children) => Self::App(
                head.clone(),
                children.iter().map(|p| p.resolve(bindings)).collect(),
            ),
        }
    }
    fn contains(&self, other: &Pattern) -> bool {
        self == other
            || matches!(self,Self::App(_,children) if children.iter().any(|p|p.contains(other)))
    }
    pub fn unify(&self, other: &Self, bindings: &mut BTreeMap<Pattern, Pattern>) -> bool {
        let a = self.resolve(bindings);
        let b = other.resolve(bindings);
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Self::Var(..), _) if !b.contains(&a) => {
                bindings.insert(a, b);
                true
            }
            (_, Self::Var(..)) if !a.contains(&b) => {
                bindings.insert(b, a);
                true
            }
            (Self::App(x, xs), Self::App(y, ys)) => {
                x == y
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| x.unify(y, bindings))
            }
            _ => false,
        }
    }
}
