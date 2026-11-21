//! Track generic bodies whose typed operations depend on interface selection.
use super::*;

#[derive(Default)]
pub(super) struct Specializations {
    pub(super) current: Option<String>,
    callers: BTreeMap<String, BTreeSet<String>>,
    required: BTreeSet<String>,
}

impl Specializations {
    pub(super) fn depends_on(&mut self, caller: String, callee: &str) {
        self.callers
            .entry(callee.into())
            .or_default()
            .insert(caller);
    }

    pub(super) fn references(&mut self, callee: &str) -> bool {
        if let Some(caller) = self.current.clone() {
            self.depends_on(caller, callee);
        }
        self.required.contains(callee)
    }

    pub(super) fn require_current(&mut self) {
        if let Some(name) = &self.current {
            self.required.insert(name.clone());
        }
    }

    pub(super) fn reference(&mut self, f: &FnDef, operation: bool) -> bool {
        if operation {
            self.require_current();
            return true;
        }
        if f.generics.is_empty() {
            return false;
        }
        if f.generics.iter().any(|p| !p.bounds.is_empty()) {
            self.required.insert(f.name.clone());
        }
        self.references(&f.name)
    }

    /// Finish before checking executable roots. An unconstrained forwarding
    /// function needs an instance when a reachable callee needs one.
    pub(super) fn close(&mut self) {
        let mut queue: Vec<_> = self.required.iter().cloned().collect();
        while let Some(callee) = queue.pop() {
            for caller in self.callers.remove(&callee).unwrap_or_default() {
                if self.required.insert(caller.clone()) {
                    queue.push(caller);
                }
            }
        }
        self.current = None;
    }
}

pub(super) fn generic_body(item: &Item) -> Option<String> {
    match &item.kind {
        ItemKind::Fn(f) | ItemKind::Destructor(f) if !f.generics.is_empty() => Some(f.name.clone()),
        ItemKind::Gen(g) if !g.generics.is_empty() => Some(g.name.clone()),
        ItemKind::Struct(s) if !s.generics.is_empty() => Some(super::layouts::key(&s.name)),
        ItemKind::Enum(e) if !e.generics.is_empty() => Some(super::layouts::key(&e.name)),
        _ => None,
    }
}
