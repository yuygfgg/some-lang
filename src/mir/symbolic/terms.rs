//! Per-body, typed, quantifier-free scalar expressions. Nodes refer to earlier
//! nodes. Equal subexpressions share a name even when MIR uses different locals.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use crate::types::{IntType, IntTypeExt};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Id(pub usize);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Int(pub Id);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Bool(pub Id);

impl Bool {
    pub const FALSE: Self = Self(Id(0));
    pub const TRUE: Self = Self(Id(1));

    pub fn literal(value: bool) -> Self {
        if value {
            Self::TRUE
        } else {
            Self::FALSE
        }
    }

    pub fn known(self) -> Option<bool> {
        match self {
            Self::FALSE => Some(false),
            Self::TRUE => Some(true),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Node {
    // The ID of each input is its identity. Never intern an input.
    Input(Option<IntType>),
    Constant(i128),
    Add(Int, Int),
    Scale(i128, Int),
    Select(Bool, Int, Int),
    Truth(bool),
    Equal(Int, Int),
    Less(Int, Int),
    Not(Bool),
    And(Bool, Bool),
    Or(Bool, Bool),
    Iff(Bool, Bool),
}

impl Node {
    pub fn children(self) -> impl Iterator<Item = Id> {
        use Node::*;
        let mut children = [None; 3];
        match self {
            Input(_) | Constant(_) | Truth(_) => {}
            Not(Bool(x)) | Scale(_, Int(x)) => children[0] = Some(x),
            Add(Int(a), Int(b))
            | Equal(Int(a), Int(b))
            | Less(Int(a), Int(b))
            | And(Bool(a), Bool(b))
            | Or(Bool(a), Bool(b))
            | Iff(Bool(a), Bool(b)) => {
                children = [Some(a), Some(b), None];
            }
            Select(Bool(c), Int(a), Int(b)) => children = [Some(c), Some(a), Some(b)],
        }
        children.into_iter().flatten()
    }
}

#[derive(Default)]
struct Arena {
    nodes: Vec<Node>,
    named: BTreeMap<Node, Id>,
}

/// Construction only appends immutable nodes. This permits nested calls
/// such as `terms.and(reach, terms.less(i, j))`.
pub(super) struct Terms(RefCell<Arena>);

impl Default for Terms {
    fn default() -> Self {
        Self(RefCell::new(Arena {
            nodes: vec![Node::Truth(false), Node::Truth(true)],
            ..Arena::default()
        }))
    }
}

pub(super) fn bounds(kind: IntType) -> (i128, i128) {
    let bound = 1_i128 << (kind.width() - u32::from(kind.is_signed()));
    (if kind.is_signed() { -bound } else { 0 }, bound - 1)
}

impl Terms {
    fn intern(&self, node: Node) -> Id {
        let mut arena = self.0.borrow_mut();
        let id = Id(arena.nodes.len());
        if !matches!(node, Node::Input(_)) {
            let new = *arena.named.entry(node).or_insert(id);
            if new != id {
                return new;
            }
        }
        arena.nodes.push(node);
        id
    }

    pub fn node(&self, id: Id) -> Node {
        self.0.borrow().nodes[id.0]
    }

    /// Only visit the part of the DAG that contributes to this query.
    pub fn dependencies(&self, roots: &[Id]) -> BTreeSet<Id> {
        let mut seen = BTreeSet::new();
        let mut work = roots.to_vec();
        while let Some(id) = work.pop() {
            if seen.insert(id) {
                work.extend(self.node(id).children());
            }
        }
        seen
    }

    pub fn inputs(&self, root: Id) -> BTreeSet<Id> {
        let mut ids = self.dependencies(&[root]);
        ids.retain(|&id| matches!(self.node(id), Node::Input(_)));
        ids
    }

    pub fn predicate(&self) -> Bool {
        Bool(self.intern(Node::Input(None)))
    }

    pub fn integer(&self, kind: IntType) -> Int {
        Int(self.intern(Node::Input(Some(kind))))
    }

    pub fn constant(&self, n: impl Into<i128>) -> Int {
        Int(self.intern(Node::Constant(n.into())))
    }

    pub fn literal(&self, n: Int) -> Option<i128> {
        match self.node(n.0) {
            Node::Constant(c) => Some(c),
            _ => None,
        }
    }

    pub fn position(&self, n: Int) -> Option<u64> {
        self.literal(n)?.try_into().ok()
    }

    pub fn add(&self, a: Int, b: Int) -> Int {
        match (self.literal(a), self.literal(b)) {
            (Some(0), _) => return b,
            (_, Some(0)) => return a,
            (Some(x), Some(y)) => {
                if let Some(c) = x.checked_add(y) {
                    return self.constant(c);
                }
            }
            _ => {}
        }
        Int(self.intern(Node::Add(a.min(b), a.max(b))))
    }

    pub fn scale(&self, k: i128, x: Int) -> Int {
        if k == 1 {
            return x;
        }
        if k == 0 {
            return self.constant(0);
        }
        if let Some(c) = self.literal(x).and_then(|c| k.checked_mul(c)) {
            return self.constant(c);
        }
        Int(self.intern(Node::Scale(k, x)))
    }

    pub fn select(&self, c: Bool, a: Int, b: Int) -> Int {
        if a == b || c == Bool::TRUE {
            a
        } else if c == Bool::FALSE {
            b
        } else {
            Int(self.intern(Node::Select(c, a, b)))
        }
    }

    pub fn equal(&self, a: Int, b: Int) -> Bool {
        if a == b {
            return Bool::TRUE;
        }
        if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
            return Bool::literal(x == y);
        }
        Bool(self.intern(Node::Equal(a.min(b), a.max(b))))
    }

    pub fn less(&self, a: Int, b: Int) -> Bool {
        if a == b {
            return Bool::FALSE;
        }
        if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
            return Bool::literal(x < y);
        }
        Bool(self.intern(Node::Less(a, b)))
    }

    pub fn le(&self, a: Int, b: Int) -> Bool {
        self.not(self.less(b, a))
    }

    pub fn fits(&self, n: Int, kind: IntType) -> Bool {
        let (min, max) = bounds(kind);
        if let Node::Input(Some(from)) = self.node(n.0) {
            let (lo, hi) = bounds(from);
            if min <= lo && hi <= max {
                return Bool::TRUE;
            }
        }
        self.and(
            self.le(self.constant(min), n),
            self.le(n, self.constant(max)),
        )
    }

    pub fn not(&self, x: Bool) -> Bool {
        match self.node(x.0) {
            Node::Truth(b) => Bool::literal(!b),
            Node::Not(y) => y,
            _ => Bool(self.intern(Node::Not(x))),
        }
    }

    fn opposite(&self, a: Bool, b: Bool) -> bool {
        self.node(a.0) == Node::Not(b) || self.node(b.0) == Node::Not(a)
    }

    /// Recognize the test or its negation among the required conjuncts.
    /// The caller must still check whether the whole path is reachable.
    pub fn known_under(&self, path: Bool, test: Bool) -> Option<bool> {
        if let Some(value) = test.known() {
            return Some(value);
        }
        let mut pending = vec![path];
        let mut seen = BTreeSet::new();
        while let Some(term) = pending.pop() {
            if term == test {
                return Some(true);
            }
            if self.opposite(term, test) {
                return Some(false);
            }
            if let Node::And(a, b) = self.node(term.0) {
                if seen.insert(term) {
                    pending.extend([a, b]);
                }
            }
        }
        None
    }

    pub fn and(&self, a: Bool, b: Bool) -> Bool {
        if a == b || b == Bool::TRUE {
            return a;
        }
        if a == Bool::TRUE {
            return b;
        }
        if a == Bool::FALSE || b == Bool::FALSE || self.opposite(a, b) {
            return Bool::FALSE;
        }
        Bool(self.intern(Node::And(a.min(b), a.max(b))))
    }

    pub fn or(&self, a: Bool, b: Bool) -> Bool {
        if a == b || b == Bool::FALSE {
            return a;
        }
        if a == Bool::FALSE {
            return b;
        }
        if a == Bool::TRUE || b == Bool::TRUE || self.opposite(a, b) {
            return Bool::TRUE;
        }
        // A diamond with two continuing arms preserves its incoming guard.
        if let (Node::And(x, y), Node::And(z, w)) = (self.node(a.0), self.node(b.0)) {
            for (common, l, r) in [(x, y, (z, w)), (y, x, (z, w))] {
                if (common == r.0 && self.opposite(l, r.1))
                    || (common == r.1 && self.opposite(l, r.0))
                {
                    return common;
                }
            }
        }
        Bool(self.intern(Node::Or(a.min(b), a.max(b))))
    }

    pub fn iff(&self, a: Bool, b: Bool) -> Bool {
        if a == b {
            return Bool::TRUE;
        }
        if let Some(v) = a.known() {
            return if v { b } else { self.not(b) };
        }
        if let Some(v) = b.known() {
            return if v { a } else { self.not(a) };
        }
        Bool(self.intern(Node::Iff(a.min(b), a.max(b))))
    }
}
