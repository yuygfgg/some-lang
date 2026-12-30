// The two Rust controls share all cursor and link operations. Both
// borrow guards from a live handle and fail immediately on contention.
use std::ops::DerefMut;

#[cfg(arc_mutex)]
use std::sync::{Arc as Owner, Mutex as Cell};
#[cfg(rc_cell)]
use std::{cell::RefCell as Cell, rc::Rc as Owner};

#[derive(Clone)]
struct Link(Owner<Cell<Option<Node>>>);

struct Node {
    prev: Link,
    value: Option<i64>,
    next: Link,
}

impl Link {
    fn new(node: Option<Node>) -> Self {
        Self(Owner::new(Cell::new(node)))
    }

    fn claim(&self) -> impl DerefMut<Target = Option<Node>> + '_ {
        #[cfg(rc_cell)]
        return self.0.try_borrow_mut().unwrap();
        #[cfg(arc_mutex)]
        return self.0.try_lock().unwrap();
    }

    fn following(&self) -> Self {
        self.claim().as_ref().unwrap().next.clone()
    }

    fn detach(&self) -> Node {
        self.claim().take().unwrap()
    }
}

pub struct List {
    root: Link,
    count: usize,
}

impl List {
    pub fn new() -> Self {
        let root = Link::new(None);
        *root.claim() = Some(Node {
            prev: root.clone(),
            value: None,
            next: root.clone(),
        });
        Self { root, count: 0 }
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn push_back(&mut self, value: i64) {
        let right = self.root.clone();
        let (left, item) = {
            let mut slot = right.claim();
            let prev = &mut slot.as_mut().unwrap().prev;
            let item = Link::new(Some(Node {
                prev: prev.clone(),
                value: Some(value),
                next: right.clone(),
            }));
            (std::mem::replace(prev, item.clone()), item)
        };
        // In an empty list both neighbors are the sentinel.
        left.claim().as_mut().unwrap().next = item;
        self.count += 1;
    }

    pub fn iter(&self) -> impl Iterator<Item = i64> + '_ {
        let mut at = self.root.clone();
        std::iter::from_fn(move || {
            at = at.following();
            at.claim().as_ref().unwrap().value
        })
    }

    pub fn pop_back(&mut self) -> Option<i64> {
        let mut at = self.root.clone();
        let last = at.claim().as_ref().unwrap().prev.clone();
        at = last;
        let node = {
            let mut slot = at.claim();
            slot.as_ref().unwrap().value?;
            slot.take().unwrap()
        };
        node.prev.claim().as_mut().unwrap().next = node.next.clone();
        node.next.claim().as_mut().unwrap().prev = node.prev;
        // The cursor moves to the successor before it goes out of scope.
        at = node.next;
        self.count -= 1;
        drop(at);
        node.value
    }
}

impl Drop for List {
    fn drop(&mut self) {
        let mut node = self.root.detach();
        for _ in 0..self.count {
            node = node.next.detach();
        }
    }
}
