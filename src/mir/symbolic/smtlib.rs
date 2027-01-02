//! Encode a single self-contained QF_LIA query. All symbols have local
//! names and explicit types. Every bound used in the decision is in the key.

use super::cvc5::Solver;
use super::query::Answer;
use super::terms::{bounds, Bool, Id, Int, Node, Terms};
use super::Failure;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::{self, Write};

// A source expansion and the final program often analyze identical SDK
// bodies. Cache only complete, anonymous yes/no questions. No solver,
// candidate model, diagnostic, or body-local ID survives a session.
thread_local! {
    static ANSWERS: RefCell<Answers> = RefCell::new(Answers::default());
}

#[derive(Default)]
struct Answers {
    bytes: usize,
    sat: BTreeMap<Box<str>, bool>,
}

impl Answers {
    fn remember(&mut self, script: String, answer: &Answer) {
        const CAPACITY: usize = 2 * 1024 * 1024;
        if script.len() > CAPACITY {
            return;
        }
        if self.bytes + script.len() > CAPACITY {
            self.bytes = 0;
            self.sat.clear();
        }
        self.bytes += script.len();
        self.sat
            .insert(script.into_boxed_str(), matches!(answer, Answer::Sat(_)));
    }
}

impl Solver {
    pub(super) fn decide(
        &mut self,
        terms: &Terms,
        test: Bool,
        values: &[Id],
    ) -> Result<Answer, Failure> {
        let mut roots = vec![test.0];
        roots.extend_from_slice(values);
        let mut script = String::new();
        for id in terms.dependencies(&roots) {
            encode(&mut script, id, terms.node(id)).expect("write to string");
        }
        writeln!(script, "(assert {})", test.0).unwrap();
        if !values.is_empty() {
            let names: Vec<_> = values.iter().map(ToString::to_string).collect();
            let names: Vec<_> = names.iter().map(String::as_str).collect();
            return self.check(&script, &names);
        }
        if let Some(sat) = ANSWERS.with_borrow(|a| a.sat.get(script.as_str()).copied()) {
            return Ok(if sat {
                Answer::Sat(Vec::new())
            } else {
                Answer::Unsat
            });
        }
        let answer = self.check(&script, &[])?;
        ANSWERS.with_borrow_mut(|a| a.remember(script, &answer));
        Ok(answer)
    }
}

struct Numeral(i128);

impl fmt::Display for Numeral {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 < 0 {
            write!(f, "(- {})", self.0.unsigned_abs())
        } else {
            self.0.fmt(f)
        }
    }
}

impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "t{}", self.0)
    }
}

/// Each shared subexpression has one definition. Even a chain of diamonds
/// in the control-flow graph needs only linear space on the wire.
fn encode(s: &mut String, id: Id, node: Node) -> fmt::Result {
    use Node::*;
    match node {
        Input(None) => writeln!(s, "(declare-const {id} Bool)"),
        Input(Some(kind)) => {
            let (min, max) = bounds(kind);
            writeln!(s, "(declare-const {id} Int)")?;
            writeln!(s, "(assert (<= {} {id} {max}))", Numeral(min))
        }
        Constant(n) => writeln!(s, "(define-fun {id} () Int {})", Numeral(n)),
        Add(Int(a), Int(b)) => writeln!(s, "(define-fun {id} () Int (+ {a} {b}))"),
        Scale(n, Int(x)) => writeln!(s, "(define-fun {id} () Int (* {} {x}))", Numeral(n)),
        Select(Bool(c), Int(a), Int(b)) => {
            writeln!(s, "(define-fun {id} () Int (ite {c} {a} {b}))")
        }
        Truth(v) => writeln!(s, "(define-fun {id} () Bool {v})"),
        Equal(Int(a), Int(b)) | Iff(Bool(a), Bool(b)) => {
            writeln!(s, "(define-fun {id} () Bool (= {a} {b}))")
        }
        Less(Int(a), Int(b)) => writeln!(s, "(define-fun {id} () Bool (< {a} {b}))"),
        Not(Bool(x)) => writeln!(s, "(define-fun {id} () Bool (not {x}))"),
        And(Bool(a), Bool(b)) => writeln!(s, "(define-fun {id} () Bool (and {a} {b}))"),
        Or(Bool(a), Bool(b)) => writeln!(s, "(define-fun {id} () Bool (or {a} {b}))"),
    }
}
