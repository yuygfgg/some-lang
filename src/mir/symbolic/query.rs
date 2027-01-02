//! Submit a closed question about one program point. The backend sees
//! locally generated names, never source text or unrelated type bounds.

use super::cvc5::Solver;
use super::terms::{Bool, Id, Int, Node, Terms};
use super::Failure;
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ModelValue {
    Bool(bool),
    Int(i128),
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum Answer {
    Unsat,
    Sat(Vec<ModelValue>),
}

/// One incremental solver per compiler pass. No process starts until
/// a question actually needs a decision.
#[derive(Default)]
pub(crate) struct Session {
    solver: RefCell<Solver>,
}

#[derive(Default)]
pub(super) struct Decisions {
    sat: BTreeMap<Bool, bool>,
    unique: BTreeMap<(Bool, Int), Option<u64>>,
}

impl Decisions {
    /// Return feasible arms in false, true order. A recorded history
    /// already has a witness. Operations since the last test can still
    /// exclude every continuation, even for a fresh Boolean.
    pub fn arms(
        &mut self,
        session: &Session,
        terms: &Terms,
        history: Bool,
        reach: Bool,
        test: Bool,
    ) -> Result<[bool; 2], Failure> {
        let path = terms.and(history, reach);
        let known = terms.known_under(path, test);
        if known.is_some()
            || (matches!(terms.node(test.0), Node::Input(None))
                && !terms.inputs(path.0).contains(&test.0))
        {
            let live = path == history || self.possible(session, terms, path)?;
            return Ok([false, true].map(|arm| live && known.is_none_or(|v| v == arm)));
        }
        Ok([
            self.possible(session, terms, terms.and(path, terms.not(test)))?,
            self.possible(session, terms, terms.and(path, test))?,
        ])
    }

    pub fn possible(
        &mut self,
        session: &Session,
        terms: &Terms,
        test: Bool,
    ) -> Result<bool, Failure> {
        if let Some(value) = test.known() {
            return Ok(value);
        }
        match terms.node(test.0) {
            Node::Input(None) => return Ok(true),
            Node::Not(b) if matches!(terms.node(b.0), Node::Input(None)) => return Ok(true),
            _ => {}
        }
        if let Some(&answer) = self.sat.get(&test) {
            return Ok(answer);
        }
        let answer = matches!(session.ask(terms, test, &[])?, Answer::Sat(_));
        self.sat.insert(test, answer);
        Ok(answer)
    }

    pub fn unique(
        &mut self,
        session: &Session,
        terms: &Terms,
        reach: Bool,
        index: Int,
    ) -> Result<Option<u64>, Failure> {
        if let Some(n) = terms.literal(index) {
            return Ok(n.try_into().ok());
        }
        if let Some(&answer) = self.unique.get(&(reach, index)) {
            return Ok(answer);
        }
        if matches!(terms.node(index.0), Node::Input(_))
            && !terms.inputs(reach.0).contains(&index.0)
        {
            return Ok(None);
        }
        // A model proposes a candidate. A second query must exclude every
        // other value on every continuing path to the index evaluation.
        let answer = match session.ask(terms, reach, &[index.0])? {
            Answer::Unsat => None,
            Answer::Sat(model) => {
                let [ModelValue::Int(n)] = model[..] else {
                    return Err(Failure::Internal("expected one integer index".into()));
                };
                let other = terms.not(terms.equal(index, terms.constant(n)));
                if self.possible(session, terms, terms.and(reach, other))? {
                    None
                } else {
                    n.try_into().ok()
                }
            }
        };
        self.unique.insert((reach, index), answer);
        Ok(answer)
    }
}

impl Session {
    pub(super) fn ask(&self, terms: &Terms, test: Bool, values: &[Id]) -> Result<Answer, Failure> {
        self.solver.borrow_mut().decide(terms, test, values)
    }
}
