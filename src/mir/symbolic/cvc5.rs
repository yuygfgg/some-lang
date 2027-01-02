//! A solver session owns one incremental cvc5 process. Each query declares
//! only its own symbols. No assertion or model survives the matching pop.

use super::query::{Answer, ModelValue as Value};
use super::Failure;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Default)]
pub(super) struct Solver(Option<Session>);

impl Solver {
    /// The encoder supplies declarations and assertions, then the names of
    /// scalar symbols to read from a satisfying model, in result order.
    pub(super) fn check(&mut self, script: &str, values: &[&str]) -> Result<Answer, Failure> {
        let mut session = match self.0.take() {
            Some(session) => session,
            None => Session::start()
                .map_err(|e| Failure::Unavailable(format!("cannot start cvc5: {e}")))?,
        };
        let answer = session
            .query(script, values)
            .map_err(|e| Failure::Internal(format!("cvc5: {e}")))?;
        // Reuse a session only after its response and scope are complete.
        self.0 = Some(session);
        Ok(answer)
    }
}

struct Session {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    command_bytes: usize,
}

/// cvc5 retains cached terms after pop. Reclaim them between independent
/// queries. This threshold limits reuse, never the size or number of queries.
const RESET_AFTER_BYTES: usize = 512 * 1024;

impl Session {
    fn start() -> io::Result<Self> {
        let mut child = Command::new("cvc5")
            .args(["--lang=smt2", "--incremental", "--produce-models"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        Ok(Self {
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            child,
            command_bytes: 0,
        })
    }

    fn query(&mut self, script: &str, values: &[&str]) -> io::Result<Answer> {
        let mut commands = String::with_capacity(script.len() + 96);
        if self.command_bytes >= RESET_AFTER_BYTES {
            commands.push_str("(reset)\n");
            self.command_bytes = 0;
        }
        if self.command_bytes == 0 {
            commands.push_str("(set-logic QF_LIA)\n");
        }
        commands.push_str("(push 1)\n");
        commands.push_str(script);
        commands.push_str("\n(check-sat)\n");
        self.command_bytes += commands.len();
        exchange(
            &mut self.input,
            &mut self.output,
            commands,
            &values.join(" "),
        )
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Finish ordinary checks in one round trip. For a requested model wait
/// for sat before issuing get-value. The echo also confirms a successful pop.
fn exchange(
    input: &mut impl Write,
    output: &mut impl BufRead,
    mut commands: String,
    names: &str,
) -> io::Result<Answer> {
    const FINISH: &str = "(pop 1)\n(echo \"done\")\n";
    if names.is_empty() {
        commands.push_str(FINISH);
    }
    input.write_all(commands.as_bytes())?;
    let mut reply = String::new();
    // Scalar results contain only the requested names and bounded integers.
    let mut reader = output.take(4096 + 64 * names.len() as u64);
    reader.read_line(&mut reply)?;
    let sat = match reply.trim() {
        "sat" => true,
        "unsat" => false,
        "unknown" => return Err(io::Error::other("returned unknown for a QF_LIA query")),
        "" => return Err(io::Error::other("missing check-sat response")),
        other => return Err(io::Error::other(format!("unexpected response: {other}"))),
    };
    if !names.is_empty() {
        if sat {
            writeln!(input, "(get-value ({names}))")?;
        }
        input.write_all(FINISH.as_bytes())?;
    }
    reply.clear();
    loop {
        let start = reply.len();
        if reader.read_line(&mut reply)? == 0 {
            return Err(io::Error::other("missing or oversized response"));
        }
        if reply[start..].trim() == "\"done\"" {
            reply.truncate(start);
            break;
        }
    }
    match (sat, names.is_empty(), reply.is_empty()) {
        (false, _, true) => Ok(Answer::Unsat),
        (true, true, true) => Ok(Answer::Sat(vec![])),
        (true, false, _) => model(&reply, names)
            .map(Answer::Sat)
            .ok_or_else(|| io::Error::other("invalid get-value response")),
        _ => Err(io::Error::other("unexpected output after check-sat")),
    }
}

/// Only compiler-generated symbol names, Booleans, and integer constants
/// occur here. Reject unexpected names, missing values, and trailing terms.
fn model(reply: &str, names: &str) -> Option<Vec<Value>> {
    let spaced = reply.replace('(', " ( ").replace(')', " ) ");
    let mut tokens = spaced.split_ascii_whitespace();
    let mut values = Vec::new();
    if tokens.next()? != "(" {
        return None;
    }
    for name in names.split_ascii_whitespace() {
        if tokens.next()? != "(" || tokens.next()? != name {
            return None;
        }
        let value = match tokens.next()? {
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "(" if tokens.next()? == "-" => {
                let int = format!("-{}", tokens.next()?).parse().ok()?;
                if tokens.next()? != ")" {
                    return None;
                }
                Value::Int(int)
            }
            int if int.as_bytes().iter().all(u8::is_ascii_digit) => Value::Int(int.parse().ok()?),
            _ => return None,
        };
        if tokens.next()? != ")" {
            return None;
        }
        values.push(value);
    }
    (tokens.next()? == ")" && tokens.next().is_none()).then_some(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_protocol_error_discards_the_session() {
        let mut solver = Solver::default();
        let error = solver.check("(assert undeclared)", &[]).unwrap_err();
        assert!(matches!(error, Failure::Internal(_)));
        assert!(solver.0.is_none());
        assert_eq!(solver.check("(assert false)", &[]).unwrap(), Answer::Unsat);
    }

    #[test]
    fn one_solver_isolates_names_and_assertions_between_queries() {
        let mut solver = Solver::default();
        let formula = "(declare-const v0 Int)
            (define-fun t1 () Int (* 2 v0))
            (declare-const v2 Bool)
            (assert (= v0 (- 9223372036854775808)))
            (assert v2)";
        let names = ["v2", "t1", "v0"];
        assert_eq!(
            solver.check(formula, &names).unwrap(),
            Answer::Sat(vec![
                Value::Bool(true),
                Value::Int(-18446744073709551616),
                Value::Int(-9223372036854775808)
            ])
        );
        let pid = solver.0.as_ref().unwrap().child.id();
        for _ in 0..3 {
            assert_eq!(
                solver
                    .check(&format!("{formula}\n(assert (>= t1 0))"), &names)
                    .unwrap(),
                Answer::Unsat
            );
            assert_eq!(
                solver
                    .check("(declare-const v0 Bool)\n(assert (not v0))", &[])
                    .unwrap(),
                Answer::Sat(vec![])
            );
            assert_eq!(solver.0.as_ref().unwrap().child.id(), pid);
        }
    }

    #[test]
    fn reset_preserves_checks_and_models_in_the_same_process() {
        let mut solver = Solver::default();
        let large = format!("; {}\n(assert false)", "x".repeat(RESET_AFTER_BYTES));
        assert_eq!(solver.check(&large, &[]).unwrap(), Answer::Unsat);
        let pid = solver.0.as_ref().unwrap().child.id();
        assert_eq!(
            solver
                .check("(declare-const v0 Int)\n(assert (= v0 7))", &["v0"])
                .unwrap(),
            Answer::Sat(vec![Value::Int(7)])
        );
        assert_eq!(solver.check("(assert false)", &[]).unwrap(), Answer::Unsat);
        let session = solver.0.as_ref().unwrap();
        assert!(session.command_bytes < RESET_AFTER_BYTES);
        assert_eq!(session.child.id(), pid);
    }

    #[test]
    fn model_requires_the_requested_scalars_in_order() {
        assert_eq!(
            model("((a false)\n  (b 18446744073709551615))\n", "a b"),
            Some(vec![Value::Bool(false), Value::Int(u64::MAX as i128)])
        );
        for malformed in [
            "((b 0) (a true))",
            "((a 0))",
            "((a 0) (b true)) extra",
            "((a 0) (b (div 1 2)))",
            "((a 0) (b (- 1))",
        ] {
            assert!(model(malformed, "a b").is_none());
        }
    }

    #[test]
    fn an_incomplete_or_invalid_response_cannot_prove_a_fact() {
        for response in [
            "unknown\n",
            "(error \"bad command\")\n",
            "unsat\n",
            "unsat\nsat\n\"done\"\n",
            "unsat\n(error \"bad pop\")\n\"done\"\n",
            "",
        ] {
            assert!(
                exchange(&mut Vec::new(), &mut response.as_bytes(), String::new(), "").is_err()
            );
        }
    }
}
