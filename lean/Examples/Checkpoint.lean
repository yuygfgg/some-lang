import SomeLang.Proof

/-!
Describe a proposed loop checkpoint with symbolic locals. A proof must
still show that the initial run reaches the entire proposed state and
that each iteration reaches the next one. No operation here advances
the machine or supplies evidence of reachability.
-/

namespace SomeLang.Examples.Checkpoint

/-- Replace the contents of one existing local in a state template. -/
def setInt (s : Runtime.State) (slot : Nat) (ty : IntTy) (x : Int) : Runtime.State := Id.run do
  let some frame := s.stack.head? | return s
  let some id := frame.locals[slot]? | return s
  let some c := s.cells.get? id | return s
  return { s with cells := s.cells.insert id { c with value := some (.scalar (.int ty x)) } }

end SomeLang.Examples.Checkpoint
