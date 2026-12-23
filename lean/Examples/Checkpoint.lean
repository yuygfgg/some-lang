import SomeLang.Proof

/-!
Describe a proposed loop checkpoint with symbolic locals. A proof must
still show that the initial run reaches the entire proposed state and
that each iteration reaches the next one. No operation here advances
the machine or supplies evidence of reachability.
-/

namespace SomeLang.Examples.Checkpoint

export SomeLang.Proof.Checkpoint (setInt)

end SomeLang.Examples.Checkpoint
