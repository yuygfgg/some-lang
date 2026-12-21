import SomeLang

/-! A proof prefix cannot hide an assertion, a callback or a malformed
shadow. The caller always retains the operations before the boundary. -/

namespace ForeignTests
open SomeLang.Runtime SomeLang.Compiler.Prefix

private def body (blocks : List Block) : Body := ⟨[], 0, 0, blocks⟩
private def marked : Block := ⟨[.proofStart 0, .proofAssert 0 (.constant (.bool true))], .ret⟩
private def output (targets : List Nat := []) : Body :=
  body [⟨[], .external ⟨"output", ⟨[], .unit⟩, [(0, targets)]⟩⟩, ⟨[], .ret⟩]
private def caller (next : Term) (tailCall : Target := .direct 2) : Program where
  entry := 0
  layouts := []
  bodies := [
    body [⟨[], .call (.direct 1) [] 0 1⟩,
      ⟨marked.ops, .call tailCall [] 0 2⟩, ⟨[], next⟩],
    body [marked], output []]

private def p := caller .ret
#guard boundaries p [] == [1]
#guard boundaries p ["output"] == []
#guard (project p [1]).bodies[0]?.bind (·.blocks[1]?) == some ⟨marked.ops, .abort⟩
#guard boundaries (caller (.goto 1)) [] == []
#guard boundaries (caller (.branch (.constant (.bool false)) 0 2)) [] == []
#guard boundaries (caller (.switchTag 0 [(3, 0)])) [] == []
#guard boundaries (caller .ret (.callable 0 [1, 2])) [] == []
#guard boundaries (caller .ret (.direct 0)) [] == []
#guard boundaries (caller .ret (.spawn [2])) [] == []
#guard boundaries (caller .ret (.generatorResume 0)) [] == []
#guard boundaries {p with destructors := [(.unit, 1)]} [] == []
#guard boundaries {p with bodies := p.bodies.set 2 (output [1])} [] == []
#guard boundaries {p with bodies := p.bodies.set 2 (output [0])} [] == []

-- A malformed adapter cannot discharge an unvisited assertion.
private def stopped (fault : SomeLang.Fault) :=
  Assertion.scan 0 0 0 [] (.stopped (.failed ⟨0, 0, 0⟩ fault))

#guard stopped (.abort .sourceAbort) == none
#guard stopped .stalled == none
#guard stopped .foreignContract == some (.failed .foreignContract)
#guard stopped .invalidLayout == some (.failed .invalidLayout)
#guard stopped .unknownBody == some (.failed .unknownBody)

end ForeignTests
