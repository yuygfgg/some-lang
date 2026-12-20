import SomeLang.Machine

/-!
Resolve the body and block once per segment of straight-line execution.
The operation and terminator functions are the interpreter's own. The
equality with `run` also covers invalid points and intermediate faults.
-/

namespace SomeLang.Proof

/-- Number of instructions up to and including the current terminator.
An invalid point needs one step to expose the interpreter fault. -/
def blockSteps (p : Program) (s : State) : Nat :=
  let f := s.frame
  let ops := (p.bodies[f.body]?.bind fun b => b.blocks[f.block]?).map (·.ops.length)
  (ops.getD 0 - f.operation) + 1

private def finishBlock (p : Program) (body : Body) (term : Term) (stack : List Caller) :
    List Op → Frame → Status
  | [], f => Machine.dispatch p.bodies p.layouts f.point stack
      (Machine.terminator p.bodies p.layouts f body term)
  | op :: rest, f =>
    match Machine.operation body.forExecution f.locals op p.layouts with
    | .error fault => .stopped (.failed f.point fault)
    | .ok locals => finishBlock p body term stack rest
        { f with locals, operation := f.operation + 1 }

private theorem finishBlock_eq (p : Program) (body : Body) (block : Block) (stack : List Caller)
    (ops : List Op) (f : Frame) (atBody : p.bodies[f.body]? = some body)
    (atBlock : body.blocks[f.block]? = some block)
    (remaining : block.ops.drop f.operation = ops) (within : f.operation ≤ block.ops.length) :
    finishBlock p body block.term stack ops f =
      run p (ops.length + 1) (.running ⟨f, stack⟩) := by
  induction ops generalizing f with
  | nil =>
    have len := congrArg List.length remaining
    rw [List.length_drop, List.length_nil] at len
    have eq : f.operation = block.ops.length := by omega
    simp only [finishBlock, List.length_nil, Nat.zero_add, run_one, step, Machine.transition,
      Machine.bodyAt, atBody, bind, Except.bind, atBlock,
      List.getElem?_eq_none (Nat.le_refl block.ops.length), eq, ↓reduceIte]
  | cons op rest ih =>
    have head : block.ops[f.operation]? = some op := by rw [← List.head?_drop, remaining]; rfl
    have tail : block.ops.drop (f.operation + 1) = rest := by rw [← List.drop_drop, remaining]; rfl
    have more : f.operation + 1 ≤ block.ops.length :=
      (List.getElem?_eq_some_iff.mp head).choose
    rw [finishBlock, run_succ]
    simp only [step, Machine.transition, Machine.bodyAt, atBody, bind, Except.bind, atBlock, head]
    cases eval : Machine.operation body.forExecution f.locals op p.layouts with
    | error e => simp [Machine.dispatch]
    | ok locals =>
      exact ih { f with locals, operation := f.operation + 1 } atBody atBlock tail more

/-- Execute the rest of the block, including its terminator. -/
def runBlock (p : Program) (s : State) : Status :=
  match p.bodies[s.frame.body]? with
  | some body =>
    match body.blocks[s.frame.block]? with
    | some block =>
      if s.frame.operation ≤ block.ops.length then
        finishBlock p body block.term s.stack (block.ops.drop s.frame.operation) s.frame
      else step p s
    | none => step p s
  | none => step p s

theorem runBlock_eq (p : Program) (s : State) :
    runBlock p s = run p (blockSteps p s) (.running s) := by
  unfold runBlock blockSteps
  dsimp only
  cases atBody : p.bodies[s.frame.body]? with
  | none => simp [run_one]
  | some body =>
    cases atBlock : body.blocks[s.frame.block]? with
    | none => simp [atBlock, run_one]
    | some block =>
      simp only [Option.bind_some, atBlock, Option.map_some, Option.getD_some]
      split
      · rename_i within
        rw [finishBlock_eq p body block _ _ _ atBody atBlock rfl within, List.length_drop]
      · rename_i past
        rw [Nat.sub_eq_zero_of_le (by omega), run_one]

end SomeLang.Proof
