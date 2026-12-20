import SomeLang.Proof.Plan
import SomeLang.Proof.Tactic.Storage

/-!
Keep arithmetic and symbolic indices visible to the solver. The evaluator
reduces concrete instructions and supplies an equality proof for each step.
-/

namespace SomeLang.Proof
open Lean Elab Tactic Meta

-- Keep arithmetic on symbolic inputs recognizable to omega.
attribute [scoped cbv_opaque] Int.add Int.sub Int.mul Int.tdiv Int.tmod
attribute [scoped cbv_opaque] Int.decLe Int.decLt Int.decEq instDecidableAnd instDecidableOr
attribute [scoped cbv_opaque] IntTy.fromBits IntTy.toBits Int.shiftRight Int.shiftLeft Int.toNat

-- Preserve length, offset and negation on symbolic slices. Concrete
-- stacks, block lists and branch decisions must still reduce.
attribute [scoped cbv_opaque] List.length Bool.not Bool.and Nat.decLe Nat.decLt Nat.sub Nat.beq
attribute [scoped cbv_eval] List.length_nil List.length_cons Nat.zero_add Bool.not_false Bool.not_true
attribute [scoped cbv_eval] Bool.and_true Bool.and_false Bool.true_and Bool.false_and

-- Slice bounds can be natural numbers embedded in an integer expression.
@[scoped cbv_eval] private theorem toNat_ofNat (n : Nat) : (Int.ofNat n).toNat = n := rfl

-- The ground arithmetic evaluator recognizes integer literals. Normalize
-- concrete lengths to that syntax before subtracting the slice offset.
scoped cbv_simproc cbv_eval lengthLiteral (Int.ofNat _) := fun e => do
  let some n := Sym.getNatValue? e.appArg! | return .rfl
  let literal ← Sym.share <| toExpr (Int.ofNat n)
  return .step literal (← Sym.mkEqRefl literal)

-- For a symbolic index, expose a guard at each cell. An opaque pattern
-- match on the index would block every subsequent instruction.
@[scoped cbv_eval] private theorem get_present (x : Value) (rest : Fields) (i : Nat) :
    (Fields.present x rest).get? i =
      if i = 0 then some (some x) else rest.get? (i - 1) := by cases i <;> rfl

@[scoped cbv_eval] private theorem get_vacant (rest : Fields) (i : Nat) :
    (Fields.vacant rest).get? i =
      if i = 0 then some none else rest.get? (i - 1) := by cases i <;> rfl

@[scoped cbv_eval] private theorem set_present (x : Value) (rest : Fields) (i : Nat) (v : Option Value) :
    (Fields.present x rest).set i v =
      if i = 0 then Fields.cons v rest else .present x (rest.set (i - 1) v) := by cases i <;> rfl

@[scoped cbv_eval] private theorem set_vacant (rest : Fields) (i : Nat) (v : Option Value) :
    (Fields.vacant rest).set i v =
      if i = 0 then Fields.cons v rest else .vacant (rest.set (i - 1) v) := by cases i <;> rfl

namespace VCG

-- A user can split the result of an abstract primitive with `cases h : f x`.
-- Reapply that equation when the machine reaches the same primitive. A
-- constructor containing another opaque operation could reintroduce a redex.
def knownConstructor (goal : MVarId) : MetaM (Option MVarId) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let opaqueDecls ← Meta.Tactic.Cbv.cbvOpaque
  let symbolic := fun e : Expr => e.isApp && e.getAppFn.constName?.any opaqueDecls.contains
  for decl in ← getLCtx do
    let_expr Eq _ lhs rhs := decl.type.consumeMData | continue
    unless symbolic lhs && (← isConstructorApp rhs) do continue
    if (rhs.find? symbolic).isSome || (target.find? (· == lhs)).isNone then continue
    let step ← goal.rewrite target (mkFVar decl.fvarId)
    unless step.mvarIds.isEmpty do throwError "incomplete branch equality"
    return some (← goal.replaceTargetEq step.eNew step.eqProof)
  return none

private theorem boolIdentity (b : Bool) :
    Bool.rec (motive := fun _ => Bool) false true b = b := by cases b <;> rfl

private theorem boolOr (x y : Bool) :
    Bool.rec (motive := fun _ => Bool) x true y = (y || x) := by cases y <;> rfl

private theorem unequal (x y : Nat) : x.beq y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

-- Restore standard arithmetic notation after evaluating a symbolic guard.
private theorem integerAdd (x y : Int) : Int.add x y = x + y := rfl
private theorem integerSub (x y : Int) : Int.sub x y = x - y := rfl
private theorem integerMul (x y : Int) : Int.mul x y = x * y := rfl

private theorem nonnegative (x : Int) : x.NonNeg ↔ 0 ≤ x := by
  change x.NonNeg ↔ (x - 0).NonNeg
  simp

def discharge (g : MVarId) : TacticM (List MVarId) := do
  let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if target.isAppOf ``Plan.check then
    let remaining ← evalTacticAt (← `(tactic| cbv)) g
    for goal in remaining do appendTagSuffix goal (.mkSimple "invalid cutpoint bindings")
    return remaining
  -- Check contradictory guards before simplification turns a negated
  -- range into an implication and loses the direct contradiction.
  let prove ← `(tactic|
    (try contradiction)
    <;> (try simp_all [Plan.loop, Plan.join, Plan.range, Plan.named, Plan.withRange,
      IntTy.width, IntTy.signed, IntTy.minValue, integerAdd, integerSub, integerMul,
      nonnegative, boolIdentity, boolOr, unequal, Int.tdiv_eq_ediv_of_nonneg])
    <;> (try omega)
    <;> (try grind [→ List.Perm.length_eq]))
  evalTacticAt prove g

-- Test the path assumptions in isolation. Applying a tactic to the full
-- machine goal can force reduction of an unreachable continuation.
def impossible (goal : MVarId) : TacticM Bool := goal.withContext do
  let attempt ← observing? <| withoutRecover do
    let absurd ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let solve ← `(tactic| first
      | contradiction
      | (try simp_all [integerAdd, integerSub, integerMul, boolIdentity, boolOr,
          unequal, Int.tdiv_eq_ediv_of_nonneg]) <;> omega)
    let [] ← evalTacticAt solve absurd.mvarId! | failure
    instantiateMVars absurd
  let some proof := attempt | return false
  goal.assign (mkApp2 (mkConst ``False.elim [.zero]) (← goal.getType) proof)
  return true

end VCG
end SomeLang.Proof
