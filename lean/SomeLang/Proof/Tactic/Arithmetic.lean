import Lean
import SomeLang.Aggregate
import SomeLang.Numeric.Lemmas

/-!
Propose scalar facts when a checked operation blocks execution. A proposal
enters the continuation only after Lean proves its premises on this path.
-/

namespace SomeLang.Proof.Arithmetic

-- A linear function on an interval takes its extrema at the endpoints.
-- Apply this twice to cover all four sign combinations of a product.
private theorem scale {a b x y l u : Int} (h : a ≤ x ∧ x ≤ b)
    (ha : l ≤ a * y ∧ a * y ≤ u) (hb : l ≤ b * y ∧ b * y ≤ u) :
    l ≤ x * y ∧ x * y ≤ u := by
  rcases Int.le_total 0 y with pos | neg
  · exact ⟨Int.le_trans ha.1 (Int.mul_le_mul_of_nonneg_right h.1 pos),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right h.2 pos) hb.2⟩
  · exact ⟨Int.le_trans hb.1 (Int.mul_le_mul_of_nonpos_right h.2 neg),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right h.1 neg) ha.2⟩

private theorem product (x y a b c d l u : Int)
    (corners : (l ≤ c * a ∧ c * a ≤ u) ∧ (l ≤ d * a ∧ d * a ≤ u) ∧
      (l ≤ c * b ∧ c * b ≤ u) ∧ (l ≤ d * b ∧ d * b ≤ u))
    (inputs : (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d)) :
    l ≤ x * y ∧ x * y ≤ u := by
  obtain ⟨ac, ad, bc, bd⟩ := corners
  apply scale inputs.1
  · rw [Int.mul_comm a y]
    exact scale inputs.2 ac ad
  · rw [Int.mul_comm b y]
    exact scale inputs.2 bc bd

private theorem shiftRight (t : IntTy) (x : Int) (n : Nat) (hx : t.inRange x) :
    t.inRange (x.shiftRight n) := IntTy.inRange_shr hx n

private theorem square (x : Int) : 0 ≤ x * x := by
  simpa only [Int.pow_succ, Int.pow_one, Int.pow_zero, Int.one_mul] using Int.sq_nonneg x

-- The runtime has already branched on zero and signed overflow before
-- it checks the result. Use the truncating quotient and remainder here.
private theorem division (t : IntTy) (x y : Int)
    (h : t.inRange x ∧ t.inRange y ∧ (x ≠ t.minValue ∨ y ≠ -1)) :
    t.inRange (x.tdiv y) ∧ t.inRange (x.tmod y) ∧ t.inRange (x.tdiv y * y) ∧
    x.tdiv y * y + x.tmod y = x ∧
    (0 ≤ x → 0 ≤ x.tmod y) ∧ (0 ≤ x → 0 ≤ y → 0 ≤ x.tdiv y) ∧
    (0 < y → -y < x.tmod y ∧ x.tmod y < y) := by
  obtain ⟨hx, hy, safe⟩ := h
  refine ⟨IntTy.inRange_tdiv hx hy safe, IntTy.inRange_tmod hx hy, IntTy.inRange_tdiv_mul hx y,
    Int.tdiv_mul_add_tmod x y, Int.tmod_nonneg y, Int.tdiv_nonneg,
    fun pos => ⟨?_, Int.tmod_lt_of_pos x pos⟩⟩
  have := Int.tmod_lt_of_pos (-x) pos
  rw [Int.neg_tmod] at this
  omega

-- Keep the shared factor in the bound. Replacing it by its maximum
-- would lose the relation between a partial product and the dividend.
private theorem partialProduct (x i n : Int) (h : 0 ≤ x ∧ 0 ≤ i ∧ i ≤ n) :
    0 ≤ x.tdiv n * i ∧ x.tdiv n * i ≤ x.tdiv n * n ∧ x.tdiv n * n ≤ x := by
  obtain ⟨hx, lo, hi⟩ := h
  have q := Int.tdiv_nonneg hx (Int.le_trans lo hi)
  refine ⟨Int.mul_nonneg q lo, Int.mul_le_mul_of_nonneg_left hi q, ?_⟩
  rw [Int.mul_comm]
  exact Int.mul_tdiv_self_le hx

open Lean Meta Elab Tactic

-- Bounds guide instantiation. The product theorem checks both the input
-- intervals and the proposed extrema, including endpoints from guards.
private structure Bounds where
  low : Option Int := none
  high : Option Int := none

private def Bounds.atLeast (r : Bounds) (v : Int) : Bounds :=
  { r with low := some (max v (r.low.getD v)) }

private def Bounds.atMost (r : Bounds) (v : Int) : Bounds :=
  { r with high := some (min v (r.high.getD v)) }

private def literal? (e : Expr) : MetaM (Option Int) := do
  if e.hasFVar || e.hasMVar || e.approxDepth > 64 then return none
  let reduce := Kernel.whnf (← getEnv) (← getLCtx)
  let .ok v := reduce e | return none
  unless v.isAppOf ``Int.ofNat || v.isAppOf ``Int.negSucc do return none
  let .ok arg := reduce v.appArg! | return none
  let some n := arg.rawNatLit? | return none
  return some (if v.isAppOf ``Int.ofNat then .ofNat n else .negSucc n)

private abbrev Intervals := Std.HashMap Expr Bounds

private def interval (facts : Intervals) (x : Expr) : MetaM Bounds := do
  if let some n ← literal? x then return ⟨some n, some n⟩
  return facts.getD x {}

-- Read the guards in execution order. The guard i < n can then use the
-- upper bound of n from the entry. Negation swaps the sides and strictness.
private def compare (facts : Intervals) (ty a b : Expr) (strict positive : Bool) :
    MetaM Intervals := do
  unless ty.isConstOf ``Int do return facts
  let (a, b, strict) := if positive then (a, b, strict) else (b, a, !strict)
  let delta : Int := if strict then 1 else 0
  let left ← interval facts a
  let right ← interval facts b
  let facts := right.high.elim facts fun n => facts.insert a (left.atMost (n - delta))
  return left.low.elim facts fun n => facts.insert b (right.atLeast (n + delta))

-- Follow only conjunctions and reflected comparisons. Never search inside
-- a runtime state or assume a bound under a disjunction.
private partial def learn (facts : Intervals) (p : Expr) (positive := true) :
    MetaM Intervals := do
  let p := p.consumeMData
  match_expr p with
  | And a b =>
    if !positive then return facts
    learn (← learn facts a) b
  | Not a => learn facts a (!positive)
  | Eq _ lhs rhs =>
    let_expr Decidable.decide test _ := lhs | return facts
    unless rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false do return facts
    learn facts test (positive == rhs.isConstOf ``Bool.true)
  | IntTy.inRange t x => machine t x
  | Value.valid v =>
    let_expr Value.int t x := v | return facts
    machine t x
  | LT.lt t _ a b => compare facts t a b true positive
  | LE.le t _ a b => compare facts t a b false positive
  | GT.gt t _ a b => compare facts t b a true positive
  | GE.ge t _ a b => compare facts t b a false positive
  | _ => return facts
where
  machine t x := do
    unless positive do return facts
    let some lo ← literal? (mkApp (mkConst ``IntTy.minValue) t) | return facts
    let some hi ← literal? (mkApp (mkConst ``IntTy.maxValue) t) | return facts
    return facts.insert x (((facts.getD x {}).atLeast lo).atMost hi)

-- An index often occurs both before and after a constant increment.
-- Transfer the known endpoints without expanding arbitrary expressions.
private def bounds? (facts : Intervals) (x : Expr) : MetaM (Option (Int × Int)) := do
  let r ← interval facts x
  let r ← match_expr x with
    | HAdd.hAdd _ _ _ _ base step => offset r base step id
    | HSub.hSub _ _ _ _ base step => offset r base step Neg.neg
    | _ => pure r
  return (·, ·) <$> r.low <*> r.high
where
  offset (r : Bounds) (base step : Expr) (sign : Int → Int) : MetaM Bounds := do
    let some n ← literal? step | return r
    let prior ← interval facts base
    let lower := prior.low.elim r fun k => r.atLeast (k + sign n)
    return prior.high.elim lower fun k => lower.atMost (k + sign n)

private def productRule? (x y : Expr) : MetaM (Option Expr) := do
  let mut facts : Intervals := {}
  for h in ← getLCtx do facts ← learn facts h.type
  let some (a, b) ← bounds? facts x | return none
  let some (c, d) ← bounds? facts y | return none
  let l := min (min (a * c) (a * d)) (min (b * c) (b * d))
  let u := max (max (a * c) (a * d)) (max (b * c) (b * d))
  let rule := mkAppN (mkConst ``product) (#[x, y] ++ #[a, b, c, d, l, u].map toExpr)
  let corners := (← inferType rule).bindingDomain!
  return some (mkApp rule (← mkDecideProof corners))

private def applyRule? (rule : Expr) : TacticM (Option Expr) := do
  observing? <| withoutRecover do
    let mut proof := rule
    repeat
      let .forallE _ premise _ _ ← inferType proof | break
      let goal ← mkFreshExprSyntheticOpaqueMVar premise
      let [] ← evalTacticAt (← `(tactic| first
          | assumption
          | (try simp +decide [Value.valid, Fields.valid, Fields.ofList, IntTy.inRange, IntTy.width,
              IntTy.signed, IntTy.minValue, IntTy.maxValue] at *) <;> omega)) goal.mvarId!
        | failure
      proof := mkApp proof (← instantiateMVars goal)
    return proof

-- Instantiate distributivity only for products that occur on the path.
-- The linear solver can then relate consecutive iterations of a loop.
private def distribute? (x y : Expr) : Option Expr :=
  match_expr y with
  | HAdd.hAdd _ _ _ _ a b => some (mkApp3 (mkConst ``Int.mul_add) x a b)
  | HSub.hSub _ _ _ _ a b => some (mkApp3 (mkConst ``Int.mul_sub) x a b)
  | _ => none

private def quotient? (v : Expr) : Option (Expr × Expr) := do
  let_expr Int.tdiv x n := v | none
  return (x, n)

private def productFacts (x y : Expr) : TacticM (List Expr) := do
  -- Keep the quotient on the left in every bound and distribution.
  if (quotient? y).isSome && (quotient? x).isNone then
    return mkApp2 (mkConst ``Int.mul_comm) x y :: (← ordered y x)
  ordered x y
where
  ordered (x y : Expr) : TacticM (List Expr) := do
    let extra := if x == y then [mkApp (mkConst ``square) x] else (distribute? x y).toList
    if let some (dividend, divisor) := quotient? x then
      if divisor == y then return extra
      if let some bound ← applyRule? (mkApp3 (mkConst ``partialProduct) dividend y divisor) then
        return bound :: extra
    let some rule ← productRule? x y | return extra
    return (← applyRule? rule).toList ++ extra

private def factors? (v : Expr) : Option (Expr × Expr) :=
  match_expr v with
  | HMul.hMul a b _ _ x y => do
    guard (a.isConstOf ``Int && b.isConstOf ``Int)
    return (x, y)
  | Int.mul x y => some (x, y)
  | _ => none

def derive (guard : Expr) : TacticM (List Expr) := do
  let_expr Decidable.decide p _ := guard | return []
  let_expr IntTy.inRange t v := p | return []
  if let some (x, y) := factors? v then return ← productFacts x y
  match_expr v with
  | Int.tdiv x y => div t x y
  | Int.tmod x y => div t x y
  | HShiftRight.hShiftRight _ _ _ _ x n => shift t x n
  | Int.shiftRight x n => shift t x n
  | _ => return []
where
  shift t x n := do
    return (← applyRule? (mkApp3 (mkConst ``shiftRight) t x n)).toList
  div t x y := do
    let both := mkApp3 (mkConst ``division) t x y
    let result := (← inferType both).getForallBody
    if (← getLCtx).any (·.type == result) then return []
    return (← applyRule? both).toList

def relevant (target : Expr) : Bool :=
  target.approxDepth ≤ 64 && (target.find? fun e =>
    e.isAppOf ``IntTy.fromBits || e.isAppOf ``Int.tdiv || e.isAppOf ``Int.tmod ||
      (factors? e).isSome).isSome

private def noteProduct (e : Expr) : StateT MVarId TacticM Unit := do
  if e.hasLooseBVars then return
  let some (x, y) := factors? e | return
  for proof in ← liftM (productFacts x y) do
    let goal ← get
    set (← goal.note `bound proof).2

/-- Reuse scalar rules on ordinary contract premises and postconditions.
Keep universal arithmetic lemmas out of the SMT query. -/
def solve (g : MVarId) : TacticM Unit := g.withContext do
  let target ← instantiateMVars (← g.getType)
  -- Expr.forEach visits a shared product only once.
  let (_, goal) ← (target.forEach noteProduct).run g
  let [] ← evalTacticAt (← `(tactic| first
      | (first
        | apply Int.mul_pos
        | apply Int.mul_nonneg
        | apply Int.mul_le_mul
        | apply Int.tdiv_nonneg
        | apply Int.tmod_nonneg
        | apply Int.tmod_lt_of_pos
        | apply Int.tdiv_mul_add_tmod
        | apply IntTy.reinterpret_twice
        | apply IntTy.fromBits_toBits)
        <;> first | rfl | assumption | (try simp) <;> omega
      | omega)) goal | failure

end SomeLang.Proof.Arithmetic
