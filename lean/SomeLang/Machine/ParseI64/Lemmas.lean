import SomeLang.Machine.ParseI64
import SomeLang.Bytes

/-!
The bounded parser accepts exactly the decimal spellings of signed
64-bit integers. The specification computes a mathematical magnitude
without a machine limit and checks the range only once, at the end.
-/

namespace SomeLang
namespace ParseI64

def Decimal (bytes : List UInt8) : Prop :=
  bytes ≠ [] ∧ ∀ b ∈ bytes, 48 ≤ b.toNat ∧ b.toNat ≤ 57

def magnitude (bytes : List UInt8) : Nat := bytes.foldl accumulate 0

def Represents (text : List UInt8) (n : Int) : Prop :=
  IntTy.i64.inRange n ∧ ∃ bytes, Decimal bytes ∧
    (((text = bytes ∨ text = 43 :: bytes) ∧ n = (magnitude bytes : Int)) ∨
     (text = 45 :: bytes ∧ n = -(magnitude bytes : Int)))

private theorem prefix_le (xs : List UInt8) (acc : Nat) :
    acc ≤ xs.foldl accumulate acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (by unfold accumulate; omega) (ih _)

/-- A prefix larger than the chosen bound cannot become smaller later. -/
theorem scan_eq_some_iff {limit acc n : Nat} {xs : List UInt8} :
    scan limit acc xs = some n ↔
      (∀ b ∈ xs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧ n = xs.foldl accumulate acc ∧ n ≤ limit := by
  induction xs generalizing acc with
  | nil =>
    rw [scan]
    split <;> simp <;> omega
  | cons b xs ih =>
    rw [scan]
    by_cases bound : acc ≤ limit
    · simp [bound, ih, digit, List.foldl_cons, and_assoc]
    · have larger := prefix_le (b :: xs) acc
      simp only [List.foldl_cons] at larger
      simp [bound, List.foldl_cons]
      omega

theorem digits_eq_some_iff {negative : Bool} {xs : List UInt8} {n : Int} :
    digits negative xs = some n ↔
      Decimal xs ∧ n = signed negative (magnitude xs) ∧ IntTy.i64.inRange n := by
  unfold digits
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty, Decimal]
  · rename_i present
    simp only [Option.map_eq_some_iff, scan_eq_some_iff]
    have nonempty : xs ≠ [] := by simpa using present
    simp [Decimal, nonempty, magnitude, signed, and_assoc]
    cases negative <;> simp <;> grind

private theorem parse_decimal {xs : List UInt8} (decimal : Decimal xs) :
    parse xs = digits false xs := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    have bounds := decimal.2 b (by simp)
    have plus : b ≠ 43 := by intro eq; subst b; contradiction
    have minus : b ≠ 45 := by intro eq; subst b; contradiction
    simp [parse, plus, minus]

theorem parse_eq_some_iff {xs : List UInt8} {n : Int} :
    parse xs = some n ↔ Represents xs n := by
  constructor
  · intro ok
    cases xs with
    | nil => contradiction
    | cons b rest =>
      rw [parse] at ok
      split at ok
      · subst b
        obtain ⟨valid, eq, range⟩ := digits_eq_some_iff.mp ok
        exact ⟨range, rest, valid, .inl ⟨.inr rfl, eq⟩⟩
      split at ok
      · subst b
        obtain ⟨valid, eq, range⟩ := digits_eq_some_iff.mp ok
        exact ⟨range, rest, valid, .inr ⟨rfl, eq⟩⟩
      obtain ⟨valid, eq, range⟩ := digits_eq_some_iff.mp ok
      exact ⟨range, b :: rest, valid, .inl ⟨.inl rfl, eq⟩⟩
  · rintro ⟨range, bytes, valid, (⟨rfl | rfl, eq⟩ | ⟨rfl, eq⟩)⟩
    · rw [parse_decimal valid]
      exact digits_eq_some_iff.mpr ⟨valid, eq, range⟩
    · change digits false bytes = some _
      exact digits_eq_some_iff.mpr ⟨valid, eq, range⟩
    · change digits true bytes = some _
      exact digits_eq_some_iff.mpr ⟨valid, eq, range⟩

theorem parse_inRange {xs : List UInt8} {i : Int} (h : parse xs = some i) :
    IntTy.i64.inRange i := (parse_eq_some_iff.mp h).1

theorem parse_eq_none_iff {xs : List UInt8} :
    parse xs = none ↔ ¬ ∃ n, Represents xs n := by
  simp only [← parse_eq_some_iff]
  cases parse xs <;> simp

theorem Shape.encode_valid (shape : Shape) (xs : List UInt8) :
    (shape.encode (parse xs)).valid := by
  cases parsed : parse xs with
  | none => exact ⟨True.intro, True.intro⟩
  | some n => exact ⟨parse_inRange parsed, True.intro⟩

private theorem decode_reverse (xs rev : List UInt8) :
    decode (.bytes xs) rev = .ok (rev.reverse ++ xs) := by
  induction xs generalizing rev with
  | nil => simp [decode, Fields.bytes, Fields.ofList]
  | cons b xs ih =>
    change decode (.present (.int .u8 b.toNat) (.bytes xs)) rev = _
    have range : IntTy.u8.inRange b.toNat := by
      rw [IntTy.inRange_u8]
      have := b.toNat_lt
      omega
    simp [decode, range, ih]

@[simp] theorem decode_bytes (xs : List UInt8) : decode (.bytes xs) = .ok xs := by
  simpa using decode_reverse xs []

end ParseI64

attribute [scoped cbv_opaque] ParseI64.parse
attribute [scoped cbv_eval] ParseI64.decode_bytes

end SomeLang
