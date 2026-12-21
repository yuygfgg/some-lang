import SomeLang.Aggregate.Range

/-!
Complete fields represent a list of initialized values. Slicing and
replacement commute with this representation, including empty slices.
-/

namespace SomeLang.Fields

theorem length_ofList (xs : List Value) : (ofList xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem set_ofList (xs : List Value) (i : Nat) (x : Value) :
    (ofList xs).set i (some x) = ofList (xs.set i x) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons v xs => exact congrArg (present v) (ih xs)

theorem append_ofList (xs : List Value) (x : Value) :
    (ofList xs).append x = ofList (xs ++ [x]) := by
  induction xs with
  | nil => rfl
  | cons v xs ih => exact congrArg (present v) ih

private theorem take?_ofList (xs : List Value) (n : Nat) :
    (ofList xs).take? n =
      if n ≤ xs.length then some (ofList (xs.take n)) else none := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change ((ofList xs).take? n).map (present x) = _
      rw [ih]
      by_cases inside : n ≤ xs.length <;> simp [inside, ofList]

theorem extract_ofList (xs : List Value) (start count : Nat) :
    (ofList xs).extract start count =
      if start + count ≤ xs.length then some (ofList ((xs.drop start).take count)) else none := by
  induction xs generalizing start with
  | nil =>
    cases start with
    | zero => simpa [extract] using take?_ofList [] count
    | succ i => simp [ofList, extract]
  | cons x xs ih =>
    cases start with
    | zero => simpa [extract] using take?_ofList (x :: xs) count
    | succ i =>
      change (ofList xs).extract i count = _
      rw [ih]
      simp [Nat.succ_add]

private theorem replaceHead (xs ys : List Value) :
    (ofList xs).replaceRange 0 (ofList ys) =
      if ys.length ≤ xs.length then some (ofList (ys ++ xs.drop ys.length)) else none := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [ofList]
  | cons y ys ih =>
    cases xs with
    | nil => simp [ofList, replaceRange]
    | cons x xs =>
      change ((ofList xs).replaceRange 0 (ofList ys)).map (present y) = _
      rw [ih]
      by_cases h : ys.length ≤ xs.length <;> simp [h, ofList]

theorem replaceRange_ofList (xs ys : List Value) (start : Nat) :
    (ofList xs).replaceRange start (ofList ys) =
      if start + ys.length ≤ xs.length then
        some (ofList (xs.take start ++ ys ++ xs.drop (start + ys.length)))
      else none := by
  induction start generalizing xs with
  | zero => simpa using replaceHead xs ys
  | succ i ih =>
    cases xs with
    | nil => simp [ofList, replaceRange, Nat.succ_add]
    | cons x xs =>
      change ((ofList xs).replaceRange i (ofList ys)).map (present x) = _
      rw [ih]
      by_cases h : i + ys.length ≤ xs.length <;> simp [h, Nat.succ_add, ofList]

theorem replaceRange_full {xs ys : List Value} (h : xs.length = ys.length) :
    (ofList xs).replaceRange 0 (ofList ys) = some (ofList ys) := by
  simp [replaceHead, ← h]

end SomeLang.Fields
