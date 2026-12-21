import Examples.Contracts.Bytes.Append
import Examples.Contracts.Bytes.Compare
import SomeLang.Audit

/-! Check both contracts and their results on byte sequences. -/

open Lean SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Bytes

#check_mir_proof compareBytes_correct :
  ∀ xs ys : List UInt8, IntTy.usize.inRange xs.length → IntTy.usize.inRange ys.length →
    ∀ layouts : List Layout, Returns {compareBytes with layouts}
      [.bytes xs, .bytes ys] (.int .i32 (orderCode (compare xs ys)))

#check_mir_proof appendBytes_correct :
  ∀ (xs data : List UInt8) (capacity : Nat), xs.length ≤ capacity →
    capacityAfter xs.length capacity data.length < 2^64 →
    ∀ layouts : List Layout, Returns {appendBytes with layouts}
      [.unique (.byteArray xs capacity), .bytes data] .unit
      [.present (.byteArray (xs ++ data) (capacityAfter xs.length capacity data.length))]

#check_mir_proof appendBytes_overflow :
  ∀ (xs data : List UInt8) (capacity : Nat), xs.length ≤ capacity → capacity < 2^64 →
    IntTy.usize.inRange data.length → 2^64 ≤ capacityAfter xs.length capacity data.length →
    ∀ layouts : List Layout, Total {appendBytes with layouts}
      [.unique (.byteArray xs capacity), .bytes data] (fun out => ∃ pc, out = .failed pc .capacity)

-- Check the growth boundary without allocating the backing array.
example : capacityAfter (2^63 - 1) (2^63) 1 = 2^63 := by decide
example : capacityAfter (2^63 - 1) (2^63) 2 = 2^64 := by decide

run_cmd do
  let samples : List (List UInt8) := [[], [0], [0, 128], [0, 127, 255], [255]]
  for xs in samples do
    for ys in samples do
      let result := execute compareBytes [.bytes xs, .bytes ys] 10000
      unless result == .stopped (.returned (.int .i32 (lexOrder xs ys))) do
        throwError "unexpected comparison of {xs} and {ys}"

  let cases : List (List UInt8 × Nat × List UInt8 × Nat) :=
    [([], 0, [], 0), ([], 0, [255], 1), ([], 0, [1, 3, 7, 11, 19], 8),
     ([255], 4, [0, 128], 4), ([1, 2], 3, [3, 4], 6), ([0, 0, 0], 3, [0], 6)]
  for (xs, start, data, stop) in cases do
    let result := execute appendBytes [.unique (.byteArray xs start), .bytes data] 10000
    unless result == .stopped (.returned .unit [.present (.byteArray (xs ++ data) stop)]) do
      throwError "unexpected append of {data} to {xs} with capacity {start}"
