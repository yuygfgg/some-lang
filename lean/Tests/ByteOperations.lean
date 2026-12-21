import Examples.Contracts.Bytes.Append
import Examples.Contracts.Bytes.Compare
import Examples.Contracts.Bytes.Find
import SomeLang.Audit

/-! Check runtime certificates and compare byte operations with independent results. -/

open Lean SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Bytes

#check_mir_proof compareBytes_correct :
  ∀ (xs ys : List UInt8) (fuel : Nat), checkedCompare xs ys fuel = true →
    Returns compareBytes [.bytes xs, .bytes ys] (.int .i32 (orderCode (compare xs ys)))

#check_mir_proof appendBytes_correct :
  ∀ (xs data : List UInt8) (capacity fuel : Nat),
    capacityAfter xs.length capacity data.length < 2^64 →
    checkedAppend xs data capacity fuel = true →
    Returns appendBytes [.unique (.byteArray xs capacity), .bytes data] .unit
      [.present (.byteArray (xs ++ data) (capacityAfter xs.length capacity data.length))]

#check_mir_proof appendBytes_overflow :
  ∀ (xs data : List UInt8) (capacity fuel : Nat),
    2^64 ≤ capacityAfter xs.length capacity data.length →
    checkedAppend xs data capacity fuel = true →
    Total appendBytes [.unique (.byteArray xs capacity), .bytes data]
      (fun out => ∃ pc, out = .failed pc .capacity)

-- Check the growth boundary without allocating the backing array.
example : capacityAfter (2^63 - 1) (2^63) 1 = 2^63 := by decide
example : capacityAfter (2^63 - 1) (2^63) 2 = 2^64 := by decide

run_cmd do
  let samples : List (List UInt8) := [[], [0], [0, 128], [0, 127, 255], [255]]
  for xs in samples do
    for ys in samples do
      unless checkedCompare xs ys 10000 && compareFrom xs ys 0 == lexOrder xs ys do
        throwError "unexpected comparison of {xs} and {ys}"
      unless checkedEqual xs ys 10000 && equalScan xs ys == decide (xs = ys) do
        throwError "unexpected equality of {xs} and {ys}"
      unless checkedFind xs ys 10000 && search xs ys == firstOccurrence xs ys do
        throwError "unexpected search for {ys} in {xs}"

  -- Reject a partial hit at the first position. Accept the last possible start.
  let repeated : List UInt8 := [0, 0, 1, 0, 0, 1, 2]
  for (needle, expected) in [([0, 1], 1), ([0, 0, 1], 0), ([0, 1, 2], 4), ([2], 6)] do
    unless checkedFind repeated needle 10000 && search repeated needle == some expected do
      throwError "unexpected first match for {needle}"

  let cases : List (List UInt8 × Nat × List UInt8 × Nat) :=
    [([], 0, [], 0), ([], 0, [255], 1), ([], 0, [1, 3, 7, 11, 19], 8),
     ([255], 4, [0, 128], 4), ([1, 2], 3, [3, 4], 6), ([0, 0, 0], 3, [0], 6)]
  for (xs, start, data, stop) in cases do
    unless checkedAppend xs data start 10000 &&
        appendSteps xs data start data.length == (xs ++ data, stop) do
      throwError "unexpected append of {data} to {xs} with capacity {start}"

  if checkedAppend [7] [] 0 10000 || checkedAppend [7] [8] 1 0 then
    throwError "append accepted malformed input or an unfinished execution"
