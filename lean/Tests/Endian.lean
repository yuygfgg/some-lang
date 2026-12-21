import Examples.Contracts.Bytes.Write

/-! Check the public endian conversions against independent test vectors. -/

open Lean SomeLang SomeLang.Examples.Contracts.Bytes

private def checkRead (little : Bool) (xs : List UInt8) (value : Option Nat) : IO Unit := do
  let program := if little then readLe else readBe
  let result := (Runtime.execute program [.bytes xs] 10000).observe
  unless readNumber little xs == value && readSpec little xs == value &&
      result == .stopped (.returned (readResult little xs)) do
    throw <| IO.userError s!"unexpected read for {repr xs} (little={little}): {repr result}"

private def checkWrite (little : Bool) (xs : List UInt8)
    (value : Nat) (ok : Bool) (after : List UInt8) : IO Unit := do
  let program := if little then writeLe else writeBe
  let result := (Runtime.execute program [.uniqueSlice (.int .u8) (.bytes xs), .int .u64 value] 10000).observe
  let expected := Outcome.returned (.bool ok) [.present (.buffer (.int .u8) (.bytes after))]
  unless storeNumber little xs value == (ok, after) &&
      writeOK xs.length value == ok && writeBytes little xs value == after &&
      result == .stopped expected do
    throw <| IO.userError s!"unexpected write for {repr xs}, {value} (little={little}): {repr result}"

run_cmd do
  let vectors : List (Nat × List UInt8) := [
    (0xff, [0xff]),
    (0x0080, [0x00, 0x80]),
    (0x123456, [0x12, 0x34, 0x56]),
    (0x00800001, [0x00, 0x80, 0x00, 0x01]),
    (0x1020304050, [0x10, 0x20, 0x30, 0x40, 0x50]),
    (0x123456789abc, [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc]),
    (0xfedcba98765432, [0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32]),
    (0x8000000000000001, [0x80, 0, 0, 0, 0, 0, 0, 1]),
    (2 ^ 64 - 1, List.replicate 8 0xff)]
  for little in [true, false] do
    for (value, bigEndian) in vectors do
      let bytes := if little then bigEndian.reverse else bigEndian
      let before := List.replicate bytes.length (0xa5 : UInt8)
      checkRead little bytes (some value)
      checkWrite little before value true bytes
      if bytes.length < 8 then
        -- The first value above the limit must leave every byte intact.
        checkWrite little bytes (256 ^ bytes.length) false bytes
    for bytes in [[], [0, 1, 2, 3, 4, 5, 6, 7, 8]] do
      checkRead little bytes none
      checkWrite little bytes 0 false bytes
