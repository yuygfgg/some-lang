import SomeLang.FFI.Refine

/-!
Trusted clock replies for `src/native/io_async.c`. A program observes one
monotonic clock before its 64-bit nanosecond counter wraps. Successive
readings can be equal. The wall clock can change in either direction.
The native clock query can abort.
-/

namespace SomeLang.FFI.Time

def monotonicNs : Shadow [] (.int .u64) where
  total := false
  run input sample :=
    let current : Int := min sample.nat 18446744073709551615
    match input.history.find? (·.symbol == "some_time_monotonic_ns") with
    | some ⟨_, _, .int previous⟩ => .ret (.int (max previous current))
    | _ => .ret (.int current)

def unixMs : Shadow [] (.int .i64) where
  total := false
  run _ sample := .ret (.int (IntTy.i64.fromBits sample.nat))

some_lang refine "some_time_monotonic_ns" using monotonicNs
some_lang refine "some_time_unix_ms" using unixMs

theorem monotonicNs_after (previous : Int) (history : List Record) (sample : Sample) :
    ∃ n, monotonicNs.run
      { args := [], history := ⟨"some_time_monotonic_ns", [], .int previous⟩ :: history }
      sample = .ret (.int n) ∧ previous ≤ n :=
  ⟨_, rfl, Int.le_max_left _ _⟩

end SomeLang.FFI.Time
