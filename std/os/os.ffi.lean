import SomeLang.FFI.Refine

/-!
Trusted replies for the process queries in `src/native/process.c`.
The program runs in one process on one target. The online processor
count can change between two calls.
-/

namespace SomeLang.FFI.OS

private def previous (input : Input) (symbol : String) (initial : Data) : Data :=
  match input.history.find? (·.symbol == symbol) with
  | some call => call.result
  | none => initial

def pid : Shadow [] (.int .u32) where
  run input sample :=
    let initial := max 1 (min sample.nat 4294967295)
    .ret (previous input "some_os_pid" (.int initial))

def isDarwin : Shadow [] .bool where
  run input sample :=
    .ret (previous input "some_os_is_darwin" (.bool sample.flag))

def cpuCount : Shadow [] (.int .usize) where
  run _ sample :=
    -- sysconf returns a signed long. The wrapper substitutes one on failure.
    .ret (.int (max 1 (min sample.nat 9223372036854775807)))

some_lang refine "some_os_pid" using pid
some_lang refine "some_os_is_darwin" using isDarwin
some_lang refine "some_os_cpu_count" using cpuCount

theorem cpuCount_positive (input : Input) (sample : Sample) :
    ∃ n, cpuCount.run input sample = .ret (.int n) ∧ 0 < n ∧ IntTy.usize.inRange n := by
  refine ⟨_, rfl, ?_⟩
  simp only [IntTy.inRange_usize]
  omega

example (sample : Sample) (n : Int) :
    pid.run { args := [], history := [⟨"some_os_cpu_count", [], .int 1⟩,
      ⟨"some_os_pid", [], .int n⟩] } sample = .ret (.int n) := by rfl

end SomeLang.FFI.OS
