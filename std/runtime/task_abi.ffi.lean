import SomeLang.FFI.Refine
import SomeLang.Runtime.Assertion.Foreign

/-!
Trusted descriptor replies for `src/native/io_wait.c`. Each call can
block or stop. A normal return can report a short transfer, an OS error
or a local timeout. External file contents and offsets are unconstrained.
-/

namespace SomeLang.FFI.IO

-- The runtime reserves INT32_MIN for expiration of a nonzero deadline.
private def transfer (size : Nat) (deadline : Int) (sample : Sample)
    (writes : Int → Writes) : Action :=
  let n := sample.between (if deadline = 0 then -2147483647 else -2147483648)
    (min size 9223372036854775807)
  .ret (.int n) (writes n)

def CountValid (size : Nat) (deadline n : Int) : Prop :=
  -2147483648 ≤ n ∧ n ≤ size ∧ IntTy.i64.inRange n ∧ (deadline = 0 → -2147483648 < n)

private theorem count_bounds (size : Nat) (deadline : Int) (sample : Sample) :
    CountValid size deadline (sample.between (if deadline = 0 then -2147483647 else -2147483648)
      (min size 9223372036854775807)) := by
  simp only [CountValid, Sample.between, IntTy.inRange_i64]
  split <;> omega

-- The storage length stays concrete even when the read count is symbolic.
-- On error, restoring the descriptor flags may have failed after a read.
-- In that case any byte can differ from its original value.
private def contents (dst : List UInt8) (n : Int) (sample : Sample) : List UInt8 :=
  dst.zipIdx.map fun item =>
    if n < 0 ∨ item.2 < n then sample.byte 1 item.2 else item.1

def read : Shadow [.scalar (.int .i32), .bytes true, .scalar (.int .u64)] (.int .i64) where
  total := false
  run input sample :=
    match input.args with
    | [.int _, .bytes dst, .int deadline] =>
      transfer dst.length deadline sample fun n => [(1, contents dst n sample)]
    | _ => .invalid

def write : Shadow [.scalar (.int .i32), .bytes false, .scalar (.int .u64)] (.int .i64) where
  total := false
  run input sample :=
    match input.args with
    | [.int _, .bytes src, .int deadline] =>
      transfer src.length deadline sample fun _ => []
    | _ => .invalid
  replies := some ⟨by
    rintro ⟨args, results, history⟩ sample valid
    cases valid with
    | int rest =>
      cases rest with
      | bytes rest =>
        cases rest with
        | int rest =>
          cases rest
          exact ⟨_, rfl, (count_bounds ..).2.2.1⟩⟩

private def status (deadline : Int) (sample : Sample) : Action :=
  .ret (.int (sample.between (if deadline = 0 then -2147483647 else -2147483648) 0))

def fdOpen : Shadow [.bytes false, .scalar (.int .i32)] (.int .i32) where
  total := false
  run _ sample :=
    .ret (.int (sample.between (-2147483647) 2147483647))

def fdStatus : Shadow [.scalar (.int .i32)] (.int .i32) where
  total := false
  run _ := status 0
  replies := some ⟨by
    intro input sample _
    refine ⟨_, rfl, ?_⟩
    simp [Scalar.accepts] <;> omega⟩

def fdSetLength : Shadow [.scalar (.int .i32), .scalar (.int .i64)] (.int .i32) where
  total := false
  run _ := status 0

def fdWait : Shadow [.scalar (.int .i32), .scalar .bool, .scalar (.int .u64)] (.int .i32) where
  total := false
  run input sample :=
    match input.args with
    | [.int _, .bool _, .int deadline] => status deadline sample
    | _ => .invalid

some_lang refine "sl_std_fd_read" using read
some_lang refine "sl_std_fd_write" using write
some_lang refine "sl_std_fd_open" using fdOpen
some_lang refine "sl_std_fd_close" using fdStatus
some_lang refine "sl_std_fd_sync_all" using fdStatus
some_lang refine "sl_std_fd_set_len" using fdSetLength
some_lang refine "sl_std_fd_wait" using fdWait

theorem read_reply (fd deadline : Int) (dst : List UInt8) (sample : Sample)
    (history : List Record := []) :
    ∃ (n : Int) (after : List UInt8),
      read.run { args := [.int fd, .bytes dst, .int deadline], history } sample =
        .ret (.int n) [(1, after)] ∧
      CountValid dst.length deadline n ∧ after.length = dst.length ∧
      (0 ≤ n → after.drop n.toNat = dst.drop n.toNat) := by
  refine ⟨_, _, rfl, count_bounds .., ?_, ?_⟩
  · simp [contents]
  intro ok
  generalize Sample.between _ _ _ = n at ok ⊢
  apply List.ext_getElem
  · simp [contents]
  intro i _ _
  simp [contents]
  omega

theorem write_reply (fd deadline : Int) (src : List UInt8) (sample : Sample)
    (history : List Record := []) :
    ∃ n, write.run { args := [.int fd, .bytes src, .int deadline], history } sample = .ret (.int n) ∧
      CountValid src.length deadline n :=
  ⟨_, rfl, count_bounds src.length deadline sample⟩

/-- The selected descriptor writer returns a valid byte count or stops
before returning to the caller. The region preserves the input slice and
records the reply in the actual runtime state. -/
theorem write_region {body site : Nat} {s : Runtime.State}
    {r : Runtime.Assertion.IntRequest} {fd deadline : Int} {src : List UInt8}
    (ready : r.Ready s) (selected : r.handler s = write.erase) (result : r.result = .i64)
    (args : r.args = [.int fd, .bytes src, .int deadline]) :
    Runtime.Assertion.Region body site s (fun t =>
      ∃ n, CountValid src.length deadline n ∧ t = r.returned s n) := by
  apply ready.region
  obtain ⟨n, reply, valid⟩ := write_reply fd deadline src
    (s.world.oracle.sample s.world.cursor) s.world.history
  refine ⟨n, result.symm ▸ valid.2.2.1, valid, ?_⟩
  rw [selected, args]
  exact reply

-- Demonstrate that the sample representation covers every allowed reply.
-- On failure the final buffer is independent of the error number.
private def witness (n : Int) (chunk : List UInt8) : Sample where
  flag := decide (n < 0)
  nat := if n < 0 then (-n - 1).toNat else n.toNat
  argument _ := 0
  byte _ i := chunk[i]?.getD 0

private theorem transfer_witness {size : Nat} {deadline n : Int} (h : CountValid size deadline n)
    (chunk : List UInt8) (writes : Int → Writes) :
    transfer size deadline (witness n chunk) writes = .ret (.int n) (writes n) := by
  have eq : (witness n chunk).between (if deadline = 0 then -2147483647 else -2147483648)
      (min size 9223372036854775807) = n := by
    simp only [CountValid, IntTy.inRange_i64] at h
    simp only [Sample.between, Sample.signed, witness, decide_eq_true_eq]
    split <;> split <;> omega
  unfold transfer
  rw [eq]

theorem read_possible (fd deadline n : Int) (dst after : List UInt8)
    (valid : CountValid dst.length deadline n) (size : after.length = dst.length)
    (suffix : 0 ≤ n → after.drop n.toNat = dst.drop n.toNat) (history : List Record := []) :
    ∃ sample, read.run { args := [.int fd, .bytes dst, .int deadline], history } sample =
      .ret (.int n) [(1, after)] := by
  refine ⟨witness n after, ?_⟩
  have bytes : contents dst n (witness n after) = after := by
    apply List.ext_getElem
    · simp [contents, size]
    intro i _ inside
    simp [contents, witness, inside]
    intro ok past
    have h := congrArg (fun xs => xs[i - n.toNat]?) (suffix ok)
    simp only [List.getElem?_drop, Nat.add_sub_of_le (show n.toNat ≤ i by omega)] at h
    simpa [inside, show i < dst.length by omega] using h.symm
  simp only [read, transfer_witness valid, bytes]

theorem write_possible (fd deadline n : Int) (src : List UInt8)
    (valid : CountValid src.length deadline n) (history : List Record := []) :
    ∃ sample, write.run { args := [.int fd, .bytes src, .int deadline], history } sample =
      .ret (.int n) := by
  exact ⟨witness n [], transfer_witness valid [] (fun _ => [])⟩

example : CountValid 3 1 (-2147483648) ∧ ¬CountValid 3 0 (-2147483648) := by
  simp [CountValid]

example : ∃ sample, read.run { args := [.int 0, .bytes [1, 2], .int 0] } sample =
    .ret (.int (-9)) [(1, [7, 2])] :=
  read_possible 0 0 (-9) [1, 2] [7, 2] (by simp [CountValid]) (by decide) (by omega)

end SomeLang.FFI.IO

namespace SomeLang.FFI.Time

-- Each deadline query samples a fresh clock value. The task ABI does
-- not assume that the program imports the separate /time bindings.
private def deadlineTick (sample : Sample) : Int :=
  min sample.nat 18446744073709551615

def deadlineAfterMs : Shadow [.scalar (.int .u32)] (.int .u64) where
  total := false
  run input sample :=
    match input.args with
    | [.int delay] =>
      -- Unsigned addition wraps. Zero denotes a descriptor with no deadline.
      let deadline := (deadlineTick sample + delay * 1000000) % 18446744073709551616
      .ret (.int (max 1 deadline))
    | _ => .invalid

def deadlineExpired : Shadow [.scalar (.int .u64)] .bool where
  total := false
  run input sample :=
    match input.args with
    | [.int deadline] => .ret (.bool (deadline != 0 && decide (deadline ≤ deadlineTick sample)))
    | _ => .invalid

some_lang refine "sl_std_deadline_after_ms" using deadlineAfterMs
some_lang refine "sl_std_deadline_expired" using deadlineExpired

theorem deadlineAfterMs_positive (delay : Int) (history : List Record) (sample : Sample) :
    ∃ n, deadlineAfterMs.run { args := [.int delay], history } sample = .ret (.int n) ∧
      0 < n ∧ IntTy.u64.inRange n := by
  refine ⟨_, rfl, ?_⟩
  simp only [IntTy.inRange_u64]
  omega

example (sample : Sample) :
    deadlineExpired.run { args := [.int 0] } sample = .ret (.bool false) := by rfl

end SomeLang.FFI.Time
