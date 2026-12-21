import SomeLang.Runtime.Extra

/-!
The default scheduler visits one MIR instruction per runnable task.
An explicit selection changes only the next dispatch. The other tasks
keep their relative positions in the queue.
-/

namespace SomeLang.Runtime

namespace Ready

def toList (q : Ready) : List Nat := q.front ++ q.back.reverse

def enqueue (q : Ready) (id : Nat) : Ready := { q with back := id :: q.back }

def pop? (q : Ready) : Option (Nat × Ready) :=
  match q.front with
  | id :: rest => some (id, { q with front := rest })
  | [] =>
    match q.back.reverse with
    | [] => none
    | id :: rest => some (id, { front := rest })

def remove? (q : Ready) (id : Nat) : Option (Nat × Ready) := do
  let pending := q.toList
  guard (pending.contains id)
  return (id, { front := pending.erase id })

@[simp] theorem toList_enqueue (q : Ready) (id : Nat) :
    (q.enqueue id).toList = q.toList ++ [id] := by
  simp [enqueue, toList]

theorem pop_order {q rest : Ready} {id : Nat} (popped : q.pop? = some (id, rest)) :
    q.toList = id :: rest.toList := by
  simp only [pop?] at popped
  split at popped
  · cases popped
    simp [toList, *]
  · split at popped
    · contradiction
    · cases popped
      simp [toList, *]

end Ready

namespace Extra

/-- Legal choices at the next instruction boundary. -/
def runnable (e : Extra) : List Nat :=
  if (e.tasks.get? e.current).any (·.status == .runnable) then e.current :: e.ready.toList
  else e.ready.toList

def dispatch (e : Extra) (active : List Frame) (choice : Option Nat) :
    Except Fault (Extra × List Frame) := do
  let some current := e.tasks.get? e.current | throw .invalidIdentity
  if choice == some e.current then
    unless current.status == .runnable do throw .invalidIdentity
    return (e, active)
  let picked := match choice with
    | none => e.ready.pop?
    | some id => e.ready.remove? id
  let some (id, rest) := picked | do
    if choice.isSome then throw .invalidIdentity
    unless current.status == .runnable do throw .stalled
    return (e, active)
  let some next := e.tasks.get? id | throw .invalidIdentity
  unless next.status == .runnable && id != e.current do throw .invalidIdentity
  let ready := if current.status == .runnable then rest.enqueue e.current else rest
  -- A grouped child has no individual handle to preserve its result.
  let parked := match current.status, current.completion with
    | .completed _, .group _ => e.tasks.erase e.current
    | _, _ => e.tasks.insert e.current { current with stack := active }
  let tasks := parked.insert id { next with stack := [] }
  return ({ e with tasks, current := id, ready }, next.stack)

/-- Scheduling leaves the current stack unchanged when no other task
is ready and the current task is still runnable. -/
theorem dispatch_alone (e : Extra) (frames : List Frame) (alone : e.ready.toList.isEmpty)
    (active : (e.tasks.get? e.current).any (·.status == .runnable)) :
    e.dispatch frames none = .ok (e, frames) := by
  have empty : e.ready.pop? = none := by
    cases eq : e.ready.pop? with
    | none => rfl
    | some pair =>
      have first := Ready.pop_order eq
      simp [List.isEmpty_iff.mp alone] at first
  cases eq : e.tasks.get? e.current <;> rw [eq] at active
  · contradiction
  simp only [Option.any_some] at active
  rw [dispatch, eq]
  simp [empty, active]
  rfl

end Extra
end SomeLang.Runtime
