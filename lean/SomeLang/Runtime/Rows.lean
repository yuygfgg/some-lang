import SomeLang.Runtime.Extra
import Std.Data.HashSet.Basic

/-! Ordered permissions for row views. Only a complete recombination
restores source order. Appending preserves the order of both operands. -/

namespace SomeLang.Runtime

namespace RowLayout

def count : RowLayout → Nat
  | .indices rows => rows.size
  | .stride _ n _ => n

def get? (layout : RowLayout) (i : Nat) : Option Nat :=
  match layout with
  | .indices rows => rows[i]?
  | .stride first n step => if i < n then some (first + i * step) else none

def rows : RowLayout → Array Nat
  | .indices entries => entries
  | .stride first n step => Array.range' first n step

/-- Keep the same limit as the concrete runtime, including empty columns. -/
def maxRows : Nat := 2^20

/-- Validate the last index and the number of rows before any traversal.
The candidate can contain untrusted usize values. -/
def compact (tags : Tags) (sourceRows : Nat) (layout : RowLayout)
    (first n step : Nat) : Except Nat RowLayout := do
  if step == 0 || (n != 0 && first + (n - 1) * step >= sourceRows) then
    throw tags.layoutMismatch
  if n < layout.count then throw tags.layoutIncompleteCoverage
  unless n == layout.count do throw tags.layoutMismatch
  for i in [:n] do
    unless layout.get? i == some (first + i * step) do throw tags.layoutMismatch
  return .stride first n step

end RowLayout

namespace RowView

def split (view : RowView) (boundary : Nat) : Except Fault (RowView × RowView) := do
  let rows := view.layout.rows
  if boundary > rows.size then throw (.abort .boundsFailure)
  return ({view with layout := .indices (rows.extract 0 boundary)},
          {view with layout := .indices (rows.extract boundary rows.size)})

/-- Combine the dependencies as well as the row membership. Each source
reference has one holder even after splitting and merging several times. -/
def combine (left right : RowView) (sourceRows : Nat) (complete : Bool) :
    Except Fault RowView := do
  unless left.source == right.source do throw .invalidIdentity
  let rows := left.layout.rows ++ right.layout.rows
  if complete && rows.size != sourceRows then throw .permissionInvariant
  let mut seen : Std.HashSet Nat := ∅
  for row in rows do
    if row >= sourceRows || seen.contains row then throw .permissionInvariant
    seen := seen.insert row
  let mut dependencies := left.dependencies
  for source in right.dependencies do
    unless dependencies.any (·.holder == source.holder) do
      dependencies := source :: dependencies
  let layout := RowLayout.indices (if complete then Array.range sourceRows else rows)
  return {left with layout, dependencies}

def element (view : RowView) (matrix : Matrix) (row column : Nat) : Except Fault Nat := do
  if column >= matrix.columns then throw (.abort .boundsFailure)
  let some sourceRow := view.layout.get? row | throw (.abort .boundsFailure)
  if sourceRow >= matrix.rows then throw .permissionInvariant
  let some target := matrix.elements[sourceRow * matrix.columns + column]?
    | throw (.abort .boundsFailure)
  return target

end RowView
end SomeLang.Runtime
