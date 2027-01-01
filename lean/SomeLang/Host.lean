import SomeLang.Host.Frontend
import SomeLang.Host.Templates
import SomeLang.Compiler.Compare
import SomeLang
import SomeLang.Runtime

/-! Entry points for the some-lang driver. The host owns the compilation
session. Runtime execution does not import user proof modules. -/

namespace SomeLang.Host
open Lean

@[export sl_error_text] def errorText (e : IO.Error) := e.toString

@[export sl_path] def searchPath (sysroot modules : String) : IO Unit := do
  initSearchPath sysroot
  searchPathRef.modify (System.FilePath.mk modules :: ·)

structure Report where
  code : UInt8
  point : Point
  message : String
  assumption : Option AssumptionKind

private def claimText : AssumptionKind → String
  | .disjoint => "`assume_disjoint` failed because the selections overlap"
  | .initialized => "`assume_initialized` failed because the selected element is not fully initialized"
  | .target => "`assume_target` failed because the slice comes from a different array"

private def abortText : AbortReason → String
  | .sourceAbort => "source abort"
  | .arithmeticOverflow => "integer overflow"
  | .divisionByZero => "division by zero"
  | .invalidShift => "invalid shift count"
  | .conversionFailure => "conversion out of range"
  | .boundsFailure => "index out of bounds"
  | .allocationFailure => "allocation failure"
  | .proofAssertion => "proof assertion failed"

@[export sl_interpret] def interpret (data : Compiler.Capture) (fuel : UInt64) : Report :=
  match Runtime.execute data.program [] fuel.toNat with
  | .stopped (.returned (.scalar .unit) _) => ⟨0, default, "", none⟩
  | .stopped (.returned _ _) => ⟨4, default, "entry did not return unit", none⟩
  | .stopped (.failed point (.falseAssumption kind)) => ⟨1, point, claimText kind, some kind⟩
  | .stopped (.failed point (.abort reason)) => ⟨3, point, abortText reason, none⟩
  | .stopped (.failed point (.assertionFailed _)) => ⟨3, point, "proof assertion failed", none⟩
  | .stopped (.failed point .capacity) => ⟨2, point, "runtime capacity limit reached", none⟩
  | .stopped (.failed point .stalled) => ⟨5, point, "", none⟩
  | .stopped (.failed point error) => ⟨4, point, reprStr error, none⟩
  | .running state => ⟨2, state.point, "instruction limit reached", none⟩

@[export sl_report_code] def code (r : Report) := r.code
@[export sl_report_body] def body (r : Report) := r.point.body.toUSize
@[export sl_report_block] def block (r : Report) := r.point.block.toUSize
@[export sl_report_op] def operation (r : Report) := r.point.operation.toUSize
@[export sl_report_failed_assumption] def failedAssumption (r : Report) (kind : AssumptionKind) :=
  r.assumption == some kind
@[export sl_report_message] def message (r : Report) := r.message

end SomeLang.Host
