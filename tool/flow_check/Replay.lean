import Lean
import Wire

/-! Recheck concrete requests by kernel reduction. Each declaration's type
    contains the actual typed value, with no assumption about the answer
    returned by the compiled executable. Run this file directly with Lean. -/
open Lean Lean.Elab.Command Flow

deriving instance ToExpr for Operand
deriving instance ToExpr for Label
deriving instance ToExpr for Node
deriving instance ToExpr for Flow.Request

set_option Elab.async false in
run_cmd do
  let some file ← IO.getEnv "FLOW_WITNESSES" | throwError "missing FLOW_WITNESSES"
  let lines ← IO.FS.lines file
  if lines.isEmpty then throwError "no requests"
  for line in lines, i in [:lines.size] do
    let .ok req := Json.parse line >>= decode | throwError "invalid input at line {i+1}"
    liftTermElabM do
      let type ← Meta.mkEq (mkApp (mkConst ``Flow.check) (toExpr req)) (toExpr true)
      let value ← Meta.mkEqRefl (toExpr true)
      addDecl (.thmDecl { name := Name.num `accepted (i+1), levelParams := [], type, value })
  logInfo m!"checked {lines.size} witnesses"
