import CallContracts
import experiments.Observation
import Lean.Data.Json

namespace Contracts

def Return.name : Return → String
  | .nonNil => "non-nil"
  | .nonFalse => "non-false"
  | .truthy => "truthy"

-- Method name is diagnostic only. The proof uses the full instruction.
def report (x y : IBF.Input) : Lean.Json := Id.run do
  let some r := diagnose x y | return .null
  let .ok a := IBF.decode x | return .null
  let l := r.need.label
  let [.call (i+1) flags argc keys] := l.operands | return .null
  let some sym := a.literals[i]? | return .null
  if sym.tag % 32 != 20 then return .null
  let some name := String.fromUTF8? sym.bytes | return .null
  let sufficient := [Return.nonNil,.nonFalse,.truthy].filter (·.covers r.need.result)
  return .mkObj [("record", Lean.toJson r.index), ("pc", Lean.toJson r.need.pc),
    ("opcode",.str l.opcode), ("method",.str name), ("flags", Lean.toJson flags),
    ("argc", Lean.toJson argc), ("keyword_ids", Lean.toJson keys),
    ("requires",.str r.need.result.name), ("sufficient",Lean.toJson (sufficient.map Return.name))]

end Contracts

def main (args : List String) : IO Unit := do
  for dir in args do
    for line in ← IO.FS.lines (dir ++ "/pairs") do
      let [left, right] := line.splitOn " " | throw <| IO.userError "pair"
      let x ← Observation.input (dir ++ "/" ++ left)
      let y ← Observation.input (dir ++ "/" ++ right)
      IO.println (Contracts.report x y).compress
