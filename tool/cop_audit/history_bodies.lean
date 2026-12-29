import SiteDetails
import experiments.Observation
import Lean.Data.Json

/-! Diagnostic only. Report which normalized bodies differ in each pair.
    Matching ordinals and labels alone are never evidence of equivalence. -/
open Site Site.Exec
open Lean (Json toJson)

private def changes (args : List String) (left right : IBF.Input) : IO Json := do
  let .ok (some (a,b)) := Site.readPair args left right | throw <| IO.userError "unsupported IBF pair"
  if a.bodies.size != b.bodies.size then throw <| IO.userError "different body counts"
  let mut records := #[]
  for i in [:a.bodies.size] do
    let x := atIndex a i
    let y := atIndex b i
    let name := Site.Details.label a.pool x
    unless name == Site.Details.label b.pool y do
      throw <| IO.userError s!"different labels at record {i}"
    if x != y then records := records.push (i, name)
  return toJson records

def main (argv : List String) : IO Unit := do
  let dir :: args := argv | throw <| IO.userError "missing IBF directory"
  for row in (← IO.FS.readFile (dir ++ "/pairs")).splitOn "\n" do
    if row.isEmpty then continue
    let [left,right] := row.splitOn " " | throw <| IO.userError "invalid pair"
    let records ← changes args (← Observation.input (dir ++ "/" ++ left))
      (← Observation.input (dir ++ "/" ++ right))
    IO.println records.compress
