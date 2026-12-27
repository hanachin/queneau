import experiments.CompositionIBF
import experiments.Observation
import Lean.Data.Json

/-! Development audit of already accepted Site pairs. Count static applications,
    not executions. Nothing here participates in an acceptance decision. -/
open Site
open Lean (Json toJson)

-- Site.certify retains the set of rule families, not multiplicities.
-- Replay the same search and check that the family mask agrees.
private def inventory (m : Nat) (args : List String) (p : Pool) (a b : Body) :
    Option (Array Nat × Nat) := do
  let cert ← pair m args p a b
  let mut x := a
  let mut y := b
  let mut slack := 0
  let mut rules := #[]
  let mut nested := 0
  for _ in [:129] do
    if equivalent x y slack then
      guard (cert.used == rules.foldl (· ||| ·) 0)
      return (rules,nested)
    if let some e := search m args p x y then
      guard (validate m args p x y e)
      if e.rule.old.any (·.opcode == "checked-value") then nested := nested + 1
      rules := rules.push e.rule.mode
      x ← collapse x e.start (e.start + e.rule.old.size) e.rule.mark
      y ← collapse y e.start (e.start + e.rule.new.size) e.rule.mark
      slack := max slack e.rule.slack
    else
      guard (m == 4096)
      let w ← Guard.locate x (firstDiff x y)
      let k ← Guard.prove args p x y w
      rules := rules.push k.val
      x ← collapse x w.start w.left .guarded
      y ← collapse y w.start w.right .guarded
      slack := max slack 1
  none

private def describe (m : Nat) (args : List String) (a b : Image) : Option Json := do
  guard (check m args a b)
  let mut bodies := #[]
  for ((x,y),i) in (a.bodies.zip b.bodies).toList.zipIdx do
    if x = y then continue
    let (rules,nested) ← inventory m args a.pool x y
    bodies := bodies.push <| Json.mkObj [
      ("index",toJson i), ("rules",toJson rules), ("nested",toJson nested),
      ("branch",.bool (x.code.any (·.dest.isSome))), ("size_changed",.bool (x.size != y.size)),
      ("handlers",.bool (!x.frame.handlers.isEmpty)), ("optional",.bool (!x.frame.optional.isEmpty))]
  -- Composition.verify after Site.read, with all other edits left in place.
  let single := (Composition.locate a b).bind (Composition.certifySite args a b)
  return Json.mkObj [("bodies",.arr bodies), ("composition",.bool single.isSome)]

def main (argv : List String) : IO Unit := do
  let dir :: args := argv | throw <| IO.userError "missing IBF directory"
  for row in (← IO.FS.readFile (dir ++ "/pairs")).splitOn "\n" do
    if row.isEmpty then continue
    let [flag,left,right] := row.splitOn " " | throw <| IO.userError "invalid pair"
    let some m := flag.toNat? | throw <| IO.userError "invalid mode"
    let .ok (some a) := Site.read (← Observation.input (dir ++ "/" ++ left)) | throw <| IO.userError left
    let .ok (some b) := Site.read (← Observation.input (dir ++ "/" ++ right)) | throw <| IO.userError right
    let some report := describe m args a b | throw <| IO.userError s!"inventory failed: {row}"
    IO.println report.compress
