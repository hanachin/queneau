import experiments.CompositionIBF
import experiments.Observation
import Lean.Data.Json

-- Evidence of the conditional theorem, never a production acceptance.
def main (args : List String) : IO Unit := do
  let left :: right :: assumptions := args
    | throw <| IO.userError "expected left.stamp right.stamp [assumptions...]"
  let l ← Observation.input left
  let r ← Observation.input right
  match Composition.verify assumptions l r with
  | none => IO.println "null"
  | some t =>
    IO.println (Lean.Json.mkObj [
      ("conditional", .str "Composition.binary_sound"),
      ("body", Lean.toJson t.index), ("start", Lean.toJson t.start),
      ("before", Lean.toJson t.plan.old.size), ("after", Lean.toJson t.plan.new.size),
      ("literal", Lean.toJson t.plan.lit), ("slot", Lean.toJson t.plan.slot)]).compress
