import experiments.NestedProbe

def main (args : List String) : IO Unit := do
  let probe := args.head? == some "--probe"
  let left :: right :: laws := (if probe then args.drop 1 else args)
    | throw <| IO.userError "expected [--probe] left.stamp right.stamp [assumptions...]"
  let l ← Observation.input left
  let r ← Observation.input right
  match Nested.verify laws l r with
  | none => IO.println "null"
  | some t =>
    let saved := t.plan.gate.saved.isSome
    let base := Nested.origin t.shape.layers
    IO.println (Lean.Json.mkObj [
      ("conditional", .str "Nested.binary_sound"), ("body", Lean.toJson t.index),
      ("saved", Lean.toJson saved), ("requires_non_false", Lean.toJson true),
      ("requires_nil_poll_agreement",Lean.toJson (!saved)),
      ("requires_live_single_yield",.str t.shape.visit),
      ("actions",Lean.toJson (t.shape.layers.map (·.action.name))),
      ("cleanup_actions",Lean.toJson (t.shape.layers.map (·.onCleanup.name))),
      ("stops", Lean.toJson [base+t.left,base+t.right]),
      ("samples", if probe then Lean.toJson (NestedProbe.samples t) else .null)]).compress
