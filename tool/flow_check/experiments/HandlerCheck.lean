import experiments.HandlerProbe

def main (args : List String) : IO Unit := do
  let probe := args.head? == some "--probe"
  let left :: right :: laws := (if probe then args.drop 1 else args)
    | throw <| IO.userError "expected [--probe] left.stamp right.stamp [assumptions...]"
  let l ← Observation.input left
  let r ← Observation.input right
  match Handlers.verify laws l r with
  | none => IO.println "null"
  | some t =>
    let saved := t.plan.gate.saved.isSome
    IO.println (Lean.Json.mkObj [
      ("conditional", .str "Handlers.binary_sound"), ("body", Lean.toJson t.index),
      ("saved", Lean.toJson saved), ("requires_non_false", Lean.toJson true),
      ("requires_nil_poll_agreement",Lean.toJson (!saved)),
      ("rescue", Lean.toJson (t.shape.rescue.map (HandlerProbe.description ·.klass))),
      ("ensure", Lean.toJson t.shape.ensure.isSome),
      ("stops", Lean.toJson [t.left,t.right]),
      ("samples", if probe then Lean.toJson (HandlerProbe.samples t) else .null)]).compress
