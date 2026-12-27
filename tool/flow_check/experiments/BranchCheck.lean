import experiments.BranchIBF
import experiments.Observation
import Lean.Data.Json

/-! The optional probe executes only a fixed finite test world, never the
    input Ruby program. Compare its predicted branch stacks to live MRI. -/
namespace BranchProbe
open Flow.Machine Branches

structure World where
  saved : Value := .nil
  polls : List (List Value) := []
  calls : Nat := 0

def input : String → Value
  | "nil" => .nil
  | "false" => .bool false
  | _ => .ref 1

def runtime (g : Gate) (test : String) (atPoll : Nat) : Runtime World String where
  read := fun slot w => if slot = g.slot then input test else w.saved
  write := fun _ v w => {w with saved := v}
  call := fun _ x w =>
    let u := {w with calls := w.calls + 1}
    if x = .bool false then .exit "missing" u
    else if test = "error" then .exit "error" u
    else .ok (.bool (test == "yes")) u
  poll := fun xs w =>
    let u := {w with polls := w.polls ++ [xs]}
    if u.polls.length = atPoll then .error ("interrupt",u) else .ok u

def token : Value → String
  | .nil => "n"
  | .bool b => if b then "t" else "f"
  | _ => "object"

def sample (g : Gate) (test : String) (n : Nat) (after : Bool) : Lean.Json :=
  let route := eval (runtime g test n) (if after then g.new else g.old) [] {}
  let (status,w) := match route with
    | .arm b w => (if b then "yes" else "no",w)
    | .exit e w => (e,w)
    | .invalid => ("invalid",{})
  .mkObj [("test",.str test), ("inject",Lean.toJson n), ("after",Lean.toJson after),
          ("exit",.str status), ("calls", Lean.toJson w.calls),
          ("polls", Lean.toJson (w.polls.map (·.map token)))]

def samples (g : Gate) : List Lean.Json :=
  ["nil","false","yes","no","error"].flatMap fun test =>
    [0,1,2].flatMap fun n => [false,true].map (sample g test n)
end BranchProbe

def main (args : List String) : IO Unit := do
  let probe := args.head? == some "--probe"
  let left :: right :: laws := (if probe then args.drop 1 else args)
    | throw <| IO.userError "expected [--probe] left.stamp right.stamp [assumptions...]"
  let l ← Observation.input left
  let r ← Observation.input right
  match Branches.verify laws l r with
  | none => IO.println "null"
  | some t =>
    let saved := t.plan.gate.saved.isSome
    IO.println (Lean.Json.mkObj [
      ("conditional", .str "Branches.binary_sound"), ("body", Lean.toJson t.index),
      ("saved", Lean.toJson saved), ("requires_non_false", Lean.toJson true),
      ("requires_nil_poll_agreement",Lean.toJson (!saved)),
      ("raise_arms", Lean.toJson (if t.plan.no.isSome then 2 else 1 : Nat)),
      ("samples", if probe then Lean.toJson (BranchProbe.samples t.plan.gate) else .null)]).compress
