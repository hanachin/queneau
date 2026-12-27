import experiments.RepeatIBF
import experiments.NestedProbe

/-! A closed, finite test driver for mri/repeat_fixtures.rb. The number
    of rounds here only bounds sampling, never the acceptance theorem. -/
namespace RepeatProbe
open Repeat Flow.Machine Contexts
open HandlerProbe (World Errors chain token)

def input (test : String) (w : World) : Value :=
  if w.visits == 2 then HandlerProbe.input test else .ref 1

def ops (g : Branches.Gate) (test : String) : Composition.Runtime World Errors :=
  {HandlerProbe.ops g "yes" with
    localRead := fun i w => if i == g.slot then input test w
      else if g.saved == some i then w.saved else .ref 4}

def env (g : Branches.Gate) (test inject : String) : Branches.Env World Errors :=
  {HandlerProbe.env g test inject with
    ops := ops g test
    call := fun _ x w =>
      if x = .bool false then .exit ["NoMethodError"] w else
      let n := w.attempts + 1
      let u := {w with attempts := n}.note s!"predicate {n}"
      if (test == "second" && w.visits == 2 && n == 1) || (test == "repeat" && n == 2)
      then .exit ["RuntimeError:predicate"] u
      else .ok (.bool (n <= 2)) u}

def visit (test : String) (prev : Option Value) (w : World) : Request World Errors :=
  let u := match prev with
    | none => w
    | some v => w.note ("received " ++ token v)
  let count := match test with
    | "zero" => 0
    | "once" => 1
    | "three" => 3
    | _ => 2
  if test == "between" && prev.isSome then .stop (.exit ["RuntimeError:between"] u)
  else if u.visits >= count then .stop (.ok (.integer 60) u)
  else
    let t := {u with visits := u.visits + 1, attempts := 0, fallbacks := 0,
                      cleanups := 0, guards := 0, saved := .nil}
    .yieldTo (t.note s!"yield {t.visits}")

def recovery (ls : List Nested.Layer) (test : String) (mid : Nat) (e : Errors)
    (w : World) : Outcome World Errors :=
  if ls.head?.any (fun l => l.handler.mid == mid) then
    let u := w.note ("recover " ++ chain e)
    if test == "recover" && u.attempts == 2 then .exit ("RuntimeError:recover" :: e) u
    else .ok (.bool (u.attempts < 2)) u
  else
    let u := {w with fallbacks := w.fallbacks+1}.note ("fallback " ++ chain e)
    .ok (.bool (u.fallbacks == 1)) u

def cleanup (ls : List Nested.Layer) (test : String) (mid : Nat) (pending : Option Errors)
    (w : World) : Outcome World Errors :=
  let inner := ls.head?.any (fun l => l.cleanup.mid == mid)
  let e := pending.getD []
  let count := if inner then w.cleanups+1 else w.cleanups
  let u := {w with cleanups := count, rethrow := false}.note
    ((if inner then "cleanup " else "finalize ") ++ chain e)
  if inner && test == "cleanup" && count == 2 then .exit ("RuntimeError:cleanup" :: e) u
  else if inner && test == "interrupt" && count == 1 && w.visits == 2 then
    .exit ("Interrupt:cleanup" :: e) u
  else if !inner && test == "finalize" && w.visits == 2 then
    .exit ("RuntimeError:finalize" :: e) u
  else .ok (.integer 91) {u with rethrow := pending.isSome}

def runtime (t : Ticket) (test inject : String) : Runtime World Errors :=
  let ls := t.shape.layout.layers
  let vm := NestedProbe.runtime ls test inject
  { vm := {vm with calls := {vm.calls with
      recover := recovery ls test
      cleanup := cleanup ls test}}
    visit := fun _ => visit test
    header := fun _ w =>
      let n := w.guards + 1
      let u := {w with guards := n}.note s!"guard {n}"
      if test == "header" && n == 2 then .exit ["RuntimeError:header"] u
      else .ok (.bool (n == 1 || n == 3)) u
    headerPoll := fun v => NestedProbe.poll inject (if v.isSome then "redo-pass" else "redo-jump") [] v
    enter := fun _ w =>
      let saved := if t.plan.gate.saved.isSome then " " ++ token w.saved else ""
      {w with rethrow := false}.note s!"entry {t.shape.base} {token (input test w)}{saved}"
    skip := fun e v => NestedProbe.poll inject "rescue-skip" e (some v)
    popJump := fun frame _ =>
      match frame with
      | .rescue e => NestedProbe.poll inject "rescue-pop" e none
      | _ => NestedProbe.poll inject "ensure-pop" [] none }

def predict (t : Ticket) (test inject : String) (after : Bool) : List String :=
  match run (runtime t test inject) (env t.plan.gate test inject) (t.program after) {} 24 with
  | some (.done (.ok v w)) => w.log ++ ["return " ++ token v]
  | some (.done (.exit e w)) => w.log ++ ["raise " ++ chain e]
  | some (.entry ..) => ["incomplete"]
  | none => ["invalid"]

def samples (t : Ticket) : List Lean.Json :=
  ["zero","once","three","second","repeat","recover","cleanup","finalize","interrupt","between",
   "header","false","nil"].flatMap fun test =>
    ["none","gate-1","gate-2","rescue-miss","rescue-leave","method-leave","rescue-pop",
     "ensure-pop","method-pop","block-leave","block-pop","ensure-pop-2","rescue-pop-2",
     "rescue-skip","rescue-skip-2","block-leave-2","redo-pass","redo-pass-2",
     "redo-jump","redo-jump-2"].flatMap fun inject =>
      [false,true].map fun after =>
        .mkObj [("after",Lean.toJson after),("test",.str test),("inject",.str inject),
                ("trace",Lean.toJson (predict t test inject after))]

def description (c : Clause) : String :=
  match c.rule with
  | some q => q.name
  | none => c.layer.action.name
-- Use the checked parameter slot to report the exact declaration,
-- including the method and local name, rather than just a Boolean.
def inspect (args : List String) (l r : IBF.Input) : Option (Ticket × String) := do
  let .ok (some a) := Site.read l | none
  let .ok (some b) := Site.read r | none
  let ⟨t,_⟩ ← Handlers.Pair.certify Repeat.spec args a b
  let name ← Repeat.parameter a.pool (← a.bodies[t.index]?) t.plan.gate
  let weak := Repeat.inputKey t.shape.visit name false
  return (t,if t.plan.gate.saved.isSome && args.contains weak then weak
            else Repeat.inputKey t.shape.visit name true)
end RepeatProbe

def main (args : List String) : IO Unit := do
  let probe := args.head? == some "--probe"
  let left :: right :: laws := (if probe then args.drop 1 else args)
    | throw <| IO.userError "expected [--probe] left.stamp right.stamp [assumptions...]"
  let l ← Observation.input left
  let r ← Observation.input right
  match RepeatProbe.inspect laws l r with
  | none => IO.println "null"
  | some (t,inputLaw) =>
    let saved := t.plan.gate.saved.isSome
    let ls := t.shape.layout.layers
    let base := t.shape.base
    IO.println (Lean.Json.mkObj [
      ("conditional", .str "Repeat.binary_sound"), ("body", Lean.toJson t.index),
      ("saved", Lean.toJson saved), ("requires_non_false", Lean.toJson true),
      ("requires_nil_poll_agreement",Lean.toJson (!saved)),
      ("requires_input",.str inputLaw),
      ("requires_sync_yield",.str t.shape.visit), ("requires_each_entry",Lean.toJson true),
      ("redo_pc",Lean.toJson t.shape.first), ("retry_pc",Lean.toJson base),
      ("actions",Lean.toJson (t.shape.clauses.map RepeatProbe.description)),
      ("cleanup_actions",Lean.toJson (ls.map (·.onCleanup.name))),
      ("stops", Lean.toJson [base+t.left,base+t.right]),
      ("samples", if probe then Lean.toJson (RepeatProbe.samples t) else .null)]).compress
