import experiments.NestedIBF
import experiments.HandlerProbe

/-! Closed test world for mri/nested_fixtures.rb only. No input program
    is evaluated by the checker. Keep physical positions out of W. -/
namespace NestedProbe
open Nested Flow.Machine Contexts
open HandlerProbe (Errors World chain token)

def mark (ls : List Layer) (target : Handlers.Target) : String :=
  match target with
  | .recover h => s!"rescue@{ls.findIdx (fun l => decide (l.handler = h))}"
  | .cleanup f => s!"ensure@{ls.findIdx (fun l => decide (l.cleanup = f))}"
  | .retry => "invalid"

def recovery (ls : List Layer) (test : String) (mid : Nat) (e : Errors) (w : World) : Outcome World Errors :=
  let i := ls.findIdx (fun l => l.handler.mid == mid)
  let name := ["recover","fallback","last_chance"][i]?.getD "invalid"
  let u := w.note (name ++ " " ++ chain e)
  if (i == 0 && test == "recover") || (i < 2 && ["fallback","cascade"].contains test)
  then .exit (s!"RuntimeError:{name}" :: e) u
  else .ok (.integer ([42,37,81][i]?.getD 0)) u

def cleanup (ls : List Layer) (test : String) (mid : Nat) (pending : Option Errors)
    (w : World) : Outcome World Errors :=
  let i := ls.findIdx (fun l => l.cleanup.mid == mid)
  let name := ["cleanup","finalize","complete"][i]?.getD "invalid"
  let e := pending.getD []
  let u := {w with rethrow := false}.note (name ++ " " ++ chain e)
  if test == name || (i < 2 && test == "cascade") then .exit (s!"RuntimeError:{name}" :: e) u
  else if i == 0 && test == "interrupt" then .exit ("Interrupt:cleanup" :: e) u
  else .ok (.integer 91) {u with rethrow := pending.isSome}

-- At most one injected interrupt per execution, including when two
-- layers share a checkpoint name. A failed pop is checked again.
def poll (inject name : String) (e : Errors) (x : Option Value) (w : World) :
    Except (Errors × World) World :=
  let event := name ++ (x.map (fun v => " " ++ token v)).getD ""
  let seen := w.log.countP (fun s => s == name || s.startsWith (name ++ " "))
  let u := w.note event
  if (inject == name && seen == 0) || (inject == name ++ "-2" && seen == 1) then
    .error (s!"Interrupt:{name}" :: e,if x.isSome then u else u.note name)
  else .ok u

def pop (inject : String) (frame : Frame Errors) (why : Reason Errors) (w : World) :=
  -- MRI eval.c errinfo_place skips an ensure holding throw data.
  -- With no active exception frame, a fresh failure supplies ec->errinfo
  -- whereas a successful throw 0 keeps the pending reason separately.
  let outside := if w.rethrow then [] else (active why).getD []
  let (name,e) := match frame with
    | .rescue a => ("rescue-pop",a)
    | .ensure a => ("ensure-pop",a.getD outside)
    | .block => ("block-pop",outside)
    | .method => ("method-pop",outside)
  poll inject name e none w

def continuation (test name : String) (result : Int) : Use World Errors := fun v w =>
  let u := w.note (name ++ " " ++ token v)
  if test == name then .exit [s!"RuntimeError:{name}"] u else .ok (.integer result) u

def runtime (ls : List Layer) (test inject : String) : Runtime World Errors where
  calls := { HandlerProbe.callbacks test inject with
    matchClass := fun klass e w => .ok (.bool (HandlerProbe.accepts klass e),w)
    recover := recovery ls test
    cleanup := cleanup ls test
    poll := fun p e v => poll inject (HandlerProbe.point p) (e.getD []) (some v) }
  enter := fun target w => w.note (mark ls target)
  pop := pop inject
  blockLeave := fun v => poll inject "block-leave" [] (some v)
  afterYield := fun _ => continuation test "visit" 60
  finish := fun _ => continuation test "finish" 70

def predict (t : Ticket) (test inject : String) (after : Bool) : List String :=
  let pg := t.program after
  let r := runtime t.shape.layers test inject
  match run r (HandlerProbe.env t.plan.gate test inject) pg pg.stop {} with
  | some (.ok v w) => w.log ++ ["return " ++ token v]
  | some (.exit e w) => w.log ++ ["raise " ++ chain e]
  | _ => ["invalid"]

def samples (t : Ticket) : List Lean.Json :=
  ["nil","false","yes","no","error","convert","recover","cleanup","fallback","cascade",
   "finalize","visit","finish","interrupt"].flatMap fun test =>
    ["none","gate-1","gate-2","rescue-miss","rescue-leave","method-leave","rescue-pop",
     "ensure-pop","method-pop","block-leave","block-pop","ensure-pop-2","rescue-pop-2"].flatMap fun inject =>
      [false,true].map fun after =>
        .mkObj [("after",Lean.toJson after),("test",.str test),("inject",.str inject),
                ("trace",Lean.toJson (predict t test inject after))]
end NestedProbe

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
