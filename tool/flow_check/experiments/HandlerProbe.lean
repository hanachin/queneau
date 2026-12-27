import experiments.HandlerIBF
import experiments.Observation
import Lean.Data.Json

/-! Predictions for the fixed fixtures in mri/handler_fixtures.rb.
    This world deliberately includes counterexamples to the hypotheses.
    No Ruby code is evaluated by this executable. -/
namespace HandlerProbe
open Flow.Machine Contexts Handlers

abbrev Errors := List String

structure World where
  saved : Value := .nil
  count : Nat := 0
  rethrow : Bool := false
  -- Re-entry tests distinguish a fresh yield from the same live block.
  visits : Nat := 0
  attempts : Nat := 0
  guards : Nat := 0
  fallbacks : Nat := 0
  cleanups : Nat := 0
  log : List String := []

def World.note (w : World) (event : String) := {w with log := w.log ++ [event]}

def chain (e : Errors) := if e.isEmpty then "-" else String.intercalate "/" e

def input : String → Value
  | "nil" => .nil
  | "false" => .bool false
  | _ => .ref 1

def convert (test : String) : Use World Errors := fun x w =>
  if test == "convert" then .exit ["RuntimeError:conversion"] (w.note "convert") else .ok x w

def ops (g : Branches.Gate) (test : String) : Composition.Runtime World Errors where
  self := .ref 0
  lookup := fun _ => Outcome.ok (.ref 2)
  literal := fun _ => .ref 3
  localRead := fun i w =>
    if i == g.slot then input test else if g.saved == some i then w.saved else .ref 4
  bytes := fun _ _ => some []
  implicitString := convert test
  objToString := convert test
  anyToString := fun _ => Outcome.ok
  allocate := fun _ => Outcome.ok (.ref 5)
  construct := fun _ => Outcome.ok
  classException := fun _ => Outcome.ok
  instanceException := Outcome.ok
  deliver := fun _ _ w => (["ArgumentError"],w)

def token : Value → String
  | .nil => "n"
  | .bool b => if b then "t" else "f"
  | .integer i => toString i
  | _ => "object"

def env (g : Branches.Gate) (test inject : String) : Branches.Env World Errors where
  ops := ops g test
  write := fun _ x w => {w with saved := x}
  call := fun _ x w =>
    if x = .bool false then .exit ["NoMethodError"] w else
    let u := w.note "predicate"
    if test == "error" then .exit ["RuntimeError:predicate"] u else .ok (.bool (test != "no")) u
  poll := fun xs w =>
    let u := {w with count := w.count+1}.note ("gate " ++ String.intercalate " " (xs.map token))
    if inject == s!"gate-{u.count}" then .error (["Interrupt:gate"],u) else .ok u

-- Discharge both message and factory obligations in the probe itself,
-- including the effect preceding failure of both conversion methods.
theorem prepared (g : Branches.Gate) (test : String) (p : Composition.Plan) (w : World) :
    Composition.ReadyAt (ops g test) p w := by
  by_cases fail : test = "convert"
  · subst test
    intro cls u _
    refine ⟨.exit ["RuntimeError:conversion"] (u.note "convert"), ⟨?_,rfl⟩,?_⟩
    · exact .failed _ _
    · intro _ _ h; contradiction
  · apply Composition.ready_of_string
    intro cls u _
    refine ⟨[],[],rfl,rfl,?_,?_,rfl,?_⟩
    · simp [ops,convert,fail]
    · simp [ops,convert,fail]
    · intro msg t _
      exact ⟨rfl,fun _ _ _ => rfl⟩

theorem ready (p : Branches.Plan) (test inject : String)
    (nf : input test ≠ .bool false) (ok : p.gate.saved ≠ none ∨ input test ≠ .nil) :
    Branches.Requires (env p.gate test inject) p {} := by
  let e := env p.gate test inject
  have read : e.runtime.read p.gate.slot {} = input test := by
    simp [e,env,Branches.Env.runtime,ops]
  refine ⟨read ▸ nf,?_,fun _ u _ q _ => prepared p.gate test q u⟩
  intro direct nil
  rw [read] at nil
  exact False.elim (ok.elim (· direct) (· nil))

def point : Point → String
  | .miss => "rescue-miss"
  | .rescueLeave => "rescue-leave"
  | .methodLeave => "method-leave"

def unwind (inject : String) (frame : Frame Errors) (e : Errors) (w : World) : Errors × World :=
  let (name,active) := match frame with
    | .rescue a => ("rescue-pop",a)
    | .ensure a => ("ensure-pop",a)
    | .method rethrow => ("method-pop",if rethrow then [] else e)
  let u := w.note name
  -- This injector fires once. MRI retries a pop interrupted before
  -- removing the frame, at which point the second check succeeds.
  if inject == name then (s!"Interrupt:{name}" :: active,u.note name) else (e,u)

def description : Filter → String
  | .standard => "(bare)"
  | .named path => path

-- The fixed body can only raise ArgumentError, RuntimeError,
-- NoMethodError or an injected Interrupt before entering rescue.
def accepts (klass : Filter) (e : Errors) : Bool :=
  match klass with
  | .standard | .named "StandardError" => !e.head?.any (·.startsWith "Interrupt:")
  | .named "Exception" => true
  | _ => e.head? == some "ArgumentError"

def callbacks (test inject : String) : Callbacks World Errors where
  matchClass := fun klass e w =>
    let u := w.note "rescue"
    let v := if klass == .named "Matcher" then u.note ("match " ++ chain e) else u
    if klass == .named "Matcher" && test == "match" then .error ("RuntimeError:match" :: e,v)
    else if klass == .named "Matcher" then .ok (if accepts klass e then .integer 0 else .nil,v)
    else .ok (.bool (accepts klass e),v)
  recover := fun _ e w =>
    let u := w.note ("recover " ++ chain e)
    if test == "recover" || test == "both" then .exit ("RuntimeError:recover" :: e) u
    else if test == "interrupt" then .exit ("Interrupt:recover" :: e) u
    else .ok (.integer 42) u
  cleanup := fun _ pending w =>
    let u := if pending.isSome then w.note "ensure" else w
    let e := pending.getD []
    let v := u.note ("cleanup " ++ chain e)
    if test == "cleanup" || test == "both" then .exit ("RuntimeError:cleanup" :: e) v
    else if test == "interrupt" then .exit ("Interrupt:cleanup" :: e) v
    else .ok (.integer 17) v
  poll := fun p pending value w =>
    let u := w.note (point p ++ " " ++ token value)
    if inject == point p then .error (s!"Interrupt:{point p}" :: pending.getD [],u) else .ok u
  pop := unwind inject

def predict (t : Ticket) (test inject : String) (after : Bool) : List String :=
  let pg := t.program after
  match run (callbacks test inject) (env t.plan.gate test inject) pg pg.stop {} with
  | some (.ok v w) => w.log ++ ["return " ++ token v]
  | some (.exit e w) => w.log ++ ["raise " ++ chain e]
  | _ => ["invalid"]

def samples (t : Ticket) : List Lean.Json :=
  ["nil","false","yes","no","error","convert","match","recover","cleanup","both","interrupt"].flatMap fun test =>
    ["none","gate-1","gate-2","rescue-miss","rescue-leave","method-leave",
     "rescue-pop","ensure-pop","method-pop"].flatMap fun inject =>
      [false,true].map fun after =>
        .mkObj [("after",Lean.toJson after),("test",.str test),("inject",.str inject),
                ("trace",Lean.toJson (predict t test inject after))]
end HandlerProbe
