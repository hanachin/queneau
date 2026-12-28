import CallOmission
import experiments.Observation
import Lean.Data.Json

/-! A concrete, effectful model of a first call and cache hit.
    Test-only doubles. Nothing here participates in CLI decisions. -/
namespace OmissionCheck
open Flow Flow.Machine Site Site.Exec Site.Exec.Replay.Model Omission
open Lean (Json toJson)

def laws := ["unobserved-repeat:current_user","non-false:current_user"]

structure World where
  sample : String := "ordinary"
  inject : Bool := false
  warm : Bool := false
  events : List String := []
  deriving DecidableEq

abbrev S := State World
abbrev Response := Except (Result World) S

def user := Value.ref 31
def other := Value.ref 32
def argError := Value.ref 101
def interrupt := Value.ref 102
def missing := Value.ref 103

def loaded (n : String) : Allowed laws n :=
  ⟨user,by
    constructor
    · intro r _
      cases r <;> simp [Replay.Accept,Contracts.Return.info,Facts.Info.ok,user]
    · intro r _
      cases r <;> simp [Contracts.Return.info,Facts.Info.ok,user]⟩

def absentUser (checked : laws.filterMap ReturnLaw.parse = [("current_user",.nonFalse)]) :
    Allowed laws "current_user" :=
  ⟨.nil,by
    constructor
    · intro r
      unfold Replay.Accept Facts.Info.ok; cases r <;> decide
    · intro r
      rw [checked]
      unfold Facts.Info.ok; cases r <;> decide⟩

def recordEvent (s : S) (event : String) : S :=
  {s with world := {s.world with events := s.world.events ++ [event]}}

def filled (s : S) : S :=
  recordEvent {s with world := {s.world with warm := true}} "fill"

def cache : Cache laws World where
  lookup n _ w := if w.warm then some (loaded n) else none
  miss n _ s := by
    let t := filled s
    if n = "current_user" then
      subst n
      exact match s.world.sample with
      | "initial" => .error (.raised argError t)
      | "absent" =>
        if h : laws.filterMap ReturnLaw.parse = [("current_user",.nonFalse)] then
          .ok ⟨⟨t.locals,t.world,absentUser h⟩,by intro bad; exact False.elim (bad rfl)⟩
        else .error .invalid
      | _ => .ok ⟨⟨t.locals,t.world,loaded _⟩,fun _ => rfl⟩
    else exact .error .invalid

def getters (_ : Nat) : Interface laws World where
  cache := cache
  outer := fun _ _ => none
  get := fun _ _ => .error .invalid
  send := fun _ _ _ => .error .invalid
  effect := fun _ _ _ => .error .invalid

def name (s : S) : Response :=
  let t := recordEvent {s with stack := []} "name"
  match s.stack with
  | [.ref 31] =>
    if s.world.sample == "downstream" then .error (.raised argError t)
    else .ok (put t (.integer 41))
  | [.ref 32] => .ok (put t (.integer 42))
  | [.bool false] => .error (.raised missing s)
  | _ => .error .invalid

-- The primitive interface observes effects in the world but cannot
-- expose the callee's internal poll as a branch of the caller. Keep
-- that extra observation in the negative control's separate trace.
def second (s : S) : Batch World :=
  match s.world.sample with
  | "reference" => .live (put s other) []
  | "effect" => .live (put (recordEvent s "write") user) []
  | "exception" => .stop (.raised argError s) []
  | "poll" =>
    let polls := [Mark.poll [user,user]]
    if s.world.inject then .stop (.raised interrupt s) polls else .live (put s user) polls
  | _ => .live (put s user) []

def changed (s : S) : Response :=
  let t := {s with stack := []}
  if !s.world.warm then
    .ok (put (filled t) (if s.world.sample == "falsy" then .bool false else user))
  else match second t with
  | .live u _ => .ok u
  | .stop e _ => .error e

def host : Stack.Host World where
  vm := fun _ => {
    primitive := fun p l s => match Reads.callName p l with
      | some "name" => name s
      | some "current_user" => changed s
      | _ => .error .invalid
    interrupt := fun s =>
      if s.world.inject && !s.stack.isEmpty then .error (.raised interrupt s) else .ok s }
  reason := fun _ _ _ => .error
  payload := fun _ v _ => v
  pop := fun _ v s => .ok (.raised v s)
  capture := fun _ _ _ s => s.world
  restore := fun _ _ _ s t => (s.locals,t.world)

def initial (sample := "ordinary") (inject := false) : S := ⟨[],#[],.ref 500,{sample,inject}⟩

def visit : Visit World :=
  let s := initial "ordinary" false
  let t := filled s
  ⟨"current_user",1,s,31,t,[],.integer 41,recordEvent t "name",[.poll [.integer 41]]⟩

def left : Steps := ⟨12,7,9⟩
def right : Steps := ⟨7,4,6⟩


-- Each test drops an obligation without changing the computation,
-- then changes just that observation with the full list supplied.
def controls : List (String × Duty) :=
  [("reference",.reference),("effect",.state),("exception",.completes),("poll",.polls)]

def differences (sample : String) (inject := false) :=
  let s := filled (initial sample inject)
  violated s user [] (second s)

#guard absent duties == [] && differences "ordinary" == []
#guard controls.all fun (s,d) =>
  absent (duties.erase d) == [d] && differences s == [d]
#guard differences "poll" true == [.completes,.polls]

def showValue : Value → String
  | .nil => "n"
  | .bool v => if v then "t" else "f"
  | .ref _ => "object"
  | .integer n => toString n

def showStack (xs : List Value) := String.join (xs.map (fun x => " " ++ showValue x))

def returned : Result World → Option String
  | .invalid => none
  | .returned v s => some ("R " ++ (if v == .nil then "nil" else if v == .bool false then "false"
                                      else showValue v) ++ " " ++ String.intercalate "," s.world.events)
  | .raised e s => do
    let label ← match e with
      | .ref 101 => some "ArgumentError"
      | .ref 102 => some "Interrupt"
      | .ref 103 => some "NoMethodError"
      | _ => none
    return "R " ++ label ++ " " ++ String.intercalate "," s.world.events

def ordinary := ["ordinary","absent","initial","downstream"]
def samples := ordinary ++ controls.map Prod.fst ++ ["falsy"]

def observe (a : Image) (rt : Stack.Host World) (sample : String) (inject : Bool) :
    Option (List String) := do
  let mut trace := []
  let mut x := Stack.start visit.index 0 (initial sample inject)
  for _ in [:20] do
    let y := Stack.advance a rt x
    match x.top.place with
    | .done r => return trace ++ [← returned r]
    | .trap .. => pure ()
    | .pc pc s =>
      let op ← fetch (atIndex a x.index) pc
      trace := trace ++ [s!"I {pc} {op.label.opcode}" ++ showStack s.stack]
      if s.world.warm && Reads.callName a.pool op.label == some "current_user" && !ordinary.contains sample then
        let signals := match second {s with stack := []} with
          | .live _ log | .stop _ log => log
        if let .poll stack :: _ := signals then trace := trace ++ ["Q" ++ showStack stack]
      if op.label.opcode != "leave" && y.top.history.length > x.top.history.length then
        let some (.poll stack) := y.top.history.head? | none
        trace := trace ++ ["Q" ++ showStack stack]
    x := y
  none

def report (a b : Image) (inject : Bool) : Option Json := do
  let mut rows := []
  for (i,img) in [(0,a),(1,b)] do
    for sample in samples do
      let rt := if ordinary.contains sample then Stack.Getters.install a getters host else host
      rows := rows ++ [(s!"{i}:{sample}", toJson (← observe img rt sample inject))]
  return Json.mkObj rows

end OmissionCheck

open OmissionCheck Site.Exec.Omission in
def main (argv : List String) : IO Unit := do
  let [l,r] := argv | throw <| IO.userError "expected two IBF paths"
  let x ← Observation.input l
  let y ← Observation.input r
  unless witness laws x y getters host visit left right do
    throw <| IO.userError "missing verified run through the computed join"
  if witness laws x y getters host visit {left with before := 6} right ||
      witness laws x y getters host visit left {right with joinPC := 10} ||
      witness laws x y getters host {visit with receiver := 32} left right ||
      witness laws x y getters host {visit with history := []} left right then
    throw <| IO.userError "accepted a wrong witness"
  let .ok (some (a,b)) := Site.readPair laws x y | throw <| IO.userError "unresolved programs"
  for inject in [false,true] do
    let some traces := report a b inject | throw <| IO.userError "incomplete observation"
    IO.println traces.compress
