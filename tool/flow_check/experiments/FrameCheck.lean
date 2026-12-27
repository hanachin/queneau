import experiments.FrameVisits
import experiments.Observation
import Lean.Data.Json

/-! Independent execution of the fixed MRI fixtures with the same
    word machine as the proof. This runtime knows only the test doubles.
    It cannot affect the decision of the production checker. -/
namespace FrameCheck
open Flow Flow.Machine Site Site.Exec
open Lean (Json toJson)

def modes := ["negative","zero","positive","rescued","retry","reraised","miss","cleanup","double"]
def injections := ["none","branch","rescue-skip","rescue-miss","rescue-leave","method-leave",
  "rescue-pop","ensure-pop","method-pop"]

structure World where
  mode : String
  injection : String
  attempts : Nat := 0
  stage : String := ""
  outer : Array Value := #[]
  log : List String := []
  deriving DecidableEq

abbrev S := State World
abbrev Effect := Except (Result World) S

def runtimeError := Value.ref 1000
def argumentError := Value.ref 1001
def interrupt := Value.ref 1002
def retry := Value.ref 1003
def rangeError := Value.ref 1004

def value : Value → String
  | .ref _ => "object"
  | .integer i => toString i
  | .bool v => if v then "t" else "f"
  | .nil => "n"

def out : Result World → Option String
  | .returned (.bool v) _ => some (toString v)
  | .raised (.ref 1000) _ => some "RuntimeError"
  | .raised (.ref 1001) _ => some "ArgumentError"
  | .raised (.ref 1002) _ => some "Interrupt"
  | .raised (.ref 1004) _ => some "RangeError"
  | _ => none

def role (a : Image) (i : Nat) : String :=
  match (atIndex a i).frame.metadata[0]? with
  | some 1 => "method"
  | some 4 => "rescue"
  | some 5 => "ensure"
  | _ => "unknown"

def marker (name : String) (n : Bool) (s : S) : Effect :=
  let w := {s.world with stage := name, log := s!"M {name} {n}" :: s.world.log}
  let t := {s with world := w}
  match name with
  | "mark" =>
    let t := {s with world := {w with attempts := w.attempts+1}}
    if w.mode == "miss" then .error (.raised interrupt t)
    else if ["positive","cleanup"].contains w.mode || w.attempts > 0 then .ok (put t .nil)
    else .error (.raised runtimeError t)
  | "again?" => .ok (put t (.bool (w.mode == "retry")))
  | "recover" =>
    if ["reraised","double"].contains w.mode then .error (.raised argumentError t)
    else .ok (put t (.bool n))
  | "finish" =>
    if ["cleanup","double"].contains w.mode then .error (.raised rangeError t)
    else .ok (put t .nil)
  | _ => .error .invalid

def dispatch (name : String) (s : S) : Effect :=
  match name,s.stack with
  | "==", .integer i :: .integer j :: xs => .ok {s with stack := .bool (j == i) :: xs}
  | ">", .integer i :: .integer j :: xs => .ok {s with stack := .bool (j > i) :: xs}
  | "<", .integer i :: .integer j :: xs => .ok {s with stack := .bool (j < i) :: xs}
  | "zero?", .integer i :: xs => .ok {s with stack := .bool (i == 0) :: xs}
  | "positive?", .integer i :: xs => .ok {s with stack := .bool (i > 0) :: xs}
  | "negative?", .integer i :: xs => .ok {s with stack := .bool (i < 0) :: xs}
  | _, .bool n :: _ :: xs => marker name n {s with stack := xs}
  | _, _ => .error .invalid

def primitive (p : Site.Pool) (l : Label) (s : S) : Effect :=
  match l.opcode,l.operands,s.stack with
  | "send",[.call (i+1) _ _ [],.word 0],_ => dispatch ((sym p i).getD "") s
  | "getlocal_WC_1",[.word i],_ =>
    match s.world.outer[i-3]? with
    | none => .error .invalid
    | some v => .ok (put s v)
  | "checkmatch",[.word 3],_ :: token :: xs => .ok {s with stack := .bool (token != interrupt) :: xs}
  | "throw",[.word 0],e :: xs => .error (.raised e {s with stack := xs})
  | "throw",[.word 4],_ :: xs => .error (.raised retry {s with stack := xs})
  | "nop",[],_ => .ok s
  | _,_,_ => .error .invalid

-- The ordinary branch and jump have different saved stack shapes
-- in these methods. Leave and unwinding have separate injection points.
def poll (whereAt : String) (s : S) : Except S S :=
  let log := match whereAt with
    | "branch" => "B" :: s.world.log
    | "jump" => "P" :: s.world.log
    | _ => ("K " ++ whereAt) :: "P" :: s.world.log
  let w := {s.world with log}
  if whereAt == w.injection then .error {s with world := {w with injection := "fired"}}
  else .ok {s with world := w}

def checkpoint (kind : String) (s : S) : Effect :=
  let name := match kind,s.world.stage with
    | "rescue","recover" => "rescue-leave"
    | "rescue","again?" => "rescue-skip"
    | "rescue",_ => "rescue-miss"
    | "method","finish" => "method-leave"
    | "method","mark" => "jump"
    | _,_ => "branch"
  match poll name s with
  | .error t => .error (.raised interrupt t)
  | .ok t => .ok t

def host (image : Image) : Stack.Host World where
  vm := fun i => ⟨primitive,checkpoint (role image i)⟩
  reason := fun _ v _ => if v == retry then .retry else .error
  payload := fun _ v _ => v
  pop := fun i v s => match poll (role image i ++ "-pop") s with
    | .ok t => .ok (.raised v t)
    | .error t => .error (interrupt,t)
  capture := fun _ _ _ s => {s.world with outer := s.locals}
  restore := fun _ _ _ s t => (s.locals,{t.world with outer := s.world.outer})

def world (x : Stack.Process World) : Option World :=
  match x.top.place with
  | .pc _ s | .trap _ _ s | .done (.returned _ s) | .done (.raised _ s) => some s.world
  | .done .invalid => none

def instruction (a : Image) (x : Stack.Process World) : Option (List String) := do
  match x.top.place with
  | .pc pc s =>
    let op ← fetch (atIndex a x.index) pc
    return [String.intercalate " " ([s!"I {pc} {op.label.opcode}"] ++ s.stack.map value)]
  | _ => return []

def initial (a : Image) (mode fault : String) (provided : Bool) :
    Option (Stack.Process World) := do
  let n := if mode == "negative" then -1 else if mode == "zero" then 0 else 1
  let s : S := ⟨[],#[if provided then .bool true else .nil,.integer n],.ref 2000,⟨mode,fault,0,"",#[],[]⟩⟩
  let pc ← (entries (atIndex a 1))[if provided then 1 else 0]?
  return Stack.start 1 pc s

def laws := ["numeric-predicates","number:n"]

-- A bad predicate changes an effect even if its value stays the same.
-- This only runs in the probe, never in the production verifier.
def broken (a : Image) : Stack.Host World :=
  let rt := host a
  {rt with vm := fun i =>
    {rt.vm i with primitive := fun p l s =>
      if l == (Site.send "positive?" 0) then primitive p l {s with world := {s.world with stage := "effect"}}
      else primitive p l s}}

def audit (a b : Image) (mode fault : String) (provided : Bool) : Option Unit := do
  let x ← initial a mode fault provided
  let atPC ← (entries (atIndex b 1))[if provided then 1 else 0]?
  let .pc pc _ := x.top.place | none
  guard ((pc,atPC) ∈ (entries (atIndex a 1)).zip (entries (atIndex b 1)))
  let check := FrameVisits.check laws a (plans 128 laws a b)
  guard (check (host a) 300 x)
  guard (!check (host a) 1 x)
  guard (!check (broken a) 300 x)

-- Bound only the fixture run. Running out of steps, an unsupported
-- operation and an invalid result all fail the probe.
def observe (services : Stack.Host World) (a : Image) (mode fault : String) (provided : Bool) :
    Option (List String) := do
  let mut x ← initial a mode fault provided
  let mut events := []
  for _ in [:300] do
    if let .done v := x.top.place then
      if x.rest.isEmpty then return events ++ ["R " ++ (← out v)]
    let y := Stack.advance a services x
    events := events ++ (← instruction a x)
    if y.rest.length > x.rest.length then
      let parent ← y.rest.head?
      events := events ++ [s!"H {role a y.index} {parent.pc}"]
    let old := (← world x).log
    let now := (← world y).log
    guard (now.drop (now.length-old.length) == old)
    events := events ++ (now.take (now.length-old.length)).reverse
    x := y
  none

def sample (a b : Image) : Option Json := do
  let mut cases := #[]
  for (image,i) in [a,b].zipIdx do
    for mode in modes do
      for injection in injections do
        for supplied in [false,true] do
          if supplied && injection != "none" then continue
          if i == 0 then audit a b mode injection supplied
          let events ← observe (host a) image mode injection supplied
          cases := cases.push <| Json.mkObj [("side",toJson i), ("mode",.str mode),
            ("injection",.str injection), ("provided",.bool supplied), ("trace",toJson events)]
  return .arr cases

end FrameCheck

def main (argv : List String) : IO Unit := do
  let [x,y] := argv | throw <| IO.userError "expected two IBF paths"
  let l ← Observation.input x
  let r ← Observation.input y
  let .ok (some 3) := Site.Exec.verify 128 FrameCheck.laws l r
    | throw <| IO.userError "missing or unverified frame"
  let .ok (some a) := Site.read l | throw <| IO.userError "left image"
  let .ok (some b) := Site.read r | throw <| IO.userError "right image"
  let some report := FrameCheck.sample a b | throw <| IO.userError "unhandled trace"
  IO.println report.compress
