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
  arrays : Array (List Value) := #[[]]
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
  | "caught" => .ok (put t (.bool n))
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
  | "record", .ref id :: _ :: xs =>
    if id < 3000 then .error .invalid else
    match s.world.arrays[id-3000]? with
    | none => .error .invalid
    | some values =>
      let contents := String.intercalate "," (values.map value)
      let w := {s.world with log := s!"M route [{contents}]" :: s.world.log}
      .ok {s with world := w, stack := .nil :: xs}
  | "-", .integer i :: .integer j :: xs => .ok {s with stack := .integer (j-i) :: xs}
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
    | "rescue","recover" | "rescue","caught" => "rescue-leave"
    | "rescue","again?" => "rescue-skip"
    | "rescue",_ => "rescue-miss"
    | "method","finish" | "method","caught" => if s.stack.isEmpty then "method-leave" else "jump"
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
  -- Reset only the probe's phase on entry. An interrupted leave can
  -- enter another rescue in the caller before any marker is executed.
  capture := fun _ _ _ s => {s.world with outer := s.locals, stage := ""}
  restore := fun _ _ _ s t => (s.locals,{t.world with outer := s.world.outer})

def methodName (a : Image) (x : Body) : Option String := do
  guard (x.frame.metadata[0]? == some 1)
  String.fromUTF8? (← a.pool[← x.frame.metadata[9]?]?).bytes

def method (a : Image) (name : String) : Option Nat := do
  let [(_,i)] := a.bodies.toList.zipIdx.filter (fun (b,_) => methodName a b == some name) | none
  return i

def targetName (p : Site.Pool) (l : Label) : Option String := do
  let ⟨"send",_,[.call (i+1) _ _ [],.word 0]⟩ := l | none
  sym p i

def methods (a : Image) : Stack.Router World where
  array := fun xs w => some (3000+w.arrays.size,{w with arrays := w.arrays.push xs})
  selected := fun p _ l => ["check","drive"].contains ((targetName p l).getD "")
  lookup := fun p _ l v _ => do
    guard (v == .ref 2000)
    method a (← targetName p l)

def runtime (a : Image) (calls : Bool) :=
  if calls then {host a with router := methods a} else host a

def world (x : Stack.Process World) : Option World :=
  match x.top.place with
  | .pc _ s | .trap _ _ s | .done (.returned _ s) | .done (.raised _ s) => some s.world
  | .done .invalid => none

def instruction (a : Image) (calls : Bool) (x : Stack.Process World) : Option (List String) := do
  match x.top.place with
  | .pc pc s =>
    let op ← fetch (atIndex a x.index) pc
    let here := String.intercalate " " ([s!"I {pc} {op.label.opcode}"] ++ s.stack.map value)
    if calls && role a x.index == "method" then
      let parent := (x.rest.head?.map fun f => toString f.pc).getD "-"
      return [String.intercalate " " (["L " ++ parent] ++ s.locals.toList.map value),here]
    return [here]
  | _ => return []

def initial (a : Image) (mode fault : String) (provided : Bool) (depth : Option Nat) :
    Option (Stack.Process World) := do
  let n := if mode == "negative" then -1 else if mode == "zero" then 0 else 1
  let w : World := {mode, injection := fault}
  let i ← method a (if depth.isSome then "drive" else "check")
  if let some d := depth then
    return Stack.start i 0 ⟨[],#[.ref 3000,.integer d,.bool provided,.integer n],.ref 2000,w⟩
  let s : S := ⟨[],#[if provided then .bool true else .nil,.integer n],.ref 2000,w⟩
  let pc ← (entries (atIndex a i))[if provided then 1 else 0]?
  return Stack.start i pc s

def laws := ["numeric-predicates","number:n","number:depth"]

-- A bad predicate changes an effect even if its value stays the same.
-- This only runs in the probe, never in the production verifier.
def broken (a : Image) : Stack.Host World :=
  let rt := host a
  {rt with vm := fun i =>
    {rt.vm i with primitive := fun p l s =>
      if l == (Site.send "positive?" 0) then primitive p l {s with world := {s.world with stage := "effect"}}
      else primitive p l s}}

def audit (a b : Image) (mode fault : String) (provided : Bool) (depth : Option Nat) : Option Unit := do
  let x ← initial a mode fault provided depth
  let y ← initial b mode fault provided depth
  let .pc pc _ := x.top.place | none
  let .pc pc' _ := y.top.place | none
  guard (x.index == y.index)
  guard ((pc,pc') ∈ (entries (atIndex a x.index)).zip (entries (atIndex b x.index)))
  let check := FrameVisits.check laws a (plans 128 laws a b)
  let rt := runtime a depth.isSome
  guard (check rt 300 x)
  guard (!check rt 1 x)
  guard (!check {broken a with router := rt.router} 300 x)
  -- Intercept only positive? on the edited side. Even the successful
  -- original run cannot discharge that visit with a primitive summary.
  let route := rt.router
  let intercept := fun p i l => route.selected p i l || targetName p l == some "positive?"
  let intercepted := {route with selected := intercept}
  guard (!check {rt with router := intercepted} 300 x)

-- Bound only the fixture run. Running out of steps, an unsupported
-- operation and an invalid result all fail the probe.
def observe (services : Stack.Host World) (a : Image) (mode fault : String) (provided : Bool)
    (depth : Option Nat) : Option (List String) := do
  let mut x ← initial a mode fault provided depth
  let mut events := []
  for _ in [:300] do
    if let .done v := x.top.place then
      if x.rest.isEmpty then return events ++ ["R " ++ (← out v)]
    let y := Stack.advance a services x
    events := events ++ (← instruction a depth.isSome x)
    if y.rest.length > x.rest.length && role a y.index != "method" then
      let parent ← y.rest.head?
      events := events ++ [s!"H {role a y.index} {parent.pc}"]
    let old := (← world x).log
    let now := (← world y).log
    guard (now.drop (now.length-old.length) == old)
    events := events ++ (now.take (now.length-old.length)).reverse
    x := y
  none

def sample (a b : Image) (calls : Bool) : Option Json := do
  let mut cases := #[]
  for (image,i) in [a,b].zipIdx do
    for mode in modes do
      for injection in injections do
        for depth in (if calls then [some 0,some 1,some 3] else [none] : List (Option Nat)) do
          for supplied in [false,true] do
            if !calls && supplied && injection != "none" then continue
            if i == 0 then audit a b mode injection supplied depth
            let events ← observe (runtime a calls) image mode injection supplied depth
            let title := mode ++ (depth.map (fun d => s!"-{d}")).getD ""
            cases := cases.push <| Json.mkObj [("side",toJson i), ("mode",.str title),
              ("injection",.str injection), ("provided",.bool supplied), ("trace",toJson events)]
  return .arr cases

end FrameCheck

def main (argv : List String) : IO Unit := do
  let calls := argv.head? == some "--calls"
  let [x,y] := (if calls then argv.drop 1 else argv) | throw <| IO.userError "expected two IBF paths"
  let l ← Observation.input x
  let r ← Observation.input y
  let .ok (some count) := Site.Exec.verify 128 FrameCheck.laws l r
    | throw <| IO.userError "missing or unverified frame"
  unless count == (if calls then 5 else 3) do throw <| IO.userError s!"unexpected count {count}"
  let .ok (some a) := Site.read l | throw <| IO.userError "left image"
  let .ok (some b) := Site.read r | throw <| IO.userError "right image"
  let some report := FrameCheck.sample a b calls | throw <| IO.userError "unhandled trace"
  IO.println report.compress
