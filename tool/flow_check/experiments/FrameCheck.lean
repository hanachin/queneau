import experiments.FrameLaw
import experiments.MessageVM
import experiments.FrameVisits
import experiments.Observation
import Lean.Data.Json

namespace FrameCheck
open Flow Flow.Machine Site Site.Exec
open Lean (Json toJson)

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

-- A universal check alongside the per-execution audit. Include the
-- changed rescue and ensure, not just the parent and its normal return.
def entire (a b : Image) (calls : Bool) : Option Unit := do
  let (root,ns) ← certify a b calls
  let callee ← method a "check"
  let allow := (runtime a calls).router.allow a.pool
  let maps := plans 128 laws a b
  let w := routePlan a b calls root callee
  if calls then
    let check := Stack.Routes.check a w allow
    -- No proof that depth - 1 is integral, or no resolution of
    -- the target. Neither may count as a successful call check.
    guard (!check (fun l => (classify a.pool l).map (fun _ => false)) (target a))
    guard (!check (classify a.pool) (fun _ _ => none))
  guard (ns.mergeSort == (if calls then [1,3] else [1]))
  guard (w.scope.length == (if calls then 5 else 3))
  guard (!Stack.Captured.check a maps allow {w with scope := [root]})
  guard (!Stack.Captured.check a maps allow {w with view := fun i => if i == root then {} else w.view i})

def sample (a b : Image) (calls : Bool) : Option Json := do
  guard (names a.pool && names b.pool)
  entire a b calls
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

def factories (a b : Image) : Option Json := do
  let i ← method a "check"
  guard (method b "check" == some i)
  let maps := plans 64 FactoryVM.laws a b
  guard (Stack.Exceptions.check FactoryVM.laws a maps i)
  guard (!Stack.Exceptions.check ["exception-construction"] a maps i)
  let mut rows := #[]
  for (image,side) in [a,b].zipIdx do
    guard (sym image.pool 0 == some "new" && sym image.pool 1 == some "raise")
    for mode in ["none","lookup","message","construct"] do
      for flag in [false,true] do
        let trace ← FactoryVM.sample image i flag mode
        rows := rows.push (Json.arr #[toJson side,.str mode,.bool flag,toJson trace])
  return .arr rows

def messages (a b : Image) : Option Json := do
  let i ← method a "create"
  guard (method b "create" == some i)
  guard (MessageVM.certify a b i)
  let mut rows := #[]
  for (image,side) in [a,b].zipIdx do
    guard (sym image.pool 0 == some "new" && sym image.pool 1 == some "raise" &&
      sym image.pool 8 == some "+" && sym image.pool 9 == some "to_s")
    let inputs := [[], "300.0.0.1".toUTF8.data.toList,"日本語".toUTF8.data.toList,[97,0,98]]
    for mode in ["none","lookup","construct","allocate"] do
      for bytes in inputs do
        let (trace,out) ← MessageVM.sample image i bytes mode
        if mode == "allocate" then continue
        rows := rows.push (Json.arr #[toJson side,.str mode,toJson (bytes.map UInt8.toNat),
          toJson trace,toJson (out.map UInt8.toNat)])
  return .arr rows

-- Consume real method signatures, including optional entry addresses,
-- and compare the initial local array before any default executes.
def bindings (a : Image) : Option Json := do
  let router : Stack.Router (List Value) := {array := fun xs _ => some (0,xs)}
  let mut samples := #[]
  for b in a.bodies do
    let some name := methodName a b | continue
    let mut calls := #[]
    for n in [:7] do
      let args := (List.range n).map fun j => Value.integer (11+j : Nat)
      match Stack.bindMethod router (signature b) args [] with
      | none => calls := calls.push Json.null
      | some (position,slots,rest) =>
        let pc ← (entries b)[position]?
        calls := calls.push <| Json.mkObj [("pc",toJson pc),
          ("locals",toJson (slots.toList.map value)),("rest",toJson (rest.map value))]
    samples := samples.push (name,Json.arr calls)
  return Json.mkObj samples.toList

end FrameCheck

def main (argv : List String) : IO Unit := do
  if let ["--bindings",path] := argv then
    let .ok (some a) := Site.read (← Observation.input path) | throw <| IO.userError "invalid binding input"
    let some result := FrameCheck.bindings a | throw <| IO.userError "missing binding entry"
    IO.println result.compress
    return
  let messages := argv.head? == some "--messages"
  let argv := if messages then argv.drop 1 else argv
  let factory := argv.head? == some "--factory"
  let argv := if factory then argv.drop 1 else argv
  let entry := argv.head? == some "--entry"
  let argv := if entry then argv.drop 1 else argv
  let calls := argv.head? == some "--calls"
  let [x,y] := (if calls then argv.drop 1 else argv) | throw <| IO.userError "expected two IBF paths"
  let l ← Observation.input x
  let r ← Observation.input y
  let (mask,laws,n) :=
    if messages then (4096,MessageVM.laws,1)
    else if factory then (64,FactoryVM.laws,1)
    else (128,FrameCheck.laws,if calls then 5 else 3)
  let .ok (some count) := Site.Exec.verify mask laws l r
    | throw <| IO.userError "missing or unverified frame"
  unless count == n do throw <| IO.userError s!"unexpected count {count}"
  let .ok (some a) := Site.read l | throw <| IO.userError "left image"
  let .ok (some b) := Site.read r | throw <| IO.userError "right image"
  if messages then
    let some report := FrameCheck.messages a b | throw <| IO.userError "unsupported message"
    IO.println report.compress
    return
  if factory then
    let some report := FrameCheck.factories a b | throw <| IO.userError "unsupported factory"
    IO.println report.compress
    return
  if entry then
    IO.println (Lean.toJson (FrameCheck.certify a b calls)).compress
    return
  let some report := FrameCheck.sample a b calls | throw <| IO.userError "unhandled trace"
  IO.println report.compress
