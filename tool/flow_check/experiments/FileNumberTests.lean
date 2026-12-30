import FileNumberAudit
import experiments.Observation

/-! Use the instrumented compiler's IBF. Changing only the path
    preserves MRI's source hash, but must invalidate a file grant. -/
namespace FileNumberTests
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

structure Sample where
  key : String
  name : String := "n"
  mode : Nat := 128
  extra : List String := []
  stores : Nat := 0

def cases : List Sample := [
  { key := "local" }, { key := "outer" }, { key := "ivar", name := "@n" },
  { key := "result" }, { key := "remainder", name := "%" }, { key := "reversed" },
  { key := "ordered", mode := 4096, extra := ["integer-order:n"] }, { key := "rescue" },
  { key := "stored", stores := 1 }, { key := "moves", mode := Composed.mode, stores := 1 },
  { key := "tail", mode := Composed.mode, stores := 1 },
  { key := "polls", mode := 4096, extra := ["unobserved-branch-polls","non-false:local:k"], stores := 1 }]

def inspect (test : Sample) (args : List String) (a b : Image) (file : String) : Bool := Id.run do
  let some c := Details.selection test.mode args a b | return false
  unless a.pool = b.pool && a.bodies.size == b.bodies.size do return false
  let mut uses := 0
  let mut stored := 0
  for i in [:a.bodies.size] do
    let x := atIndex a i
    let y := atIndex b i
    unless FileNumber.path a.pool x == some file && FileNumber.path b.pool y == some file do return false
    for t in c.maps i do
      let .law _ r .. := t.part | continue
      if FileNumber.independent args a.pool x r then continue
      unless NumberAdmission.ordinary args a i t do
        unless (NumberEvidence.identify args a b i t).isSome do return false
        stored := stored+1
        continue
      let some l := FileNumber.operand r | return false
      let previous := FileNumber.previous r test.name
      unless FileNumber.permit args a.pool x l == some (FileNumber.term file test.name) &&
        FileNumber.permit args b.pool y l == some (FileNumber.term file test.name) &&
        authorized previous a.pool x r && FileNumber.independent previous a.pool x r do return false
      uses := uses+1
  return uses == 1 && stored == test.stores

def check (test : Sample) (inputs : List IBF.Input) : IO Unit := do
  let [x,y,u,v] := inputs | throw <| IO.userError "expected four inputs"
  unless x.stamp == y.stamp && u.stamp == v.stamp do
    throw <| IO.userError s!"source stamps for {test.key}"
  let mut prior := none
  let a := "lib/a.rb"
  let b := "other/a.rb"
  for (name,l,r) in [(a,x,u),(b,y,v),(a,x,u)] do
    let grant := FileNumber.term name test.name
    let policies := [(FileNumber.term a test.name, name == a), (FileNumber.term b test.name, name == b),
      (FileNumber.term "a.rb" test.name,false), (FileNumber.term name "wrong",false),
      ("number:" ++ test.name,true), (grant,true)]
    for (permission,want) in policies do
      let args := "numeric-predicates" :: permission :: test.extra
      let (answer,cache) := Details.dispatch test.mode args prior l r
      prior := cache
      let expected := (← IO.ofExcept answer).isSome
      unless expected == want && (Details.inspect test.mode args l r).isSome == want do
        throw <| IO.userError s!"wrong decision for {test.key} at {name} with {permission}"
      if permission == grant then
        let some (lhs,rhs) ← IO.ofExcept (readPair args l r) | throw <| IO.userError test.key
        unless inspect test args lhs rhs name do
          throw <| IO.userError s!"wrong evidence for {test.key} at {name}"
  -- Repeat the same policy on alternating byte-identical sources with
  -- distinct paths. Also re-use an exact pair on both hits and misses.
  let fixed := "numeric-predicates" :: FileNumber.term a test.name :: test.extra
  for (l,r,want) in [(x,u,true),(x,u,true),(y,v,false),(y,v,false),(x,u,true)] do
    let (answer,cache) := Details.dispatch test.mode fixed prior l r
    prior := cache
    unless (← IO.ofExcept answer).isSome == want do throw <| IO.userError s!"cache leak for {test.key}"
  for (l,r) in [(x,v),(y,u)] do
    let args := "numeric-predicates" :: FileNumber.term a test.name :: FileNumber.term b test.name :: test.extra
    let (answer,cache) := Details.dispatch test.mode args prior l r
    prior := cache
    unless (← IO.ofExcept answer).isNone do throw <| IO.userError s!"crossed inputs for {test.key}"

end FileNumberTests

def main (args : List String) : IO Unit := do
  let mut rows := args
  for test in FileNumberTests.cases do
    let label :: l :: x :: r :: y :: rest := rows | throw <| IO.userError s!"missing {test.key}"
    rows := rest
    unless label == test.key do throw <| IO.userError s!"expected {test.key}, got {label}"
    FileNumberTests.check test (← [l,x,r,y].mapM Observation.input)
  unless rows.isEmpty do throw <| IO.userError "trailing inputs"
  IO.println s!"verified {FileNumberTests.cases.length} scoped numeric examples"
