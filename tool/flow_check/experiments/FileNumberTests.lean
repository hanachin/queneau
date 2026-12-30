import FileNumberReport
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
  more : List String := []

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

-- Check the worker's serialized response too. Unlike the coverage proof,
-- this also checks the count and rejects duplicate grants in these examples.
private def reported (test : Sample) (args : List String) (before after : IBF.Input)
    (file : String) (names : List String) (want : Bool) : Bool := Id.run do
  let value := ContractDetails.report test.mode args before after
  let .ok copy := Lean.Json.parse value.compress | return false
  if !want then return copy == Details.unavailable
  let .ok (.arr sites) := copy.getObjVal? "sites" | return false
  let mut left := names
  for site in sites do
    let .ok required := site.getObjValAs? (List String) "requires" | return false
    unless required.any (·.startsWith "file-number:") do continue
    let .ok name := site.getObjValAs? String "subject" | return false
    let order := test.extra.filter (·.startsWith "integer-order:")
    unless left.contains name && required == FileNumber.term file name :: order do return false
    left := left.erase name
  return left.isEmpty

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
        unless reported test args l r name [test.name] true do
          throw <| IO.userError s!"wrong file grant for {test.key} at {name}"
        let some (lhs,rhs) ← IO.ofExcept (readPair args l r) | throw <| IO.userError test.key
        unless inspect test args lhs rhs name do
          throw <| IO.userError s!"wrong evidence for {test.key} at {name}"
  -- A global order witness can cover the same comparison. When both
  -- alternatives are present, the numeric read takes the file route.
  if test.key == "reversed" then
    for (file,l,r) in [(a,x,u),(b,y,v)] do
      let grant := FileNumber.term file test.name
      let terms := ["numeric-predicates","integer-order:" ++ test.name,grant]
      for args in [terms,terms.reverse] do
        let (answer,cache) := Details.dispatch test.mode args prior l r
        prior := cache
        unless (← IO.ofExcept answer).isSome && reported test args l r file [test.name] true do
          throw <| IO.userError s!"wrong overlapping grant at {file}"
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

-- Re-run a successful comparison with just its declared file terms.
-- Every user-specified operand must be present in both actual frames.
private def exactGrants (test : Sample) (args : List String) (a b : Image)
    (file : String) (names : List String) : Bool := Id.run do
  let some c := Details.selection test.mode args a b | return false
  let mut left := names
  for i in [:a.bodies.size] do
    let x := atIndex a i
    let y := atIndex b i
    for t in c.maps i do
      let .law _ rule .. := t.part | continue
      unless FileNumber.comparison rule do continue
      let some l := FileNumber.operand rule | return false
      let some name := producer a.pool x l | return false
      let needed := FileNumber.terms rule file name
      unless left.contains name && FileNumber.declared args a.pool x rule == some needed &&
             FileNumber.required b.pool y rule == some needed &&
             FileNumber.permit needed a.pool x l == some (FileNumber.term file name) &&
             FileNumber.permit needed b.pool y l == some (FileNumber.term file name) &&
             authorized needed a.pool x rule && FileNumber.aligned needed a.pool x y rule &&
             (NumberEvidence.identify args a b i t).isNone do return false
      left := left.erase name
  return left.isEmpty

def standalone (test : Sample) (inputs : List IBF.Input) : IO Unit := do
  let [x,y,u,v] := inputs | throw <| IO.userError "expected four inputs"
  unless x.stamp == y.stamp && u.stamp == v.stamp do throw <| IO.userError test.key
  let names := test.name :: (if test.stores == 1 then ["m"] else test.more)
  let a := "lib/a.rb"
  let b := "other/a.rb"
  let grants := fun path => names.map (FileNumber.term path) ++ test.extra
  let mut prior := none
  for (path,l,r,s,t) in [(a,x,u,y,v),(b,y,v,x,u),(a,x,u,y,v)] do
    let full := grants path
    -- Remove every required declaration one at a time. Bare number:
    -- hints, another file or the wrong input cannot restore any of them.
    let trials := [(full,l,r,true),(full,s,t,false),(full,l,r,true),
      (grants "a.rb",l,r,false),(full ++ grants b ++ grants a,l,t,false),
      (names.map ("number:" ++ ·) ++ test.extra,l,r,false)] ++
      full.map (fun key => (full.erase key,l,r,false))
    for (args,before,after,want) in trials do
      let (answer,cache) := Details.dispatch test.mode args prior before after
      prior := cache
      unless (← IO.ofExcept answer).isSome == want &&
             (Details.inspect test.mode args before after).isSome == want &&
             reported test args before after path names want do
        throw <| IO.userError s!"unexpected standalone check for {test.key}, {path}, {args}"
    let some (lhs,rhs) ← IO.ofExcept (readPair full l r) | throw <| IO.userError test.key
    unless exactGrants test full lhs rhs path names do
      throw <| IO.userError s!"missing standalone terms for {test.key} at {path}"

def isolated : List Sample := [
  { key := "size", name := "size" },
  { key := "ordered-size", name := "size", mode := 4096, extra := ["integer-order:size"] },
  { key := "separate", name := "%", more := ["size"] },
  { key := "assignment", name := "%", stores := 1 }]

end FileNumberTests

def main (args : List String) : IO Unit := do
  let mut rows := args
  let all := FileNumberTests.cases ++ FileNumberTests.isolated
  for test in all do
    let label :: l :: x :: r :: y :: rest := rows | throw <| IO.userError s!"missing {test.key}"
    rows := rest
    unless label == test.key do throw <| IO.userError s!"expected {test.key}, got {label}"
    let inputs ← [l,x,r,y].mapM Observation.input
    if FileNumberTests.cases.any (·.key == test.key) then FileNumberTests.check test inputs
    FileNumberTests.standalone test inputs
  unless rows.isEmpty do throw <| IO.userError "trailing inputs"
  IO.println s!"verified {all.length} scoped numeric examples"
