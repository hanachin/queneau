import GuardedCallVM
import experiments.Observation

namespace GuardedNumbers.Forward.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

def names := ["fileutils","minimal","explicit","changed","oneArg","more","via","mutate","chain",
  "twoCalls","mixed","branch","bypass","conditional","handler","repeat","skip","splat","converted",
  "target","explicitReceiver","callback","catch","again","alternate","redefined","secondChange"]

-- Caller, producer PC, call PC, callee and the start of the law.
def locations : String → Option (List (Nat × Nat × Nat × Nat × Nat))
  | "fileutils" => some [(179,15,18,108,15)]
  | "minimal" | "explicit" | "catch" => some [(2,3,6,1,15)]
  | "twoCalls" => some [(2,3,6,1,15),(2,13,16,1,15)]
  | "repeat" => some [(3,3,6,1,15)]
  | "skip" | "again" => some [(2,9,12,1,15)]
  | _ => none

def replay (folder : String) (a b : Image) (index : Nat) : IO Unit := do
  for point in ["none","branch","method-leave","method-pop"] do
    let some l := VM.samples a index 0 point | throw (IO.userError s!"before: {point}")
    let some r := VM.samples b index 1 point | throw (IO.userError s!"after: {point}")
    let actual ← IO.FS.readFile (folder ++ "/" ++ point ++ ".out")
    unless String.intercalate "\n" (l ++ r) ++ "\n" == actual do
      throw (IO.userError s!"MRI and Lean execution differ at {point}")

def check (folder label before after : String) : IO Unit := do
  let left ← Observation.input before
  let right ← Observation.input after
  let distribution := label == "fileutils"
  let laws := ["numeric-predicates",if distribution then "number:s" else "number:x"]
  let target := if distribution then "fu_blksize" else "size"
  let some (a,b) ← IO.ofExcept (Site.readPair laws left right)
    | throw (IO.userError s!"{label}: failed to read pair")
  let some rows ← IO.ofExcept ((Argument.scheme b "blksize" 0).audit 128 laws left right)
    | throw (IO.userError s!"{label}: failed before caller inspection")
  let found := scan a b rows "stat" target "blksize"
  let chosen := found.bind (Forward.select laws a b)
  match locations label,found,chosen with
  | some expected,some hits,some r =>
    let got := hits.map fun (e,c) => (e.index,e.fromPC,e.pc,e.target,c.pc)
    unless got == expected && r.demand.2.slot == 1 && r.demand.2.argument == 0 &&
      r.demand.1.store.fromPC == 2 do
      throw (IO.userError s!"{label}: unexpected transfer {repr got}")
    for (e,_) in hits do
      -- The same send at the wrong PC or to the wrong body is not evidence.
      unless (inspect a b "stat" target e.index e.fromPC e.target).isNone &&
        (inspect a b "stat" target e.index e.pc e.index).isNone do
        throw (IO.userError s!"{label}: accepted a wrong call or destination")
    for (src,dst,last) in [("other",target,"blksize"),("stat","drive","blksize"),("stat",target,"other")] do
      unless (scan a b rows src dst last).isNone do throw (IO.userError s!"{label}: accepted a wrong name")
    unless (scan a b (rows.set r.index []) "stat" target "blksize").isNone &&
      (scan a b (rows.set r.index [r,r]) "stat" target "blksize").isNone do
      throw (IO.userError s!"{label}: accepted a missing or duplicate claim")
    if label == "twoCalls" then replay folder a b r.index
  | none,none,none =>
    if label == "secondChange" then throw (IO.userError "expected a valid single call")
    unless ((sends a target).isEmpty == (label == "target")) &&
      ((definition a target).isNone == (label == "redefined")) do
      throw (IO.userError s!"{label}: missing name or definition")
    if label == "mixed" then
      unless sends a target == [(2,6),(2,16)] &&
        (inspect a b "stat" target 2 6 1).isSome && (inspect a b "other" target 2 16 1).isSome do
        throw (IO.userError "missing mixed paths")
  | none,some hits,none =>
    unless label == "secondChange" && hits.length == 1 && rows.flatten.length == 2 do
      throw (IO.userError s!"{label}: unexpected caller or additional change")
  | _,_,_ => throw (IO.userError s!"{label}: unexpected proof result")

end GuardedNumbers.Forward.Fixture

open GuardedNumbers.Forward.Fixture

def main (args : List String) : IO Unit := do
  let folder :: files := args | throw (IO.userError "missing trace directory")
  let mut rest := files
  for name in names do
    let label :: left :: right :: more := rest | throw (IO.userError s!"missing {name}")
    unless name == label do throw (IO.userError s!"expected {name}, got {label}")
    check folder label left right
    rest := more
  unless rest.isEmpty do throw (IO.userError "extra inputs")
  IO.println "checked guarded call stack and MRI traces"
