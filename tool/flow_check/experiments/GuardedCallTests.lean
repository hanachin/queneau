import GuardedCallVM
import GuardedReturns
import experiments.Observation

namespace GuardedNumbers.Forward.Files
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

-- Compare a projection from each completed blksize call to the read.
-- A line hook acts just before the read. Here we place that change
-- on the returning edge of branchif, the only step in between.
def capacity := Value.ref 20001

def label : Value → Option String
  | .integer 4096 => some "block"  -- representative for the platform block size
  | .integer n => some (toString n)
  | .nil => some "nil"
  | .bool false => some "false"
  | v => if v == capacity then some "capacity" else none

def change (n : Nat) (mode : String) (s : State Unit) : Except (Result Unit) (State Unit) :=
  let write (i : Nat) (z : Value) := Except.ok {s with locals := s.locals.setIfInBounds i z}
  match mode with
  | "number" => write n (.integer 16)
  | "zero_size" => write n (.integer 0)
  | "slot_nil" => write n .nil
  | "slot_false" => write n (.bool false)
  | "capacity" => write n capacity
  | "other_slot" => write 1 (.ref 20002)
  | "raise_read" => .error (.raised (.ref 20003) s)
  | "interrupt_read" => .error (.raised (.ref 20004) s)
  | _ => .ok s

def runtime (n : Nat) (mode : String) : Host Unit where
  vm := fun _ => {primitive := fun _ _ _ => .error .invalid, interrupt := change n mode}
  reason := fun _ _ _ => .error
  payload := fun _ v _ => v
  pop := fun _ v s => .ok (.raised v s)
  capture := fun _ _ _ s => s.world
  restore := fun _ _ _ s t => (s.locals,t.world)

def modes := ["original","normal","zero","nil","early","late","entry","interrupt",
  "second","replace","change","unrelated","redirect","number","zero_size","slot_nil",
  "slot_false","capacity","other_slot","raise_read","interrupt_read"]

def second : String → Option Value
  | "early" | "late" | "entry" | "interrupt" | "redirect" => none
  | "second" | "replace" | "change" => some capacity
  | "zero" => some (.integer 0)
  | "nil" => some .nil
  | _ => some (.integer 8)

def sample (a : Image) (r : Claim) (mode : String) (z : Value) : Option String := do
  let q := r.demand.1
  let b := atIndex a r.index
  let [op] := Local.writes b q.slot (Slots.data b q.slot q.read) | none
  guard (op.pc == q.store.pc && q.slot == 0 && q.read == 13)
  let input : State Unit := ⟨[z],#[.nil,.ref 20000],.nil,()⟩
  let host := runtime q.slot mode
  let run := Slots.feeds? a host r.index q.slot q.read op
  guard (run 1 input).isNone
  let answer ← run 8 input
  let result ← match answer with
    | none => some "skip"
    | some s => do label (← s.locals[q.slot]?)
  return (← label z) ++ " " ++ result

def row (a : Image) (r : Claim) (mode : String) : Option String := do
  if mode == "original" then return ← sample a r mode (.integer 4096)
  let first ← sample a r "normal" (.integer 0)
  let some v := second mode | return first
  return first ++ " " ++ (← sample a r mode v)

def compare (a : Image) (r : Claim) (path : String) : IO Unit := do
  let mut lines := #[]
  for mode in modes do
    let some observed := row a r mode | throw (IO.userError s!"incomplete FileUtils sample {mode}")
    for different in [false,true] do
      lines := lines.push s!"{mode} {different} {observed}\n"
  unless String.join lines.toList == (← IO.FS.readFile path) do
    throw (IO.userError "different block size read in FileUtils")

end GuardedNumbers.Forward.Files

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
    if distribution then
      Files.compare a r (folder ++ "/reads-0")
      Files.compare b r (folder ++ "/reads-1")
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
