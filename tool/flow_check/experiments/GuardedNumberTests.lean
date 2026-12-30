import GuardedAccess
import GuardedArguments
import experiments.Observation

-- Fixed fixtures. The grant on the local allows the structural comparison
-- to produce a candidate. The extra analysis must independently account
-- for every numeric site and must find the same provider on both sides.
namespace GuardedNumbers.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Context

structure Expected where
  bodies : Nat
  index : Nat
  slot : Nat
  pcs : Nat × Nat × Nat × Nat
  calls : Nat
  method : String
  test : String
  symbol : Option String

def origin (a : Image) (i : Nat) (q : Demand) (name : String) : Option (String × Nat × Nat × Nat × Nat) := do
  let id ← key a i q name
  let r ← receiver a i q id
  let provider ← producer a.pool (atIndex a i) r.store.source
  return (provider,r.slot,r.store.fromPC,r.store.pc,r.read q id)

def checkSite (a : Image) (c : Claim Demand) (e : Expected) : Bool :=
  let q := c.demand
  let op := q.store.source
  let sent := (atIndex a c.index).code.toList.filter (·.label == op)
  let source := producer a.pool (atIndex a c.index) op
  c.index == e.index && q.root == c.index && q.slot == e.slot &&
    (q.store.fromPC,q.store.pc,q.read,c.pc) == e.pcs && sent.length == e.calls &&
    (key a c.index q "seconds").isSome == (e.symbol == some "seconds") &&
    (key a c.index q "zone").isSome == (e.symbol == some "zone") &&
    source == some e.method && q.test.op == e.test

def positive : List (String × Expected) :=
  [("fileutils",⟨209,108,0,(2,5,13,15),1,"blksize","==",none⟩),
   ("time",⟨22,13,6,(52,56,81,83),21,"[]","<",some "seconds"⟩),
   ("second",⟨2,1,0,(2,5,19,21),2,"blksize","==",none⟩),
   ("keyed",⟨2,1,0,(4,7,23,25),2,"[]","<",some "seconds"⟩),
   ("otherKey",⟨2,1,0,(4,7,23,25),2,"[]","<",some "zone"⟩),
   ("zone",⟨2,1,0,(15,18,26,28),1,"[]","==",some "zone"⟩),
   ("seconds",⟨2,1,0,(15,18,26,28),1,"[]","==",some "seconds"⟩),
   ("sourced",⟨2,1,0,(11,14,22,24),1,"[]","<",some "seconds"⟩),
   ("different",⟨2,1,0,(22,25,33,35),1,"[]","<",some "seconds"⟩),
   ("bypassKey",⟨2,1,0,(19,22,30,32),1,"[]","<",none⟩),
   ("substitute",⟨2,1,0,(18,21,29,31),1,"[]","<",some "seconds"⟩)]

def provider : String → Option (String × Nat × Nat × Nat × Nat)
  | "time" => some ("_strptime",7,12,15,48)
  | "zone" | "seconds" => some ("_strptime",1,6,9,11)
  | "sourced" => some ("lookup",1,2,5,7)
  | "substitute" => some ("other",1,9,12,14)
  | _ => none

def negative := ["drop","other","late","join","revisit","bypass","notnil"]

def run (name before after : String) : IO Unit := do
  let x ← Observation.input before
  let y ← Observation.input after
  let localName := match name with
    | "fileutils" => "s"
    | "time" => "seconds"
    | "zone" | "seconds" => "zone"
    | _ => "x"
  let laws := ["numeric-predicates","number:" ++ localName]
  let result ← IO.ofExcept (GuardedNumbers.audit laws x y)
  match positive.lookup name with
  | some e =>
    let some (a,b,rows) := result | throw (IO.userError s!"{name}: no guarded demand")
    let [c] := rows.flatten | throw (IO.userError s!"{name}: expected one claim")
    unless rows.length == e.bodies && checkSite a c e && checkSite b c e do
      throw (IO.userError s!"{name}: changed origin")
    for image in [a,b] do
      unless origin image c.index c.demand (e.symbol.getD "seconds") == provider name do
        throw (IO.userError s!"{name}: changed table receiver")
  | none =>
    unless result.isNone do throw (IO.userError s!"{name}: unexpected guarded demand")
    let some (a,b) ← IO.ofExcept (Site.readPair laws x y) | throw (IO.userError s!"{name}: unreadable")
    let comparable := Site.Exec.check 128 laws a b
    if negative.contains name then
      unless comparable && (Context.numbers.inventory laws a (plans 128 laws a b)).isSome do
        throw (IO.userError s!"{name}: failed before guarded analysis")
    else if comparable then
      throw (IO.userError s!"{name}: missed a change to the call or predicate")

def names := positive.map Prod.fst ++ negative ++ ["changedKey","changedPredicate"]

end GuardedNumbers.Fixture

namespace GuardedNumbers.Access.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

def extra := ["afterGuard","afterReturn","fall","clobber","clobberAfter","clobberPath",
  "call","testY","sideExit","branchY","alias","reassign","nilTest","rescueRead","again"]

-- None denotes a direct read. A tested value with no further obligations
-- still has to pass the truth guard (the fall-through case).
structure Expected where
  method : String
  fromPC : Nat
  read : Nat
  lookup : Nat
  effects : Option (List (Nat × String))

def expected : String → Option Expected
  | "time" => some ⟨"_strptime",12,48,52,some [(19,"poll"),(44,"raise")]⟩
  | "seconds" => some ⟨"_strptime",6,11,15,none⟩
  | "sourced" => some ⟨"lookup",2,7,11,none⟩
  | "substitute" | "reassign" => some ⟨"other",9,14,18,none⟩
  | "afterGuard" => some ⟨"lookup",2,18,22,some [(9,"poll"),(14,"raise")]⟩
  | "afterReturn" => some ⟨"lookup",2,13,17,some [(9,"poll")]⟩
  | "fall" => some ⟨"lookup",2,11,15,some []⟩
  | "sideExit" => some ⟨"lookup",2,17,21,some [(9,"poll"),(13,"warn")]⟩
  | _ => none

def recorded (a : Image) (i : Nat) : Route → Option (List (Nat × String))
  | .immediate => none
  | .tested es => some (es.map fun
    | .poll pos => (pos,"poll")
    | .exit pos l => (pos,(producer a.pool (atIndex a i) l).getD "?"))

def verify (name before after : String) : IO Unit := do
  let x ← Observation.input before
  let y ← Observation.input after
  let localName := match name with
    | "time" => "seconds"
    | "zone" | "seconds" => "zone"
    | _ => "x"
  let laws := ["numeric-predicates","number:" ++ localName]
  let some (a,b,old) ← IO.ofExcept (GuardedNumbers.audit laws x y)
    | throw (IO.userError s!"{name}: failed before the receiver check")
  let [oldClaim] := old.flatten | throw (IO.userError s!"{name}: expected one claim")
  let provider := match expected name with
    | some e => e.method
    | none => if name == "zone" then "_strptime" else "lookup"
  let rows ← IO.ofExcept ((Access.scheme b provider "seconds").audit 128 laws x y)
  match expected name, rows with
  | none, none =>
    -- Check the reason on each side. In particular, the call and write
    -- controls must get past the key and receiver filters.
    for image in [a,b] do
      let i := oldClaim.index
      let q := oldClaim.demand
      match key image i q "seconds" with
      | none =>
        unless ["zone","bypassKey"].contains name do
          throw (IO.userError s!"{name}: lost the key")
      | some id =>
        match GuardedNumbers.receiver image i q id with
        | none =>
          unless ["different","rescueRead"].contains name do
            throw (IO.userError s!"{name}: lost the receiver")
        | some r =>
          let body := atIndex image i
          unless producer image.pool body r.store.source == some "lookup" &&
            !check body r (r.read q id) do
            throw (IO.userError s!"{name}: expected a blocked path from lookup")
  | some e, some claims =>
    let [c] := claims.flatten | throw (IO.userError s!"{name}: expected one request")
    let p := c.demand
    unless c.index == oldClaim.index && p.number == oldClaim.demand &&
      p.owner.store.fromPC == e.fromPC && p.owner.read p.number p.symbol == e.read &&
      p.number.store.fromPC == e.lookup && claims.length == a.bodies.size do
      throw (IO.userError s!"{name}: unexpected source or read")
    for image in [a,b] do
      let actual := recorded image c.index p.path
      unless actual == e.effects do throw (IO.userError s!"{name}: effects {repr actual}")
    let wrong := if provider == "other" then "lookup" else "other"
    for (method,field) in [(provider,"zone"),(wrong,"seconds")] do
      let alt ← IO.ofExcept ((Access.scheme b method field).audit 128 laws x y)
      unless alt.isNone do throw (IO.userError s!"{name}: accepted {method} / {field}")
  | _, _ => throw (IO.userError s!"{name}: unexpected access result")

end GuardedNumbers.Access.Fixture

namespace GuardedNumbers.Argument.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

def extra := ["secondArg","sameName","afterSend","optional","indirect","otherSend","oneArg","boundAgain",
  "defaultAfter","lead","keyword","restOnly","block","lambda"]

-- Zero-based ordinal and slot index. The actual local table has the
-- opposite order, and adding another local changes the slot number.
def expected : String → Option (String × Nat × Nat)
  | "fileutils" => some ("blksize",0,1)
  | "second" | "lead" => some ("blksize",0,2)
  | "secondArg" | "sameName" => some ("blksize",1,1)
  | "otherSend" => some ("size",0,2)
  | _ => none

def verify (name before after : String) : IO Unit := do
  let x ← Observation.input before
  let y ← Observation.input after
  let localName := if name == "fileutils" then "s" else "x"
  let laws := ["numeric-predicates","number:" ++ localName]
  let some (a,b,old) ← IO.ofExcept (GuardedNumbers.audit laws x y)
    | throw (IO.userError s!"{name}: failed before checking the argument")
  let [oldClaim] := old.flatten | throw (IO.userError s!"{name}: expected one demand")
  let (method,arg,slot) := (expected name).getD ("blksize",0,0)
  let got ← IO.ofExcept ((Argument.scheme b method arg).audit 128 laws x y)
  match expected name,got with
  | none,none =>
    if name == "block" || name == "lambda" then
      for image in [a,b] do
        let body := atIndex image oldClaim.index
        unless body.frame.metadata[0]? == some 2 &&
          Local.ordinal (signature body) 1 == some 0 &&
          subject image.pool oldClaim.demand.store.source == some method do
          throw (IO.userError s!"{name}: expected a similar read on a block parameter")
  | some _,some rows =>
    let [c] := rows.flatten | throw (IO.userError s!"{name}: expected one call")
    unless c.index == oldClaim.index && c.demand.1 == oldClaim.demand &&
      c.demand.2.argument == arg && c.demand.2.slot == slot && rows.length == a.bodies.size do
      throw (IO.userError s!"{name}: wrong argument")
    let other := if method == "size" then "blksize" else "size"
    for (m,n) in [(method,1-arg),(other,arg)] do
      let wrong ← IO.ofExcept ((Argument.scheme b m n).audit 128 laws x y)
      unless wrong.isNone do throw (IO.userError s!"{name}: accepted {m} on argument {n}")
  | _,_ => throw (IO.userError s!"{name}: unexpected argument result")

end GuardedNumbers.Argument.Fixture

def main (args : List String) : IO Unit := do
  let prior := GuardedNumbers.Fixture.names
  let extra := GuardedNumbers.Access.Fixture.extra
  let mut rest := args
  let arguments := GuardedNumbers.Argument.Fixture.extra
  for label in prior ++ extra ++ arguments do
    let n :: before :: after :: more := rest | throw (IO.userError s!"missing {label}")
    unless label == n do throw (IO.userError s!"expected {label}, got {n}")
    if prior.contains n then GuardedNumbers.Fixture.run n before after
    if extra.contains n || ["time","zone","seconds","sourced","substitute","different","bypassKey"].contains n then
      GuardedNumbers.Access.Fixture.verify n before after
    if arguments.contains n || ["fileutils","second"].contains n then
      GuardedNumbers.Argument.Fixture.verify n before after
    rest := more
  unless rest.isEmpty do throw (IO.userError "extra arguments")
  IO.println "checked guarded number origins and receiver paths"
