import ClosedGuards
import Lean.Data.Json

/-! Present facts from the same path traversal used in the comparison.
    A diagnostic is requested only after a decision and cannot authorize
    an edit. We omit ordinary flow matches, which need no guard facts. -/
namespace Flow.GuardDetails
open Lean Machine Facts GuardFlow

def describe (info : Info) : String :=
  if info.nonNil && info.nonFalse then "truthy"
  else if info.nonNil then "non-nil"
  else if info.nonFalse then "non-false"
  else "unknown"

def slot (l : Label) : Option Nat :=
  match l.opcode, l.operands with
  | "getlocal_WC_0", [.word i] | "setlocal_WC_0", [.word i]
  | "getlocal", [.word i,.word 0] | "setlocal", [.word i,.word 0] => some (i-3)
  | _, _ => none

def hop (s : Hop) : Json := Id.run do
  let mut fields := [("pc",toJson s.left),("after",toJson s.right)]
  if let some op := s.before then
    fields := ("op",toJson op.opcode) :: fields
    if let some i := slot op then fields := ("slot",toJson i) :: fields
    if s.after.isSome && ["branchif","branchunless","branchnil"].contains op.opcode then
      fields := ("edge",Json.str (if s.edge == 0 then "taken" else "fall-through")) :: fields
  if let some op := s.after then
    if s.before.map Label.opcode != some op.opcode then fields := ("newOp",toJson op.opcode) :: fields
  if s.before.isNone || s.after.isNone then fields := ("silentPair",toJson true) :: fields
  if s.following.nonNil || s.following.nonFalse then
    fields := ("top",Json.str (describe s.following)) :: fields
  return Json.mkObj fields

def detail {keep p} (record : Nat) (m : Finding keep p) : Json :=
  let subject := match m.subject with
    | .top => "stack"
    | .local _ => "local"
    | .alias => "alias"
  let other := match m.subject with
    | .local i => [("slot",toJson i)]
    | _ => []
  let value := if m.info.falsy && (m.change == "taken-only" || m.change == "fall-through-only") then
      if m.info.nonNil then "false" else "nil"
    else describe m.info
  .mkObj ([("record",toJson record),("pcBefore",toJson m.left),("pcAfter",toJson m.right),
    ("change",toJson m.change),("subject",Json.str subject),("value",Json.str value),
    ("path",toJson (m.path.reverse.map hop))] ++ other)

def collect (keep : Bool) (left right : IBF.Input) : Option (Array Json) := do
  let .ok (some _) := (if keep then GuardIBF.verifyWith true left right else ClosedGuards.verify left right) | none
  let a ← (IBF.decode left).toOption
  let b ← (IBF.decode right).toOption
  let mut facts := #[]
  let mut space := 4096
  for ((x,y),i) in (a.records.zip b.records).zipIdx do
    if x != y && !Images.flow x y then
      let g ← Linear.blockGraph x
      let h ← Linear.blockGraph y
      let start := Path.start keep a.literals
      let proof ← GuardFlow.inspect keep a.literals g h GuardIBF.depth GuardIBF.work {} 0 0 (some start)
      for m in proof.val.facts do
        let cost := m.path.length + 1
        guard (cost ≤ space)
        space := space - cost
        facts := facts.push (detail i m)
  return facts

def report (keep : Bool) (left right : IBF.Input) : Json :=
  match collect keep left right with
  | none => Json.mkObj [("status",.str "unavailable")]
  | some facts => Json.mkObj [("status",.str "checked"),("facts",toJson facts)]

end Flow.GuardDetails
