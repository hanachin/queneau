import FrameFile
import GuardDetails

/-! Diagnostics revalidate the whole pair. Show the two real instruction
    ranges separately, since a moved write has no step-for-step path. -/
namespace Site.Exec.Frames
open Lean Flow

def instruction (op : Op) :=
  let index := match op.label with
    | ⟨"getlocal_WC_1",_,[.word (n+3)]⟩ => some n
    | _ => GuardDetails.slot op.label
  let slot := match index with
    | some k => [("slot",toJson k)]
    | none => []
  Json.mkObj ([("pc",toJson op.pc),("op",toJson op.label.opcode),("event",toJson op.label.event)] ++ slot)

def instructions (b : Body) (start stop : Nat) :=
  (b.code.filter (fun o => start ≤ o.pc && o.pc < stop)).map instruction

def detail (left : Image) (i : Nat) (a b : Body) (t : Span) : Option Json := do
  let (name,subject,extra) ← match t.change with
    | .tail .. => some ("unreachable-tail","return",[])
    | .shift _ (.parent n) k => do
      let e ← Parent.find left i t.u n k
      let next := Json.mkObj [("record",toJson (if e.dest.parent then e.owner else i)),
        ("slot",toJson e.dest.slot),("pcBefore",toJson t.u),("pcAfter",toJson t.v)]
      some ("local-write","local",[("slot",toJson k),("producer",toJson "getlocal_WC_1"),
        ("parent",toJson e.owner),("readSlot",toJson n),("nextWrite",next)])
    | .shift _ q k => some ("local-write","local",[("slot",toJson k),("producer",toJson q.label.opcode)])
    | _ => none
  return .mkObj ([("record",toJson i),("pcBefore",toJson t.x),("pcAfter",toJson t.y),
    ("change",toJson name),("subject",toJson subject),
    ("beforeOps",toJson (instructions a t.x t.u)),("afterOps",toJson (instructions b t.y t.v))] ++ extra)

def collect (left right : IBF.Input) : Option (Array Json) := do
  let x ← (IBF.decode left).toOption
  let y ← (IBF.decode right).toOption
  -- An unavailable old path must not turn into a different explanation.
  guard ((ClosedGuards.rows x y 0 x.records y.records).isNone)
  let (a,b) ← inspect x y
  let mut result := #[]
  for ((l,r),i) in (a.bodies.zip b.bodies).toList.zipIdx do
    for t in proposal l r do
      if let some fact := detail a i l r t then
        guard (result.size < 1024)
        result := result.push fact
  guard (!result.isEmpty)
  return result

def report (keep : Bool) (left right : IBF.Input) : Json :=
  if keep then GuardDetails.report true left right
  else match GuardDetails.collect false left right <|> collect left right with
    | some facts => Json.mkObj [("status",.str "checked"),("facts",toJson facts)]
    | none => Json.mkObj [("status",.str "unavailable")]

end Site.Exec.Frames
