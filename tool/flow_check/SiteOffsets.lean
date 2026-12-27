import OffsetPool
import ArrayIndex

/-! A replacement covers a complete [] expression. The receiver
    and the one used to compute the endpoint must be the same postfix
    program. No method or field is assumed to be a repeatable read. -/
namespace Site.Offsets
open Flow Flow.Machine

def mode := 16777216

inductive Start where
  | item
  | range (load : Label) (value : Int) (inclusive : Bool)
  deriving DecidableEq

def Start.form : Start → ArrayIndex.Form
  | .item => .item
  | .range _ i b => .range i b

def Start.before : Start → Array Label
  | .item => #[]
  | .range l .. => #[l]

def range (incl : Bool) := word "newrange" (if incl then 0 else 1)

def Start.after : Start → Array Label
  | .item => #[]
  | .range _ _ b => #[Offsets.range b]

-- Decode endpoints again from the relocated graph. A nil endpoint is
-- never an integer here, even if endless-slice is also enabled.
def decode (p : Pool) (id : Nat) : Option (ArrayIndex.Form × Int) := do
  match ← Machine.literal p id with
  | .integer v => return (.item,v)
  | .ref i =>
    let v ← p[i]?
    guard (v.tag == 73 && v.bytes.isEmpty)
    let [0,3,a,b,flag] := v.fields.toList | none
    guard (flag ≤ 1)
    let .integer x ← Machine.literal p a | none
    let .integer y ← Machine.literal p b | none
    return (.range x (flag == 0),y)
  | _ => none

def Start.matches (p : Pool) : Start → Bool
  | .item => true
  | .range l i _ => l.event == 0 && Exchange.immediate p l == some i

structure Change where
  receiver : Reads.Receiver
  start : Start
  lengthOp : Label
  amount : Label
  subtract : Label
  k : Nat
  argument : Nat
  index : Label
  deriving DecidableEq

def Change.oldArg (q : Change) :=
  q.start.before ++ q.receiver.again ++ #[q.lengthOp,q.amount,q.subtract] ++ q.start.after

def Change.newArg (q : Change) := word "putobject" q.argument

def Change.old (q : Change) := q.receiver.first ++ q.oldArg ++ #[q.index]
def Change.new (q : Change) := q.receiver.first ++ #[q.newArg] ++ #[q.index]

def Change.required (q : Change) (p : Pool) (a : Body) : Option (List String) := do
  return "array-index" :: (← q.receiver.names p a).map ("pure:" ++ ·)

def Change.operands (q : Change) (p : Pool) :=
  measure p q.lengthOp && minus p q.subtract &&
    decide (q.index = send "[]" 1 ∨ q.index = send "[]" 1 20) &&
    q.start.matches p && q.amount.event == 0 && Exchange.immediate p q.amount == some (q.k : Int) &&
    decide (decode p q.argument = some (q.start.form,-(q.k : Int)))

def Change.valid (q : Change) (args : List String) (p : Pool) (a : Body) :=
  enabled args && q.operands p && q.receiver.permitted args p a && q.start.form.uniform q.k

theorem selected {q : Change} {args : List String} {p : Pool} {a : Body}
    (ok : q.valid args p a) :
    q.operands p ∧ q.receiver.permitted args p a ∧ ∀ n, q.start.form.same q.k n := by
  simp only [Change.valid,Bool.and_eq_true,ArrayIndex.uniform_iff] at ok
  exact ⟨ok.1.1.2,ok.1.2,ok.2.2⟩

def suggest (p : Pool) (a b : Body) (j : Nat) : Option (Nat × Change) := do
  let ⟨"putobject",0,[.word id]⟩ := (← b.code[j]?).label | none
  let (form,stop) ← decode p id
  guard (stop < 0)
  let k := (-stop).toNat
  let start ← Reads.startOf p a j false
  let base := (← a.code[start]?).label
  let calls := ((a.code.extract (start+1) j).map Op.label).toList
  let input ← match form with
    | .item => pure Start.item
    | .range x incl => pure (Start.range (← a.code[j]?).label x incl)
  let again := j + input.before.size
  let r : Reads.Receiver := ⟨Reads.input base (← a.code[again]?).label,calls⟩
  let m := again + 1 + calls.length
  return (start,⟨r,input,(← a.code[m]?).label,(← a.code[m+1]?).label,(← a.code[m+2]?).label,k,id,
    (← b.code[j+1]?).label⟩)

end Site.Offsets
