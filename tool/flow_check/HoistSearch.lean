import DecisionSearch
import HoistCheck

/-! Proposal only. The certificate is replayed from both actual
    instruction streams. Thread a shared budget through the two arms
    so repeated targets cannot cause an exponential search. -/
namespace Site.Exec.Hoist
open Flow Jumps

private def kind : Label → Option Predicate.Jump
  | ⟨"branchif",0,[]⟩ => some .ifTrue
  | ⟨"branchunless",0,[]⟩ => some .ifFalse
  | ⟨"branchnil",0,[]⟩ => some .ifNil
  | _ => none

private def scan (a b : Body) (q : Read) :
    Nat → Nat → Nat → Nat → Bool → Option (Tree × Nat)
  | 0,_,_,_,_ => none
  | fuel+1,i,j,h,split => do
    let x ← a.code[i]?
    let y ← b.code[j]?
    if split && h == 0 && Reads.matchesAt a i (q.after true) && Reads.matchesAt b j (q.after false) then
      return (.stop x.pc y.pc,1)
    if let some test := kind x.label then
      guard (h > 0 && x.label == y.label)
      let dst ← x.dest
      let dst' ← y.dest
      guard (x.pc + 2 < dst && y.pc + 2 < dst')
      let (fall,n) ← scan a b q fuel (i+1) (j+1) (h-1) true
      let (taken,m) ← scan a b q (fuel-n) (a.code.findIdx (·.pc == dst)) (b.code.findIdx (·.pc == dst')) (h-1) true
      return (.split x.pc y.pc test fall taken,n+m+1)
    guard (x.dest.isNone && y.dest.isNone && twin x.label y.label)
    let depth ← height x.label h
    let (more,n) ← scan a b q fuel (i+1) (j+1) depth split
    return (.step x.pc y.pc x.label y.label more,n+1)
termination_by budget _ _ _ _ => budget
decreasing_by all_goals omega

private def item (a : Body) (i : Nat) (op : Label) : Option Item :=
  match op with
  | ⟨"putnil",_,[]⟩ => some .nil
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ => some .zero
  | ⟨"putobject_INT2FIX_1_",_,[]⟩ => some .one
  | ⟨"putobject",_,[.word n]⟩ => some (.literal n)
  | ⟨"putself",_,[]⟩ =>
    match a.code[i+1]? with
    | some send => if send.label.opcode == "send" then some (.getter send.label) else some .receiver
    | none => some .receiver
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => some (.slot n)
  | l => if ["getinstancevariable","getclassvariable","getglobal","opt_getconstant_path"].contains l.opcode
         then some (.field {l with event := 0}) else none

-- Prefixes compete with ordinary alignment. Try each possible
-- boundary with at most 16 independent words saved at a time.
private def attempt (d : Policy) (a b : Body) (x : Op) (i : Nat) (y : Op) (j : Nat)
    (left : Bool) : Option (Point × Relation) := do
  let early := if left then a else b
  let mut atPC := if left then i else j
  let event := (if left then x else y).label.event
  let mut rev := []
  for _ in [:16] do
    let op ← early.code[atPC]?
    let word ← item early atPC op.label
    let needed ← word.required d.pool early
    guard (needed.all d.args.contains)
    rev := word :: rev
    atPC := atPC + (word.code op.label.event).length
    let ix := if left then atPC else i
    let iy := if left then j else atPC
    unless twin (← a.code[ix]?).label (← b.code[iy]?).label do continue
    let q : Read := ⟨⟨rev.reverse⟩,left,event⟩
    let some (tree,_) := scan a b q 512 ix iy 0 false | continue
    guard (aligned q tree && !(tree.polls true).isEmpty)
    return (⟨x.pc,y.pc,.hoist ⟨q,tree⟩⟩,tree.exits q)
  none

def offer (d : Policy) (a b : Body) : Suggest := fun x i y j =>
  (attempt d a b x i y j false).orElse fun _ => attempt d a b x i y j true

end Site.Exec.Hoist
