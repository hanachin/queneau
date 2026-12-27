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

private def keys (a : Body) (i : Nat) (op : Label) : List Source :=
  match op with
  | ⟨"putself",_,[]⟩ =>
    match a.code[i+1]? with
    | some send => [.getter send.label,.receiver]
    | none => [.receiver]
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => [.slot n]
  | l => if ["getinstancevariable","getclassvariable","getglobal","opt_getconstant_path"].contains l.opcode
         then [.field {l with event := 0}] else []

def offer (d : Policy) (a b : Body) : Suggest := fun x i y j => do
  [false,true].findSome? fun left => do
    let op := if left then x.label else y.label
    let sources := if left then keys a i op else keys b j op
    sources.findSome? fun key => do
      let q : Read := ⟨key,left,op.event⟩
      let ix := i + (q.before true).length
      let iy := j + (q.before false).length
      guard (twin (← a.code[ix]?).label (← b.code[iy]?).label)
      guard (key.legal d.args d.pool a b)
      let (tree,_) ← scan a b q 512 ix iy 0 false
      guard (aligned q tree && !(tree.polls true).isEmpty)
      return (⟨x.pc,y.pc,.hoist ⟨q,tree⟩⟩,tree.exits q)

end Site.Exec.Hoist
