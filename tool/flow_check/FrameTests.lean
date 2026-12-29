import FrameEntry

/-! Pair an optional entry and a handler with both kinds of edits.
    Check mutated bodies and stale plans without running them on MRI. -/
namespace FrameTests
open Site Site.Exec Site.Exec.Frames Flow

private def args (pc : Nat) : ByteArray := ⟨#[0,0,0,0,0,0,0,0,pc.toUInt8,0,0,0,0,0,0,0]⟩

private def frame (pc stop depth : Nat) : IBF.Frame :=
  ⟨(Array.replicate 20 0).setIfInBounds 19 depth,args pc,#[],.empty,
    #[0,1],.empty,#[2,5,0,stop,stop,0],#[],#[]⟩

private def create (dest : Nat) : Op := ⟨⟨"opt_new",0,[.call 1 16 0 []]⟩,0,some dest⟩
private def takeOne := word "getlocal_WC_0" 4
private def before : Body :=
  ⟨#[],frame 9 12 2,#[create 9,⟨plain "putnil",3,none⟩,
    ⟨takeOne,4,none⟩,⟨plain "swap",6,none⟩,⟨store 0,7,none⟩,
    ⟨store 1,9,none⟩,⟨plain "putnil",11,none⟩,Terminal.op 12 16,
    ⟨plain "putnil",13,none⟩,Terminal.op 14 16],15⟩

private def after : Body :=
  ⟨#[],frame 8 11 1,#[create 8,⟨plain "putnil",3,none⟩,
    ⟨store 0,4,none⟩,⟨takeOne,6,none⟩,⟨store 1,8,none⟩,
    ⟨plain "putnil",10,none⟩,Terminal.op 11 16],12⟩

private def pool := #[symbol "a",symbol "b"]
private def okBody (p : Pool) (a b : Body) :=
  accept (rawImage p #[a]) (rawImage p #[b])
private def plan := proposal before after
private def checks (l r : Body) := Frames.validate pool l r plan
private def change (b : Body) (i : Nat) (op : Op) := {b with code := b.code.setIfInBounds i op}
private def handler (i v : Nat) :=
  {before with frame := {before.frame with handlers := before.frame.handlers.setIfInBounds i v}}

#guard okBody pool before after
#guard okBody pool after before
#guard checks before after
#guard !Frames.validate pool before after plan.tail
#guard !Frames.validate pool before after (plan ++ plan)
#guard !Frames.validate pool before after (plan.map fun t => {t with u := t.u+1})
#guard !Frames.validate pool before after (plan.map fun t => {t with v := t.v-1})
#guard !Frames.validate pool before after (plan.map fun t => {t with change := .same})
#guard !checks (change before 0 (create 4)) after
#guard !checks (change before 0 (create 6)) after
#guard !checks (change before 0 (create 13)) after
#guard !checks before (change after 0 (create 6))
#guard !checks before (change after 0 ⟨⟨"opt_case_dispatch",0,[.word 1]⟩,0,some 8⟩)
#guard !checks before (change after 3 ⟨word "getlocal_WC_1" 4,6,none⟩)
#guard !checks before (change after 2 ⟨store 1,4,none⟩)
#guard !checks (change before 3 ⟨plain "swap" 16,6,none⟩) after
#guard !checks (change before 8 ⟨plain "putself",13,none⟩) after
#guard !checks (change before 9 (Terminal.op 14 0)) after
#guard !checks before (change after 6 (Terminal.op 11 0))
#guard !checks (handler 0 1) after
#guard !checks (handler 1 3) after
#guard !checks (handler 2 7) after
#guard !checks (handler 3 6) after
#guard !checks (handler 4 7) after
#guard !checks (handler 4 13) after
#guard !checks (handler 5 1) after
#guard !checks {before with frame := {before.frame with optional := args 7}} after
#guard !checks before {after with frame := {after.frame with optional := args 6}}
#guard !checks {before with frame := frame 9 12 3} after
#guard !checks {before with frame := {before.frame with locals := #[1,0]}} after

-- Both bodies could have been changed after search.
private def replaceLoad (l : Label) :=
  okBody pool (change before 2 ⟨l,4,none⟩) (change after 3 ⟨l,6,none⟩)
#guard !replaceLoad (word "getlocal_WC_0" 2)
#guard !replaceLoad (word "getlocal_WC_0" 3)
#guard !replaceLoad (word "getlocal_WC_0" 5)
#guard !replaceLoad (word "getlocal_WC_0" 4 8)
#guard !replaceLoad (word "putobject" 2)
#guard !replaceLoad ⟨"opt_send_without_block",0,[.call 1 16 0 []]⟩
#guard !replaceLoad (word "getblockparam" 4)
#guard !okBody pool (change before 4 ⟨store 2,7,none⟩) (change after 2 ⟨store 2,4,none⟩)

-- A trailing null slot emitted by MRI is still part of the raw table.
private def raw (calls : Array Nat) : IBF.Body :=
  ⟨frame 0 0 1,1,1,#[IBF.names.findIdx (· == "leave"),16],calls⟩
#guard (decodeBody true #[0,1] (raw #[0])).isSome
#guard (decodeBody false #[0,1] (raw #[0])).isNone
#guard (decodeBody true #[0,1] (raw #[1])).isNone
#guard (decodeBody true #[0,1] (raw #[0,0])).isNone
#guard !compatible (raw #[0]) (raw #[1])
#guard !compatible (raw #[0]) {raw #[0] with count := 2}

-- Two instances of EP[-3], one in a block and one in the method that
-- created it. The next write to EP[-4] belongs to the parent.
private def fullPool := pool ++ #[symbol "target",symbol "source"]
private def parent : Body :=
  let f := frame 0 0 1
  let info := (f.metadata.setIfInBounds 0 1).setIfInBounds 12 1
  let send : Op := ⟨⟨"send",0,[.call 1 4 0 [],.word 2]⟩,0,none⟩
  ⟨#[],{f with metadata := info,locals := #[2,3],handlers := #[]},#[send,Terminal.op 3 16],4⟩

private def link (b : Body) : Body :=
  let info := ((b.frame.metadata.setIfInBounds 0 2).setIfInBounds 11 1).setIfInBounds 12 1
  {b with outer := #[2,3],frame := {b.frame with metadata := info,captures := #[(2,20),(3,0)]}}

private def get := word "getlocal_WC_1" 3
private def set := word "setlocal_WC_1" 4
private def left := link (change (change before 2 ⟨get,4,none⟩) 5 ⟨set,9,none⟩)
private def right := link (change (change after 3 ⟨get,6,none⟩) 4 ⟨set,8,none⟩)
private def files (p l r : Body) :=
  accept (rawImage fullPool #[p,l]) (rawImage fullPool #[p,r])
private def changing (edit : IBF.Frame → IBF.Frame) :=
  files parent {left with frame := edit left.frame} {right with frame := edit right.frame}
private def wrong (i value : Nat) :=
  changing fun f => {f with metadata := f.metadata.setIfInBounds i value}
private def anotherStore (l : Label) :=
  files parent (change left 5 ⟨l,9,none⟩) (change right 4 ⟨l,8,none⟩)

#guard files parent left right
#guard files parent right left
#guard anotherStore (store 1)
#guard changing (fun f => {f with captures := #[(2,20),(3,20)]})
#guard !changing (fun f => {f with captures := #[(2,0),(3,0)]})
#guard !changing (fun f => {f with captures := #[(2,20)]})
#guard !changing (fun f => {f with captures := #[(2,20),(3,0),(3,20)]})
#guard !wrong 0 4
#guard !wrong 11 0
#guard !wrong 11 2
#guard !wrong 12 2
#guard !files {parent with code := #[]} left right
#guard !files {parent with code := parent.code ++ parent.code} left right
#guard !files {parent with frame := {parent.frame with locals := #[3,2]}} left right
private def wrongKind := {parent.frame with metadata := parent.frame.metadata.setIfInBounds 0 2}
#guard !files {parent with frame := wrongKind} left right
#guard !files parent left (change right 4 ⟨store 1,8,none⟩)
#guard !anotherStore (word "setlocal_WC_1" 3)
#guard !anotherStore (word "setlocal_WC_1" 5)
#guard !anotherStore (word "setlocal_WC_1" 4 8)
#guard !anotherStore (word "setlocal_WC_0" 5)
#guard !anotherStore (word "getlocal_WC_0" 3)

-- The first two pairs have identical text. Only the branch decides
-- which putnil is live. This is the shape of Resolv::DNS::Config#single?.
private def choose (pc : Nat) : Op := ⟨plain "branchunless",2,some pc⟩
private def choice (long : Bool) : Body :=
  let f := {frame 0 0 1 with handlers := #[], optional := .empty}
  let start := #[Op.mk takeOne 0 none,choose (if long then 9 else 7),
    ⟨word "getlocal_WC_0" 3,4,none⟩,Terminal.op 6 16,⟨plain "putnil",7,none⟩,Terminal.op 8 16]
  let rest := #[Op.mk (plain "putnil") 9 none,Terminal.op 10 16,⟨plain "putnil",11,none⟩,Terminal.op 12 16]
  ⟨#[],f,if long then start ++ rest else start,if long then 13 else 9⟩

private def many := choice true
private def few := choice false
#guard okBody pool many few
#guard okBody pool few many
#guard (points (proposal many few)).map (fun p => (p.x,p.y)) =
  [(0,0),(2,2),(4,4),(6,6),(9,7),(10,8),(13,9)]
#guard !okBody pool many (change few 1 (choose 8))
#guard !okBody pool many (change few 1 (choose 4))
#guard !okBody pool (change many 4 ⟨plain "putself",7,none⟩) few
#guard !okBody pool (change many 6 ⟨plain "putself",9,none⟩) few

-- Reuse the parent/child fixture above, including an optional entry,
-- a handler, both opt_new edges and a return after the local shift.
-- Only the third body has a declaration. No real Ruby runs here.
namespace Mix

private def terms := ["numeric-predicates","number:n"]
private def ids := atoms.push (symbol "n")
private def parameters : IBF.Frame :=
  {frame 0 0 2 with locals := #[atoms.size],handlers := #[],optional := .empty}
private def number : Body :=
  ⟨#[],parameters,#[⟨word "getlocal_WC_0" 3,0,none⟩,⟨plain "putobject_INT2FIX_0_",2,none⟩,
    ⟨send "==" 1,3,none⟩,Terminal.op 6 16],7⟩
private def predicate : Body :=
  ⟨#[],parameters,#[⟨word "getlocal_WC_0" 3,0,none⟩,⟨send "zero?" 0,2,none⟩,
    Terminal.op 5 16],6⟩
private def first := rawImage ids #[parent,left,number]
private def last := rawImage ids #[parent,right,predicate]
private def check (l r : Body) (p := parent) :=
  Mixed.accept terms (rawImage ids #[p,l,number]) (rawImage ids #[p,r,predicate])

#guard Mixed.accept terms first last
#guard Mixed.accept terms (rawImage ids #[parent,right,number]) (rawImage ids #[parent,left,predicate])
#guard !Mixed.plainImage first
#guard !Mixed.accept [] first last
#guard !Mixed.accept ["numeric-predicates"] first last
#guard !Mixed.accept ["numeric-predicates","number:m"] first last
#guard !Mixed.accept terms first (rawImage ids #[parent,right,number])
#guard !Mixed.accept terms first (rawImage ids #[parent,left,predicate])
#guard !Mixed.accept terms first (rawImage ids #[parent,predicate,right])
#guard !Mixed.accept terms first {last with pool := ids.push (symbol "m")}
#guard !Mixed.accept terms first (rawImage ids #[parent,right,predicate,number])
#guard !check (change left 0 (create 6)) right
#guard !check left (change right 0 (create 6))
#guard !check {left with frame := {left.frame with optional := args 6}} right
#guard !check left {right with frame := {right.frame with optional := args 6}}
#guard !check {left with frame := {left.frame with handlers := #[2,5,0,7,12,0]}} right
#guard !check left {right with frame := {right.frame with handlers := #[2,5,0,11,6,0]}}
#guard !check left (change right 3 ⟨takeOne,6,none⟩)
#guard !check left (change right 3 ⟨word "getlocal_WC_1" 4,6,none⟩)
#guard !check left (change right 2 ⟨store 1,4,none⟩)
#guard !check left (change right 4 ⟨store 1,8,none⟩)
#guard !check (change left 3 ⟨plain "swap" 16,6,none⟩) right
#guard !check (change left 5 ⟨get,9,none⟩) (change right 4 ⟨get,8,none⟩)
-- The same second store on both sides is observable but allowed.
#guard check (change left 5 ⟨store 0,9,none⟩) (change right 4 ⟨store 0,8,none⟩)
#guard !check (change left 5 ⟨store 0,9,none⟩) right
#guard !check left right {parent with frame := {parent.frame with locals := #[3,2]}}
#guard !check left right {parent with code := parent.code ++ parent.code}
#guard !check left right {parent with code := #[]}
#guard !check {left with frame := {left.frame with captures := #[(2,0),(3,0)]}}
    {right with frame := {right.frame with captures := #[(2,0),(3,0)]}}
#guard !check {left with frame := {left.frame with captures := #[(2,20)]}}
    {right with frame := {right.frame with captures := #[(2,20)]}}
#guard !check {left with frame := {left.frame with metadata := left.frame.metadata.setIfInBounds 11 2}}
    {right with frame := {right.frame with metadata := right.frame.metadata.setIfInBounds 11 2}}

end Mix
end FrameTests
