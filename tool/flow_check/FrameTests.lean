import FrameFile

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

end FrameTests
