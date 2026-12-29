import ScopedPolls
import FrameEntry

/-! These synthetic images never go to MRI. Challenge an accepted
    relocation with extra entries, changed handlers and stale PCs. -/
namespace ComposedTests
open Flow Site Site.Exec Site.Exec.Stack.Composed

private def pool := atoms.push (symbol "n")
private def terms := ["numeric-predicates","number:n"]
private def frame (parent : Nat) : IBF.Frame :=
  ⟨((Array.replicate 20 0).setIfInBounds 19 2).setIfInBounds 11 parent,
    .empty,#[],.empty,#[atoms.size],.empty,#[],#[],#[]⟩

private def number : Body :=
  ⟨#[],frame 0,#[⟨word "getlocal_WC_0" 3,0,none⟩,⟨plain "putobject_INT2FIX_0_",2,none⟩,
    ⟨send "==" 1,3,none⟩,Terminal.op 6 16],7⟩
private def test : Body :=
  ⟨#[],frame 0,#[⟨word "getlocal_WC_0" 3,0,none⟩,⟨send "zero?" 0,2,none⟩,Terminal.op 5 16],6⟩

private def option (i : Nat) : ByteArray :=
  ⟨#[0,0,0,0,0,0,0,0,i.toUInt8,0,0,0,0,0,0,0]⟩
private def ending (stop : Nat) : IBF.Frame :=
  {frame 1 with optional := option 4, handlers := #[3,3,0,stop,stop,0]}
private def long : Body :=
  ⟨#[atoms.size],ending 7,#[⟨plain "putnil",0,none⟩,⟨plain "branchif",1,some 4⟩,
    ⟨plain "putself",3,none⟩,Terminal.op 4 16,⟨plain "putnil",5,none⟩,Terminal.op 6 16],7⟩
private def short : Body :=
  ⟨#[atoms.size],ending 5,#[⟨plain "putnil",0,none⟩,⟨plain "branchif",1,some 4⟩,
    ⟨plain "putself",3,none⟩,Terminal.op 4 16],5⟩
private def child : Body :=
  ⟨#[atoms.size],frame 2,#[⟨plain "putnil",0,none⟩,Terminal.op 1 16],2⟩
private def image (a b : Body) := rawImage pool #[a,b,child]
private def before := image number long
private def after := image test short
private def w := maps terms before after 1

#guard accept terms before after
#guard accept terms (image number short) (image test long)
#guard !accept ["numeric-predicates"] before after
#guard !accept ["number:n"] before after
#guard !accept terms before (image number short)
#guard !accept terms before (image test long)
#guard !accept terms before {after with pool := pool.push (symbol "extra")}
#guard !accept terms before (rawImage pool #[test,short])
#guard !accept terms before (rawImage pool #[test,short,{child with code := #[]}])
#guard !accept terms before (rawImage pool #[short,test,child])
#guard !accept terms before (image test {short with frame := {short.frame with metadata := (frame 0).metadata}})
#guard !accept terms before (image test {short with outer := #[]})

#guard link w 4 4 && link w 7 5 && !link w 5 5
#guard (Stack.obligations (maps terms before after) 1).isEmpty
#guard (Stack.obligations (maps terms before after) 0).length == 1
#guard !orderedFrom 0 0 (w ++ w)
#guard !orderedFrom 0 0 [⟨0,0,.same⟩,⟨0,1,.same⟩]
#guard !orderedFrom 0 0 [⟨0,0,.same⟩,⟨1,0,.same⟩]
#guard !tailsOK pool long short (⟨5,5,.same⟩ :: w)
#guard !tailsOK pool long short (w.filter (·.x != 7))

-- One changed body, two edits. The numeric call ends exactly at the
-- retained leave on both sides. Neither edit needs a dummy sibling.
private def adjacent := {number with
  code := number.code ++ #[Op.mk (plain "putnil") 7 none,Terminal.op 8 16], size := 9}
private def first := rawImage pool #[adjacent]
private def last := rawImage pool #[test]
#guard accept terms first last
#guard !accept terms first (rawImage pool #[number])
#guard !accept terms (rawImage pool #[number]) last
#guard !accept ["numeric-predicates"] first last
#guard !accept terms {first with bodies := #[{adjacent with frame := {adjacent.frame with optional := option 7}}]} last

private def endOfCall (u v : Nat) : Point :=
  ⟨2,2,.law 0 (.number #[] .zero) u v⟩
private def atReturn : Frames.Span := ⟨6,5,9,6,.tail true 16⟩
#guard apart atReturn (endOfCall 6 5)
#guard !apart atReturn (endOfCall 7 5)
#guard !apart atReturn (endOfCall 6 6)
#guard !apart atReturn (endOfCall 2 5)
#guard !apart atReturn (endOfCall 6 1)

private def edit (pc : Nat) (op : Op) := {long with code := long.code.map fun (old : Op) =>
  if old.pc == pc then op else old}
private def withFrame (f : IBF.Frame) := {long with frame := f}
private def reject (b : Body) := !accept terms (image number b) after

#guard reject (edit 1 ⟨plain "branchif",1,some 5⟩)
#guard reject (edit 1 ⟨plain "branchif",1,some 6⟩)
#guard reject (edit 3 ⟨plain "putnil",3,none⟩)
#guard reject (edit 3 ⟨plain "putself" 1,3,none⟩)
#guard reject (edit 4 (Terminal.op 4 0))
#guard reject (edit 5 ⟨plain "putself",5,none⟩)
#guard reject (edit 5 ⟨plain "putnil" 1,5,none⟩)
#guard reject (edit 6 (Terminal.op 6 0))
#guard reject (withFrame {long.frame with optional := option 5})
#guard reject (withFrame {long.frame with handlers := #[3,3,0,5,7,0]})
#guard reject (withFrame {long.frame with handlers := #[3,3,0,7,6,0]})
#guard reject (withFrame {long.frame with handlers := #[3,3,0,7,7,1]})
#guard reject (withFrame {long.frame with handlers := #[3,5,0,7,7,0]})
#guard reject (withFrame {long.frame with handlers := #[1,3,0,7,7,0]})

-- Hints may neither move a projected test nor add or remove an
-- interrupt premise on an already projected test.
open Site.Exec.Stack.ScopedPolls (exactSide)

#guard exactSide long [] [] [] []
#guard exactSide long [1] [] [1] []
#guard exactSide long [1] [1] [1] [1]
#guard !exactSide long [1] [] [] []
#guard !exactSide long [1] [] [3] []
#guard !exactSide long [1] [1] [1] []
#guard !exactSide long [1] [] [1] [1]
#guard !exactSide long [1] [4] [1] [4]
#guard !exactSide long [3] [] [3] []
#guard !exactSide long [7] [] [7] []
#guard !exactSide (edit 1 ⟨plain "branchif",1,some 1⟩) [1] [] [1] []

-- Frames.execute keeps local operations in the current frame. The
-- general Stack.Host may route even a swap to an invalid call. Simply
-- copying the frame theorem into Composed would lose this distinction.
-- This is a counterexample about the models, not an MRI dispatch.
open Flow.Machine

private def parallel : Body :=
  ⟨#[],frame 0,#[⟨plain "putself",0,none⟩,⟨plain "putnil",1,none⟩,
    ⟨plain "swap",2,none⟩,⟨Frames.store 0,3,none⟩,Terminal.op 5 16],6⟩
private def sequential : Body :=
  ⟨#[],frame 0,#[⟨plain "putself",0,none⟩,⟨Frames.store 0,1,none⟩,
    ⟨plain "putnil",3,none⟩,Terminal.op 4 16],5⟩
private def host (route : Bool) : Stack.Host Unit :=
  ⟨fun _ => ⟨fun _ _ _ => .error .invalid, fun s => .ok s⟩,
    fun _ _ _ => .error,fun _ v _ => v,fun _ v s => .ok (.raised v s),
    fun _ _ _ _ => (),fun _ _ _ s _ => (s.locals,()),
    {selected := fun _ _ op => route && op.opcode == "swap"}⟩

private def result (route : Bool) (b : Body) :=
  let s : State Unit := ⟨[],#[.nil],.integer 1,()⟩
  let out := Stack.run (rawImage pool #[b]) (host route) 12 (Stack.start 0 0 s)
  match out.top.place with
  | .done (.returned v t) => decide (v = Value.nil ∧ t.locals = #[Value.integer 1])
  | _ => false

#guard Frames.accept (rawImage pool #[parallel]) (rawImage pool #[sequential])
#guard result false parallel && result false sequential
#guard !result true parallel && result true sequential
#guard !accept terms (image number parallel) (image test sequential)

-- Keep the distinguishing router above. Applying it to this same
-- source through the frame engine cannot route swap or skip the store.
private def engine : Frames.Engine Unit :=
  ⟨host true,fun _ _ => #[],fun _ _ _ _ => (false,.stop .invalid)⟩

private def localResult (b : Body) :=
  let s : State Unit := ⟨[],#[.nil],.integer 1,()⟩
  let a := rawImage pool #[b,number]
  let out := walk (Frames.advance a engine) 12 (Frames.entry 0 0 s)
  match out.1.top.place with
  | .done (.returned v t) => decide (v = Value.nil ∧ t.locals = #[Value.integer 1]) && out.2.isEmpty
  | _ => false

private def l := rawImage pool #[parallel,number]
private def r := rawImage pool #[sequential,test]
private def plans := Frames.Mixed.maps terms l r

#guard Frames.Mixed.accept terms l r
#guard Frames.Mixed.plainImage l
#guard localResult parallel && localResult sequential
#guard (Frames.Mixed.stackHost engine).router.allow pool 0 (plain "swap")
#guard (Stack.obligations plans 0).isEmpty
#guard (Stack.obligations plans 1).length == 1
#guard (List.range 6).all (fun pc => !Frames.Trace.mask plans true 0 pc)
#guard (List.range 5).all (fun pc => !Frames.Trace.mask plans false 0 pc)
#guard ((List.range 7).filter (Frames.Trace.mask plans true 1)) == [2,3,4,5]
#guard ((List.range 6).filter (Frames.Trace.mask plans false 1)) == [2,3,4]
#guard !(Frames.Trace.plainPath [plain "opt_new"])
#guard !(Frames.localOp (plain "swap" 16))
#guard !(Frames.localOp (word "setlocal_WC_1" 3))

end ComposedTests
