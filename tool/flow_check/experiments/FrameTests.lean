import experiments.FrameVisits
import experiments.FrameLaw
import experiments.MessageVM

#print axioms MessageVM.certified
#print axioms MessageVM.protocol
#print axioms MessageVM.registry

#print axioms FactoryVM.certified
#print axioms FactoryVM.registry

#print axioms FrameCheck.facts
#print axioms FrameCheck.certified
#print axioms FrameCheck.arithmetic
#print axioms FrameCheck.dispatch_target
#print axioms FrameCheck.routed_binary
#print axioms FrameCheck.environment
#print axioms FrameCheck.operations
#print axioms FrameCheck.private_slot
#guard FrameCheck.names Site.atoms
#guard !FrameCheck.names (Site.atoms.setIfInBounds 6 (Site.symbol "positive?"))

#print axioms FrameVisits.conditions
#print axioms FrameVisits.agreement
#print axioms FrameVisits.binary

open Site.Exec Site.Exec.Stack
open Flow.Machine

-- Even identical failures and an exhausted traversal are not evidence
-- for a valid run of an image with no such frame.
private def vm : Runtime Unit := ⟨fun _ _ _ => .error .invalid,fun s => .ok s⟩
private def host : Host Unit := ⟨fun _ => vm,fun _ _ _ => .error,fun _ v _ => v,
  fun _ v s => .ok (.raised v s),fun _ _ _ _ => (),fun _ _ _ s _ => (s.locals,()),{}⟩
private def s : State Unit := ⟨[],#[],.nil,()⟩
private def bad := FrameVisits.check [] {pool := #[], bodies := #[]} (fun _ => []) host

#guard !bad 0 (start 0 0 s)
#guard !bad 40 (start 0 0 s)
#guard !bad 40 ⟨0,[],⟨.done .invalid,[]⟩⟩
#guard bad 0 ⟨0,[],⟨.done (.returned .nil s),[]⟩⟩
#guard bad 0 ⟨0,[],⟨.done (.raised (.ref 1) s),[]⟩⟩

-- One leading parameter and one optional followed by one non-parameter
-- local. Cases distinguish source order, caller stack and EP ordering.
private def sig := (#[1,3,2,1,1,0,0],3)
#guard bindPositional sig [.integer 4] == some (0,#[.nil,.nil,.integer 4])
#guard bindPositional sig [.integer 4,.integer 9] == some (1,#[.nil,.integer 9,.integer 4])
#guard bindPositional (#[1,4099,2,1,1,0,0],3) [.integer 4] == bindPositional sig [.integer 4]
#guard (bindPositional (#[1,4163,2,1,1,0,0],3) [.integer 4]).isNone
#guard (bindPositional (#[1,4115,2,1,1,0,0],3) [.integer 4]).isNone
#guard (bindPositional sig []).isNone
#guard (bindPositional sig [.nil,.nil,.nil]).isNone
#guard (bindPositional (sig.1,1) [.nil]).isNone
#guard (bindPositional (#[1,7,2,1,1,0,0],3) [.nil]).isNone

private def router : Router Unit where
  selected := fun _ _ _ => true
  lookup := fun _ _ _ v _ => if v == .ref 33 then some 2 else none

private def call (xs : List Value) (argc := 2) (flags := 16) (block := 0) :=
  prepare router #[] (fun _ => sig) 1 ⟨"send",0,[.call 6 flags argc [],.word block]⟩ {s with stack := xs}

private def operands : List Value := [.integer 9,.integer 4,.ref 33,.bool true]
#guard (call operands).any fun q =>
  q.target == 2 && q.ordinal == 1 && q.callee.self == .ref 33 &&
    q.callee.locals == #[.nil,.integer 9,.integer 4] && q.callee.stack.isEmpty &&
    q.caller.stack == [.bool true] && q.event == .call 1 2 6 (.ref 33) [.integer 4,.integer 9]
#guard (call operands 2 20 1).isNone -- a block
#guard (call operands 2 32).isNone -- keywords
#guard (call operands 2 28).isNone -- vcall with arguments
#guard (call operands 4).isNone
#guard (call [.integer 9,.integer 4,.ref 6]).isNone -- wrong receiver

-- One leading, one optional and a named rest parameter. Retain the
-- unused local and the allocation effect, even for no excess arguments.
private def variadic := (#[1,7,3,1,1,0,0],4)
private def allocator : Router (List Value) where
  array := fun rest _ => some (201,rest)

#guard bindMethod allocator variadic [.integer 2] [.nil] ==
  some (0,#[.nil,.ref 201,.nil,.integer 2],[])
#guard bindMethod allocator variadic [.integer 2,.integer 4,.integer 6,.integer 8] [] ==
  some (1,#[.nil,.ref 201,.integer 4,.integer 2],[.integer 6,.integer 8])
#guard (bindMethod router variadic [.integer 3] ()).isNone
#guard bindMethod allocator (#[1,4101,2,1,0,0,0],8) [.integer 5] [] ==
  bindMethod allocator (#[1,5,2,1,0,0,0],8) [.integer 5] []
#guard (bindMethod allocator (#[1,4165,2,1,0,0,0],8) [.integer 5] []).isNone
#guard (bindMethod allocator variadic [] []).isNone
#guard (bindMethod allocator (#[1,15,4,1,1,1,0],4) [.nil,.nil] []).isNone
#guard (bindMethod allocator (#[1,7,3,1,1,0,0],2) [.nil] []).isNone
