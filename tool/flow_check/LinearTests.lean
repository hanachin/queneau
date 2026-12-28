import GuardIBF

/-! Boundary cases that a compiler is unlikely to produce, including
    corrupted streams. These inputs are never loaded into MRI. -/
open Flow Linear

example : target 5 (2^64 - 7) = some 0 := by decide
example : target 5 (2^64 - 8) = none := by decide
example : target 0 (2^64) = none := by decide
example : target 0 (2^63) = none := by decide
example : target 0 (2^63 - 1) = some (2^63 + 1) := by decide
example : Machine.branch "branchnil" (.bool false) = false := by decide
example : Machine.branch "branchnil" .nil = true := by decide
example : Machine.branch "branchunless" (.bool false) = true := by decide
example : Machine.branch "branchif" (.integer 0) = true := by decide

private def frame : IBF.Frame :=
  ⟨#[], .empty, #[], .empty, #[], .empty, #[], #[], #[]⟩

private def body (size : Nat) (code : Array Nat) (count := 0) (calls : Array Nat := #[]) : IBF.Body :=
  ⟨frame, size, count, code, calls⟩

private def valid (b : IBF.Body) : Bool :=
  match graph b with
  | none => false
  | some g => wellFormed g

private def send := IBF.names.idxOf "opt_send_without_block"
private def leave := IBF.names.idxOf "leave"
private def jump := IBF.names.idxOf "jump"
private def call := #[send, 0, leave, 0]

private def literalSend := IBF.names.idxOf "send"
private def withBlock := body 4 #[literalSend,0,3,leave,0] 1 #[4,4,0,0]

#guard !valid withBlock
#guard (blockGraph withBlock).any wellFormed
-- send's call data is separate from its child operand. Leave the next
-- opcode and the next call intact, even when the send has keyword keys.
#guard match one ⟨[literalSend,32,3,7,0],[4,4,1,1,8,9,0,0,0],2⟩ with
  | some (i,t) => i.width == 3 && i.label == ⟨"send",32,[.call 4 4 1 [8],.word 3]⟩ &&
    t.code == [7,0] && t.calls == [9,0,0,0] && t.count == 1
  | none => false
#guard (one ⟨[literalSend,0,0],[4,4,0,0],1⟩).isNone
#guard (one ⟨[literalSend,0,3],[4,4,1,2,8],1⟩).isNone
#guard (one ⟨[literalSend,0,3],[4,4,0,0],0⟩).isNone

#guard valid (body 3 call 1 #[2, 16, 1, 1, 9])
#guard !valid (body 3 call 1 #[2, 16, 1, 2, 9]) -- missing keyword
#guard !valid (body 3 call 0 #[2, 16, 1, 1, 9]) -- count underflow
#guard !valid (body 3 call 2 #[2, 16, 1, 1, 9]) -- count overflow
#guard !valid (body 3 call 1 #[0]) -- reserved null call
#guard !valid (body 3 call 1 #[2, 16, 0, 0, 1]) -- trailing word
#guard !valid (body 4 call 1 #[2, 16, 1, 1, 9]) -- wrong body size
#guard !valid (body 1 #[leave, 0, 1]) -- trailing opcode
#guard !valid (body 1 #[leave, 0] 1 #[2, 16, 0, 0]) -- unused call
#guard valid (body 3 #[jump, 0, 0, leave, 0])
#guard valid (body 3 #[jump, 0, 2^64-2, leave, 0]) -- self-loop
#guard !valid (body 3 #[jump, 0, 2^64-1, leave, 0]) -- inside operand
#guard !valid (body 3 #[leave, 0, jump, 0, 0]) -- dead dangling edge
#guard !valid (body 1 #[IBF.names.idxOf "putnil", 0]) -- no successor

-- A pending interrupt on a taken branch must stop before the destination.
private def pending : Machine.Runtime Unit where
  interrupt := fun s => .error (.raised (.ref 17) s)
  primitive := fun _ _ _ => .error .invalid

private def interrupted (v : Machine.Value) : Bool :=
  let s : Machine.State Unit := ⟨[v], #[], .nil, ()⟩
  match Machine.advance #[] pending ⟨"branchunless", 0, []⟩ s with
  | (true, .stop (.raised (.ref 17) state)) => state.stack.isEmpty
  | _ => false

#guard interrupted .nil
#guard interrupted (.bool false)
#guard !interrupted (.integer 0)

-- The broad interrupt interface deliberately admits a countermodel:
-- on a successful jump it can replace a suspended operand with nil.
-- This is an executable test of the model, not a claim about MRI.
namespace SuspensionTests
open Machine

def source : Graph :=
  [(0,⟨⟨"putobject_INT2FIX_1_",0,[]⟩,[1]⟩),
   (1,⟨⟨"jump",0,[]⟩,[3]⟩),
   (3,⟨⟨"dup",0,[]⟩,[4]⟩),
   (4,⟨⟨"branchnil",0,[]⟩,[8,6]⟩),
   (6,⟨⟨"opt_send_without_block",0,[.call 1 16 0 []]⟩,[8]⟩),
   (8,⟨⟨"leave",0,[]⟩,[]⟩)]

def target : Graph :=
  [(0,⟨⟨"putobject_INT2FIX_1_",0,[]⟩,[1]⟩),
   (1,⟨⟨"jump",0,[]⟩,[3]⟩),
   (3,⟨⟨"opt_send_without_block",0,[.call 1 16 0 []]⟩,[5]⟩),
   (5,⟨⟨"leave",0,[]⟩,[]⟩)]

def mutating : Runtime Nat where
  interrupt := fun s => .ok {s with stack := s.stack.map fun _ => .nil, locals := #[.nil]}
  primitive := fun _ _ s => .ok {s with stack := [.bool true], world := s.world + 1}

def result : Log Nat → Option (Value × Nat × Array Value)
  | .emit _ t => result t
  | .stop (.returned v s) => some (v,s.world,s.locals)
  | _ => none

def observe (g : Graph) (rt : Runtime Nat) :=
  result (Flow.run g (step #[] rt) 20 (some 0) ⟨[],#[.integer 1],.nil,0⟩)

#guard (GuardFlow.walk #[] source target 32 128 {} 0 0).isNone
#guard (GuardFlow.inspect true #[] source target 32 128 {} 0 0 none).isSome
#guard observe source mutating == some (.nil,0,#[.nil])
#guard observe target mutating == some (.bool true,1,#[.nil])
#guard observe source (Facts.protect mutating) == some (.bool true,1,#[.nil])
#guard observe target (Facts.protect mutating) == some (.bool true,1,#[.nil])

end SuspensionTests
