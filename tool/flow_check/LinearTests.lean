import Machine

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
