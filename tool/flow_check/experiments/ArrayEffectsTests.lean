import experiments.ArrayEffects

open Flow Flow.Machine ArrayEffects Observation

#print axioms ArrayEffects.conditional

-- A model with an actual implementation of all three operations. Zero
-- satisfies all contracts. One changes nothing but an external read count.
private def model (items : Array Value) (delta : Nat) : Runtime Nat where
  interrupt := fun s => .ok s
  primitive := fun _ l s =>
    match l.opcode, s.stack with
    | "opt_length", _ :: xs =>
      .ok {s with stack := .integer items.size :: xs, world := s.world + delta}
    | "opt_minus", .integer n :: .integer m :: xs =>
      .ok {s with stack := .integer (m-n) :: xs}
    | "opt_aref", .integer i :: _ :: xs =>
      .ok {s with stack := entry items i :: xs}
    | _, _ => .error .invalid

example (a : Array Value) (p q : Pool) (s : State Nat) :
    Contracts .length p q (model a 0) s a :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private def start : State Nat := ⟨[], #[], .ref 10, 0⟩
private def rightPool : Pool :=
  #[⟨241,#[4],.empty⟩, ⟨245,#[18446744073709551615],.empty⟩]
private def counter := model #[.integer 42] 1

-- The two results compare equal, but the final worlds are 1 and 0.
example : observe (Flow.run (before .length) (step #[] counter) 7 (some 0) start) =
    .emit [.integer 42] (.stop (.returned (.integer 42) {start with world := 1})) := by rfl

example : observe (Flow.run after (step rightPool counter) 7 (some 0) start) =
    .emit [.integer 42] (.stop (.returned (.integer 42) start)) := by rfl
