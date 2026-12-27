import experiments.StringEffects

open Flow Flow.Machine StringEffects

#print axioms StringEffects.conditional
#print axioms StringEffects.checked
#print axioms StringEffects.reuse_iff
#print axioms StringEffects.observations
#print axioms StringEffects.different
#print axioms StringEffects.string_coercion

private def text : IBF.Literal := ⟨69, #[1,1], "a".toUTF8⟩
private def start : Frame Nat := ⟨[], #[], .nil, {external := 0}⟩
private def base : Context Nat where
  resolve := fun _ _ => .stringToS
  poll := Except.ok

example : (push .frozen text start).stack = [.ref 1] := rfl
example : (push .chilled text start).world.copies 2 = some (text,.chilled) := rfl
example : (push .mutable text (push .mutable text start)).stack = [.ref 3,.ref 2] := rfl

-- A method can preserve the receiver and still have a visible effect.
private def counting : Context Nat :=
  {base with
    resolve := fun _ s =>
      .other (.ok {s with world := {s.world with external := s.world.external+1}})}

private def src : Pool := #[text, text, toS]
private def plan : Plan := ⟨.chilled,text,true,none⟩
private def first := push .chilled text start

example : base.resolve toS first = .stringToS := rfl
example : counting.resolve toS first ≠ .stringToS := by simp [counting]
example : Observation.observe (Flow.run (before plan) (step src (runtime counting)) 6 (some 0) start) =
    .emit [.ref 2] (.stop (.returned (.ref 2) {first with stack := [], world := {first.world with external := 1}})) := rfl
example : Observation.observe (Flow.run (after plan) (step src (runtime counting)) 6 (some 0) start) =
    .emit [.ref 2] (.stop (.returned (.ref 2) {first with stack := []})) := rfl
