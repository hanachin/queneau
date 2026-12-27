import StringConversion
import experiments.Contracts

open Flow Flow.Machine Contracts

#print axioms Contracts.conditional
#print axioms Contracts.covers_iff

example : Return.nonNil.info.ok (.bool false) := by simp [Return.info,Facts.Info.ok]
example : Return.nonFalse.info.ok .nil := by simp [Return.info,Facts.Info.ok]
example : ¬Return.truthy.info.ok (.bool false) := by simp [Return.info,Facts.Info.ok]

private def call : Label := ⟨"opt_send_without_block",0,[.call 2 16 0 []]⟩
private def state : State Nat := ⟨[],#[],.nil,0⟩
private def need (r : Return) : Need := ⟨0,call,r⟩
private def rt (v : Value) : Runtime Nat where
  interrupt := Except.ok
  primitive := fun _ _ s => .ok {s with stack := [v], world := s.world+1}

-- A method can increment a counter while satisfying the contract.
example (g : Graph) : Requires #[] g (need .nonNil) (rt (.bool false)) state := by
  intro s t _ ok
  change Action.take 0 {s with stack := [.bool false], world := s.world+1} = Action.take 0 t at ok
  cases ok
  exact ⟨_,_,rfl,by simp [need,Return.info,Facts.Info.ok]⟩

example (g : Graph) : ¬Requires #[] g (need .nonFalse) (rt (.bool false)) state := by
  intro h
  have result := h state {state with stack := [.bool false], world := 1} .entry rfl
  simp [need,Return.info,Facts.Info.ok] at result

private def raising : Runtime Nat where
  interrupt := Except.ok
  primitive := fun _ _ s => .error (.raised (.ref 10) s)

-- Exceptions do not assert any fact about a nonexistent return value.
example (g : Graph) : Requires #[] g (need .truthy) raising state := by
  intro s t _ ok
  contradiction

-- A conversion that always returns a reference while counting calls
-- satisfies the return premise and violates the deletion premise.
namespace LawTests

open StringConversion

private def pool : Pool := #[⟨69,#[2,1],"x".toUTF8⟩, toS]
private def receiver : State Nat := {state with stack := [.ref 0]}
private def isString (_ id : Nat) := id = 0

-- The mixed checker compiles without instruction specialization.
-- Only the explicit call with no block or arguments is a conversion.
example : conversion pool ⟨"send",0,[.call 2 16 0 [],.word 0]⟩ := by decide
example : ¬conversion pool ⟨"send",0,[.call 2 16 0 [],.word 1]⟩ := by decide
example : ¬conversion pool ⟨"send",0,[.call 2 16 1 [],.word 0]⟩ := by decide

example : Returns pool (rt (.ref 0)) := by
  constructor
  intro l s t conv take
  have send : GuardFlow.hasCall l := by
    unfold conversion at conv
    split at conv
    · rfl
    · rfl
    · contradiction
  have invoke := Observation.advance_send pool (rt (.ref 0)) l s
    {s with stack := [.ref 0], world := s.world+1} send rfl
  simp only [step,invoke,Action.take.injEq,true_and] at take
  subst t
  exact ⟨0,[],rfl⟩

example : ¬Identity pool (rt (.ref 0)) isString := by
  intro laws
  have bad := laws.identity call receiver (by decide) ⟨0,[],rfl,rfl⟩
  have result : advance pool (rt (.ref 0)) call receiver =
      (false,.take 0 {receiver with world := 1}) := rfl
  rw [result] at bad
  simp [receiver,state] at bad

end LawTests
