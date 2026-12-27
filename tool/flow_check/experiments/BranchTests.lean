import experiments.BranchIBF
open Branches Flow.Machine
namespace BranchTests

-- A toy counter is deliberately visible. The second poll can raise even
-- if the first one did not. Saved locals survive in the new world.
structure W where
  saved : Value := .nil
  arg : Nat := 17
  count : Nat := 0
  deriving DecidableEq

def counter (x : Value) (interrupt : Nat) : Runtime W Nat where
  read := fun i w => if i == 5 then x else w.saved
  write := fun _ v w => {w with saved := v}
  call := fun _ _ w => .exit 7 w
  poll := fun _ w =>
    let u := {w with count := w.count+1}
    if u.count == interrupt then .error (9,u) else .ok u

def storedGate : Gate := ⟨5,1,some 3⟩
def direct : Gate := ⟨5,1,none⟩

-- Both paths use the latest world, even if the common poll aborts.
example (n : Nat) :
    eval (counter .nil n) storedGate.old [] {} =
    eval (counter .nil n) storedGate.new [] {} :=
  stored _ _ _ _ _ (by intro h; cases h)

example : ¬ Extra (counter .nil 0) {} := by
  apply counted _ W.count
  intro xs u
  exact ⟨{u with count := u.count+1},rfl,rfl⟩

def route (x : Value) (atPoll : Nat) (g : Gate) (after : Bool) :=
  eval (counter x atPoll) (if after then g.new else g.old) [] {}

#guard route .nil 2 storedGate false = .exit 9 {count := 2}
#guard route .nil 2 storedGate true = .exit 9 {count := 2}
#guard route .nil 2 direct false = .arm false {count := 1}
#guard route .nil 2 direct true = .exit 9 {count := 2}
#guard route (.bool false) 0 direct false = .arm false {count := 1}
#guard route (.bool false) 0 direct true = .exit 7 {}
#guard route (.integer 0) 0 direct false = .exit 7 {}
#guard route (.integer 0) 0 direct true = .exit 7 {}

-- Silence is only needed for the extra checkpoint. The common poll is
-- allowed to raise with an observable effect.
def quiet : Runtime W Nat :=
  { counter .nil 1 with poll := fun stack w =>
      if stack.length == 2 then .ok w else (counter .nil 1).poll stack w }

example : eval quiet direct.old [] {} = eval quiet direct.new [] {} :=
  (nil_direct quiet 5 1 {} rfl).mpr (silent _ rfl)

-- A write at the extra checkpoint can be absorbed by the shared one.
-- Exact agreement therefore does not require both polls to be silent.
def idempotent : Runtime W Nat :=
  { counter .nil 0 with poll := fun _ w => .ok {w with count := 1} }

example : Extra idempotent {} := by rfl

-- A successful interrupt changes the local subsequently read as the
-- message operand. Record its byte in the delivered exception.
def postOps : Composition.Runtime W Nat where
  self := .ref 0
  lookup := fun _ => Contexts.Outcome.ok (.ref 1)
  literal := fun _ => .ref 2
  localRead := fun i w =>
    if i == 5 then .nil else if i == 3 then w.saved else .ref w.arg
  bytes := fun v _ => some [match v with | .ref i => i.toUInt8 | _ => 0]
  implicitString := Contexts.Outcome.ok
  objToString := Contexts.Outcome.ok
  anyToString := fun _ => Contexts.Outcome.ok
  allocate := fun bs => Contexts.Outcome.ok (.ref (bs.getD 1 0).toNat)
  construct := fun _ => Contexts.Outcome.ok
  classException := fun _ => Contexts.Outcome.ok
  instanceException := Contexts.Outcome.ok
  deliver := fun _ ex w => (match ex with | .ref i => i | _ => 0, w)

def effectful : Env W Nat where
  ops := postOps
  write := (counter .nil 0).write
  call := (counter .nil 0).call
  poll := fun _ w => .ok {w with arg := w.arg + 1, count := w.count + 1}

def both : Plan := ⟨storedGate,⟨0,0,21,4⟩,some ⟨0,0,22,4⟩⟩

theorem prepared (p : Composition.Plan) (w : W) : Composition.ReadyAt postOps p w := by
  apply Composition.ready_of_string
  intro cls u _
  refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro msg t _
  exact ⟨rfl,fun _ _ _ => rfl⟩

theorem post_agreement (w : W) :
    Joined (run effectful (both.code false) w) (run effectful (both.code true) w) := by
  apply composed
  refine ⟨?_, ?_, fun _ u _ p _ => prepared p u⟩
  · intro h
    cases h
  · simp [both, storedGate]

def result (changed : Bool) : Option (Nat × W) :=
  match run effectful (both.code changed) {} with
  | .exit e w => some (e,w)
  | _ => none

#guard result false = some (19,{arg := 19, count := 2})
#guard result true = some (19,{arg := 19, count := 2})

#print axioms post_agreement
#print axioms Branches.aligned
#print axioms Branches.stored
#print axioms Branches.nil_direct
#print axioms Branches.counted
#print axioms Branches.fork
#print axioms Branches.composed
#print axioms Branches.binary_sound
end BranchTests
