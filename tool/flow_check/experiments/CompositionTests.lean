import experiments.CompositionIBF

open Flow.Machine Contexts Composition
namespace CompositionTests

-- A trace is part of the state, even when a call raises. Keep the bytes
-- and the argument to the constructor to test operand order as well.
inductive Event where
  | lookup
  | convert
  | allocate (bs : Site.Bytes)
  | create (msg : Value)
  | deliver (obj : Value)
  | extra
  deriving DecidableEq

abbrev Log := List Event
abbrev R := Runtime Log Event
def p : Plan := ⟨0,2,11,7⟩

def record (fail : Option Event) (e : Event) (v : Value) (w : Log) : Outcome Log Event :=
  if fail = some e then .exit e (w ++ [e]) else .ok v (w ++ [e])

def demo (fail : Option Event) : R where
  self := .ref 0
  lookup := fun _ => record fail .lookup (.ref 1)
  literal := fun _ => .ref 2
  localRead := fun _ _ => .ref 3
  bytes := fun v _ => if v = .ref 2 then some [65] else some [66]
  implicitString := fun _ => record fail .convert (.ref 4)
  objToString := fun _ => record fail .convert (.ref 5)
  anyToString := fun _ => Outcome.ok
  allocate := fun bs => record fail (.allocate bs) (.ref 6)
  construct := fun _ msg => record fail (.create msg) (.ref 7)
  classException := fun _ msg => record fail (.create msg) (.ref 7)
  instanceException := Outcome.ok
  deliver := fun _ obj w => (.deliver obj, w ++ [.deliver obj])

-- None of these witnesses assumes equivalence of the entire edit.
theorem ready (p : Plan) (fail : Option Event) (w : Log) : ReadyAt (demo fail) p w := by
  intro cls u _
  have factoryOk (msg : Value) (t : Log) : Factory (demo fail) cls msg t :=
    ⟨rfl, fun _ _ _ => rfl⟩
  by_cases bad : fail = some .convert
  · subst fail
    refine ⟨.exit .convert (u ++ [Event.convert]), ?_, fun msg t _ => factoryOk msg t⟩
    simp [Converted, conversion, demo, record, Message, Outcome.bind]
    exact .failed _ _
  · let t := u ++ [.convert]
    refine ⟨(demo fail).allocate [65,66] t, ?_, fun msg v _ => factoryOk msg v⟩
    simp only [Converted, conversion, demo, record, bad, if_false, Outcome.bind]
    exact ⟨.strings (bs := [66]) rfl rfl, [65], [66], rfl, rfl, rfl⟩

def left (r : R) := Site.run (Composition.step r) p.old (.live [] [])
def right (r : R) := Site.run (Composition.step r) p.new (.live [] [])

theorem same (fail : Option Event) : left (demo fail) = right (demo fail) := by
  obtain ⟨_,_,a,b⟩ := composed _ p [] [] (ready p fail [])
  exact a.trans b.symm

-- Evaluate full traces separately from the general proof above.
def trace : Composition.State Log Event → Option (Event × Log)
  | .exit e w => some (e,w)
  | _ => none

-- Neither side runs any later stage after an exceptional exit.
#guard trace (left (demo (some .lookup))) == some (.lookup, [.lookup])
#guard trace (right (demo (some .convert))) == some (.convert, [.lookup,.convert])
#guard trace (left (demo (some (.allocate [65,66])))) ==
    some (.allocate [65,66], [.lookup,.convert,.allocate [65,66]])
#guard trace (right (demo (some (.create (.ref 6))))) ==
    some (.create (.ref 6), [.lookup,.convert,.allocate [65,66],.create (.ref 6)])
#guard trace (left (demo none)) == some (.deliver (.ref 7),
    [.lookup,.convert,.allocate [65,66],.create (.ref 6),.deliver (.ref 7)])

-- An instance hook with a visible write or a factory that fails changes
-- the execution. It cannot be erased just because message bytes agree.
def visible : R := {demo none with instanceException := fun v w => .ok v (w ++ [.extra])}
def broken : R := {demo none with classException := fun _ _ w => .exit .extra w}

#guard trace (left visible) != trace (right visible)
#guard trace (left broken) != trace (right broken)

-- Changing only the interpolation path, after the same earlier effects.
def changed : R := {demo none with anyToString := fun _ _ w => .exit .extra w}
#guard trace (right changed) == some (.extra, [.lookup,.convert])
#guard trace (left changed) != trace (right changed)

#print axioms Composition.cut
#print axioms Composition.message
#print axioms Composition.factory
#print axioms Composition.composed
#print axioms Composition.ready_of_string
#print axioms Composition.binary_sound
#print axioms same
end CompositionTests
