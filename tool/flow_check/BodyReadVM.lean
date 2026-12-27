import BodyReadContracts

/-! One family of read operations implements the declared assumptions.
    An ordinary return has no effect besides its value. Failure can
    unwind with arbitrary side effects. The world, locals and receiver
    may change between distinct evaluations in the rest of the method. -/
namespace Site.Exec.Replay.Model
open Flow Flow.Machine Site.Reads

abbrev Allowed (args : List String) (name : String) :=
  {v : Value // ExcludesFalse args name → v ≠ .bool false}

structure Interface (args : List String) (H : Type) where
  get : (name : String) → State H → Except (Result H) (Allowed args name)
  send : (name : String) → State H → Except (Result H) (Allowed args name)

variable {H : Type} {args : List String} {p : Pool} {a : Body}
    {l : Label} {name : String} {base : Runtime H}

private def emit (s : State H) : Except (Result H) (Allowed args name) → Except (Result H) (State H)
  | .ok v => .ok (put s v.val)
  | .error e => .error e

private def method (d : Interface args H) (name : String) (s : State H) : Except (Result H) (State H) :=
  match s.stack with
  | _ :: tail => emit {s with stack := tail} (d.send name s)
  | [] => .error .invalid

def runtime (a : Body) (base : Runtime H) (d : Interface args H) := {base with
  primitive := fun p l s =>
    match callName p l,fieldName p a l with
    | some n,_ => if args.contains ("pure:" ++ n) then method d n s else base.primitive p l s
    | none,some n => if args.contains ("pure:" ++ n) then emit s (d.get n s) else base.primitive p l s
    | _,_ => base.primitive p l s }

private theorem external {r : Label} (named : externalName p a l r = some name) :
    fieldName p a l = some name ∧ fieldName p a r = some name := by
  simp [externalName,Option.bind_eq_some_iff,guard] at named
  exact named.2

private theorem fieldPrimitive (h : fieldName p a l = some name) :
    callName p l = none ∧ ∀ (vm : Runtime H) s, advance p vm l s = (false,applyEffect (vm.primitive p l s)) := by
  unfold fieldName at h
  split at h <;> first | contradiction | exact ⟨rfl,fun _ _ => rfl⟩

private theorem callPrimitive (h : callName p l = some name) (vm : Runtime H) (s : State H) :
    advance p vm l s = (false,applyEffect (vm.primitive p l s)) := by
  unfold callName at h
  split at h <;> first | contradiction | rfl

variable (d : Interface args H)

private theorem loadedField (h : fieldName p a l = some name)
    (auth : ("pure:" ++ name) ∈ args) :
    Loaded p (runtime a base d) l (fun s => ((d.get name s).toOption.map Subtype.val)) := by
  obtain ⟨none,prim⟩ := fieldPrimitive (H := H) h
  intro s log t hist
  simp only [scalar,step,prim]
  cases get : d.get name s with
  | error => simp [runtime,none,h,auth,get,Except.toOption,emit,applyEffect]
  | ok v =>
    simp [runtime,none,h,auth,get,Except.toOption,emit,applyEffect,record]
    constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

private theorem stable (h : fieldName p a l = some name) (auth : ("pure:" ++ name) ∈ args)
    (post : ExcludesFalse args name) :
    NotFalse p (runtime a base d) l := by
  intro s log t hist v rest ok stack
  obtain ⟨w,get,rfl,_⟩ := (loadedField d h auth _ _ _ _).mp ok
  cases result : d.get name s with
  | error => simp [result,Except.toOption] at get
  | ok u =>
    simp [result,Except.toOption] at get
    subst w
    cases stack
    exact u.property post

private theorem sent (h : callName p l = some name) (auth : ("pure:" ++ name) ∈ args)
    {s t : State H} {log hist : History}
    (ok : scalar p (runtime a base d) l (.live s log) = .live t hist) :
    ∃ v rest, s.stack = v :: rest ∧ ∃ w : Allowed args name,
      t = put {s with stack := rest} w.val ∧ hist = log := by
  simp only [scalar,step,callPrimitive h] at ok
  cases st : s.stack with
  | nil => simp [runtime,h,auth,method,st,applyEffect] at ok
  | cons v tail =>
    cases out : d.send name s with
    | error => simp [runtime,h,auth,method,st,applyEffect,out,emit] at ok
    | ok w =>
      simp [runtime,h,auth,method,st,applyEffect,out,emit,record] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨v,tail,rfl,w,rfl,rfl⟩

theorem declarations (p : Pool) (a : Body) (base : Runtime H) :
    Declarations args p a (runtime a base d) := by
  constructor
  · intro l r n ok h
    obtain ⟨f,g⟩ := external ok
    exact ⟨_,loadedField d f h,loadedField d g h⟩
  · intro l r n ok h post
    exact stable d (external ok).1 h post
  · intro l n ok h s v log t hist live
    obtain ⟨_,_,st,w,rfl,rfl⟩ := sent d ok h live
    cases st
    exact ⟨_,rfl,rfl⟩
  · intro l n ok h post s log t hist v rest live stack
    obtain ⟨_,_,_,w,rfl,_⟩ := sent d ok h live
    cases stack
    exact w.property post

end Site.Exec.Replay.Model
