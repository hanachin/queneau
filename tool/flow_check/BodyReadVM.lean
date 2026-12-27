import BodyReadContracts
import BodyReadFrame

/-! One family of read operations implements the declared assumptions.
    An ordinary return has no effect besides its value. Failure can
    unwind with arbitrary side effects. The world, locals and receiver
    may change between distinct evaluations in the rest of the method. -/
namespace Site.Exec.Replay.Model
open Flow Flow.Machine Site.Reads

abbrev Allowed (args : List String) (name : String) :=
  {v : Value // (∀ {need : Contracts.Return}, postName need name args ∈ args → Accept need v) ∧
    ∀ r, (name,r) ∈ args.filterMap ReturnLaw.parse → r.info.ok v}

def declaredReturn (args : List String) (name : String) :=
  (args.filterMap ReturnLaw.parse).any (fun pair => pair.1 == name)

-- A miss produces a new world. Its only cache obligation is an
-- immediate hit when this receiver produced a non-nil value.
structure Fill (args : List String) (H : Type) (name : String) where
  locals : Array Value
  world : H
  value : Allowed args name

structure Cache (args : List String) (H : Type) where
  lookup : (name : String) → Value → H → Option (Allowed args name)
  miss : (name : String) → (receiver : Value) → State H →
    Except (Result H) {out : Fill args H name //
      out.value.val ≠ .nil → lookup name receiver out.world = some out.value}

structure Interface (args : List String) (H : Type) where
  cache : Cache args H
  -- The parent environments live in the current world. Earlier or
  -- later invocations may have an entirely different set of captures.
  outer : H → Capture → Option Value
  get : (name : String) → State H → Except (Result H) (Allowed args name)
  send : (name : String) → Label → State H → Except (Result H) (Allowed args name)
  effect : (name : String) → Label → State H → Except (Result H) (State H × Allowed args name)

variable {H : Type} {args : List String} {p : Pool} {a : Body}
    {l : Label} {name : String} {need : Contracts.Return} {base : Runtime H}

private def emit (s : State H) : Except (Result H) (Allowed args name) → Except (Result H) (State H)
  | .ok v => .ok (put s v.val)
  | .error e => .error e

private def method (d : Interface args H) (name : String) (l : Label) (s : State H) :
    Except (Result H) (State H) :=
  if arity l < s.stack.length then emit (consumed s (arity l)) (d.send name l s)
  else .error .invalid

private def cached (d : Interface args H) (name : String) (s : State H) :
    Except (Result H) (State H × Allowed args name) :=
  match s.stack with
  | [] => .error .invalid
  | receiver :: rest =>
    let u := {s with stack := rest}
    match d.cache.lookup name receiver s.world with
    | some w => .ok (u,w)
    | none =>
      match d.cache.miss name receiver u with
      | .error e => .error e
      | .ok hit =>
        let out := hit.val
        .ok ({u with locals := out.locals,world := out.world},out.value)

private def answer (d : Interface args H) (name : String) (l : Label) (s : State H) :=
  if args.contains ("unobserved-repeat:" ++ name) then cached d name s else d.effect name l s

private def effectful (d : Interface args H) (name : String) (l : Label) (s : State H) : Except (Result H) (State H) :=
  match answer d name l s with
  | .error e => .error e
  | .ok (t,v) => .ok (put t v.val)

def runtime (a : Body) (base : Runtime H) (d : Interface args H) := {base with
  primitive := fun p l s =>
    match methodName p l,fieldName p a l with
    | some n,_ =>
      if args.contains ("pure:" ++ n) then method d n l s
      else if declaredReturn args n || args.contains ("unobserved-repeat:" ++ n) then effectful d n l s
      else base.primitive p l s
    | none,some n => if args.contains ("pure:" ++ n) then emit s (d.get n s) else base.primitive p l s
    | _,_ =>
      match capture? l with
      | none => base.primitive p l s
      | some addr =>
        match d.outer s.world addr with
        | some v => .ok (put s v)
        | none => .error .invalid }

private theorem external {r : Label} (named : externalName p a l r = some name) :
    fieldName p a l = some name ∧ fieldName p a r = some name := by
  simp [externalName,Option.bind_eq_some_iff,guard] at named
  exact named.2

private theorem fieldPrimitive (h : fieldName p a l = some name) :
    methodName p l = none ∧ ∀ (vm : Runtime H) s, advance p vm l s = (false,applyEffect (vm.primitive p l s)) := by
  unfold fieldName at h
  split at h <;> first | contradiction | exact ⟨rfl,fun _ _ => rfl⟩

private theorem callPrimitive (h : methodName p l = some name) (vm : Runtime H) (s : State H) :
    advance p vm l s = (false,applyEffect (vm.primitive p l s)) := by
  unfold methodName at h
  split at h <;> first | contradiction | rfl

variable (d : Interface args H)

theorem captured {addr : Capture} (h : capture? l = some addr) :
    Loaded p (runtime a base d) l (fun s => d.outer s.world addr) := by
  have read : methodName p l = none ∧ fieldName p a l = none ∧
      ∀ (vm : Runtime H) s, advance p vm l s = (false,applyEffect (vm.primitive p l s)) := by
    unfold capture? at h
    split at h <;> first | contradiction | exact ⟨rfl,rfl,fun _ _ => rfl⟩
  intro s log t hist
  simp only [scalar,step,read.2.2,runtime,read.1,read.2.1,h]
  cases found : d.outer s.world addr with
  | none => simp [applyEffect]
  | some v =>
    simp [applyEffect,record]
    constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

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
    (post : postName need name args ∈ args) :
    Post p (runtime a base d) l need := by
  intro s log t hist v rest ok stack
  obtain ⟨w,get,rfl,_⟩ := (loadedField d h auth _ _ _ _).mp ok
  cases result : d.get name s with
  | error => simp [result,Except.toOption] at get
  | ok u =>
    simp [result,Except.toOption] at get
    subst w
    cases stack
    exact u.property.1 post

private theorem sent (h : methodName p l = some name) (auth : ("pure:" ++ name) ∈ args)
    {s t : State H} {log hist : History}
    (ok : scalar p (runtime a base d) l (.live s log) = .live t hist) :
    ∃ w : Allowed args name, t = put (consumed s (arity l)) w.val ∧ hist = log := by
  simp only [scalar,step,callPrimitive h] at ok
  by_cases room : arity l < s.stack.length
  · cases out : d.send name l s with
    | error => simp [runtime,h,auth,method,room,applyEffect,out,emit] at ok
    | ok w =>
      simp [runtime,h,auth,method,room,applyEffect,out,emit,record] at ok
      exact ⟨w,ok.1.symm,ok.2.symm⟩
  · simp [runtime,h,auth,method,room,applyEffect] at ok

theorem returned {r : Contracts.Return} {s t : State H} (h : methodName p l = some name)
    (given : (name,r) ∈ args.filterMap ReturnLaw.parse)
    (live : (step p (runtime a base d) l s).2 = .take 0 t) :
    ∃ v rest, t.stack = v :: rest ∧ r.info.ok v := by
  have declared : declaredReturn args name := List.any_eq_true.mpr ⟨(name,r),given,by simp⟩
  simp only [step,callPrimitive h,runtime,h,declared,Bool.true_or,if_true] at live
  split at live
  · by_cases room : arity l < s.stack.length
    · cases out : d.send name l s with
      | error => simp [method,room,applyEffect,out,emit] at live
      | ok w =>
        simp [method,room,applyEffect,out,emit] at live
        subst t
        exact ⟨_,_,rfl,w.property.2 r given⟩
    · simp [method,room,applyEffect] at live
  · cases out : answer d name l s with
    | error => simp [effectful,out,applyEffect] at live
    | ok pair =>
      obtain ⟨u,w⟩ := pair
      simp [effectful,out,applyEffect] at live
      subst t
      exact ⟨_,_,rfl,w.property.2 r given⟩

private theorem lookup (ok : positional p l = some name) : methodName p l = some name := by
  simp [positional,guard,Option.bind_eq_some_iff] at ok
  exact ok.2

private theorem nextHit {s u : State H} {w : Allowed args name}
    (ok : cached d name (put s s.self) = .ok (u,w)) (nn : w.val ≠ .nil) :
    cached d name (put u u.self) = .ok (u,w) := by
  cases lookup : d.cache.lookup name s.self s.world with
  | some found =>
    simp [cached,put,lookup] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [cached,put,lookup]
  | none =>
    cases fill : d.cache.miss name s.self s with
    | error => simp [cached,put,lookup,fill] at ok
    | ok written =>
      simp [cached,put,lookup,fill] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [cached,put,written.property nn]

theorem memoized (h : callName p l = some name) (auth : ("unobserved-repeat:" ++ name) ∈ args)
    (post : postName need name args ∈ args) :
    Cached p (runtime a base d) l need := by
  intro s log t hist live
  simp [callName,guard,Option.bind_eq_some_iff] at h
  obtain ⟨zero,found⟩ := h
  have h := lookup found
  by_cases clean : "pure:" ++ name ∈ args
  · obtain ⟨w,eq,histEq⟩ := sent d h clean live
    simp [zero,consumed,put] at eq
    exact ⟨s,w.val,w.property.1 post,eq,histEq,fun _ => live⟩
  have eval : ∀ u log, scalar p (runtime a base d) l (.live (put u u.self) log) =
      match cached d name (put u u.self) with
      | .ok (t,v) => .live (put t v.val) log
      | .error e => .stop e log := by
    intro u log
    simp only [scalar,step,callPrimitive h]
    cases eq : cached d name (put u u.self) with
    | error => simp [runtime,h,clean,auth,answer,effectful,eq,applyEffect,record]
    | ok pair =>
      cases pair
      simp [runtime,h,clean,auth,answer,effectful,eq,applyEffect,record]
  rw [eval] at live
  cases eq : cached d name (put s s.self) with
  | error => rw [eq] at live; contradiction
  | ok pair =>
    obtain ⟨u,w⟩ := pair
    rw [eq] at live
    cases live
    refine ⟨u,w.val,w.property.1 post,rfl,rfl,?_⟩
    intro nn
    rw [eval,nextHit d eq nn]

theorem declarations (p : Pool) (a : Body) (base : Runtime H) :
    Declarations args p a (runtime a base d) := by
  constructor
  · intro addr
    exact ⟨_, fun _ h => captured d h⟩
  · intro l n need ok h post _
    exact memoized d ok h post
  · intro l r n ok h
    obtain ⟨f,g⟩ := external ok
    exact ⟨_,loadedField d f h,loadedField d g h⟩
  · intro l r n need ok h post
    exact stable d (external ok).1 h post
  · intro l n ok h s log t hist live
    obtain ⟨w,st,histEq⟩ := sent d (lookup ok) h live
    exact ⟨w.val,st,histEq⟩
  · intro l n need ok h post s log t hist v rest live stack
    obtain ⟨w,rfl,_⟩ := sent d (lookup ok) h live
    cases stack
    exact w.property.1 post

-- Give pure operations only their own operands. A caller may have
-- saved arbitrary temporaries below them. Captures still consult the
-- world of the current evaluation, including any previous yield.
def isolate : Interface args H := {d with
  get := fun name s => d.get name {s with stack := []}
  send := fun name l s => d.send name l {s with stack := s.stack.take (arity l+1)} }

private theorem replayCall (named : methodName p l = some name) (auth : ("pure:" ++ name) ∈ args) :
    Frame.Step p (runtime a base (isolate d)) l l (arity l+1) := by
  intro s log t hist room success
  have size : arity l < s.stack.length := room
  simp only [scalar,step,callPrimitive named] at success
  cases answer : (isolate d).send name l s with
  | error => simp [runtime,named,auth,method,size,applyEffect,answer,emit] at success
  | ok w =>
    simp [runtime,named,auth,method,size,applyEffect,answer,emit,record] at success
    refine ⟨w.val,success.1.symm,success.2.symm,fun ys => ?_⟩
    let saved := Frame.keep s (arity l+1) ys
    have length : (s.stack.take (arity l+1)).length = arity l+1 := by simp [room]
    have enough : arity l < saved.stack.length := by
      simp only [saved,Frame.keep,Frame.onStack,List.length_append,length]
      omega
    have repeatResult : (isolate d).send name l saved = .ok w := by
      rw [← answer]
      simp only [isolate,saved,Frame.keep,Frame.onStack,List.take_append,length,
        Nat.sub_self,List.take_zero,List.append_nil,List.take_take,Nat.min_self]
    have tail : consumed saved (arity l) = Frame.onStack s ys := by
      simp only [consumed,saved,Frame.keep,Frame.onStack,List.drop_append,length,
        Nat.sub_self,List.drop_zero,List.drop_take_self,List.nil_append]
    change scalar _ _ _ (.live saved _) = _
    simp only [scalar,step,callPrimitive named]
    simp [runtime,named,auth,method,enough,applyEffect,repeatResult,emit,record,tail]

theorem isolated (p : Pool) (a : Body) (base : Runtime H) :
    Frame.Laws args p a (runtime a base (isolate d)) := by
  constructor
  · intro l r addr left right
    exact Frame.same_load (captured _ left) (captured _ right) (fun _ _ => rfl)
  · intro l r name named auth
    obtain ⟨first,second⟩ := external named
    exact Frame.same_load (loadedField _ first auth) (loadedField _ second auth) (fun _ _ => rfl)
  · intro l name named auth
    exact replayCall d (lookup named) auth

end Site.Exec.Replay.Model
