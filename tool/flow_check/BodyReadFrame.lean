import BodyReads

/-! Replay a postfix read on top of any saved values. Mere purity on
    one stack is insufficient. Each primitive must see only its declared
    inputs. No condition is placed on the outcome of a failed first
    execution. The replay proof uses the success case exclusively. -/
namespace Site.Exec.Replay.Frame
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {vm : Runtime H} {args : List String} {a : Body}
    {s t : State H} {log hist : History} {l r : Label}

def onStack (s : State H) (xs : List Value) := {s with stack := xs}

def keep (s : State H) (n : Nat) (ys : List Value) := onStack s (s.stack.take n ++ ys)

def Step (p : Pool) (vm : Runtime H) (l r : Label) (n : Nat) :=
  ∀ s log t hist, n ≤ s.stack.length → scalar p vm l (.live s log) = .live t hist →
    ∃ v, t = put (onStack s (s.stack.drop n)) v ∧ hist = log ∧
      ∀ ys, scalar p vm r (.live (keep s n ys) log) = .live (put (onStack s ys) v) log

structure Laws (args : List String) (p : Pool) (a : Body) (vm : Runtime H) : Prop where
  capture : ∀ l r addr, capture? l = some addr → capture? r = some addr → Step p vm l r 0
  external : ∀ l r name, externalName p a l r = some name →
    ("pure:" ++ name) ∈ args → Step p vm l r 0
  call : ∀ l name, positional p l = some name → ("pure:" ++ name) ∈ args → Step p vm l l (arity l+1)

theorem same_load {read : State H → Option Value}
    (left : Loaded p vm l read) (right : Loaded p vm r read)
    (free : ∀ s ys, read (onStack s ys) = read s) : Step p vm l r 0 := by
  intro s log t hist _ ok
  obtain ⟨v,e,rfl,rfl⟩ := (left s log t hist).mp ok
  exact ⟨v,rfl,rfl,fun ys => (right _ _ _ _).mpr ⟨v,(free s ys).trans e,rfl,rfl⟩⟩

private theorem local_read {n e f : Nat} :
    Step p vm (word "getlocal_WC_0" (n+3) e) (word "getlocal_WC_0" (n+3) f) 0 :=
  same_load local_load local_load (fun _ _ => rfl)

private theorem self_read {e f : Nat} : Step p vm (plain "putself" e) (plain "putself" f) 0 := by
  intro s log t hist _ ok
  cases ok
  exact ⟨_,rfl,rfl,fun _ => rfl⟩

private theorem argument (d : Laws args p a vm) (arg : pushArg p l) : Step p vm l l 0 := by
  rcases Bool.or_eq_true_iff.mp arg with direct | outer
  · unfold simpleArg at direct
    split at direct
    · exact self_read
    · exact local_read
    · obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp direct
      intro s log t hist _ ok
      rw [inert found] at ok
      cases ok
      exact ⟨v,rfl,rfl,fun _ => inert found⟩
  obtain ⟨addr,eq⟩ := Option.isSome_iff_exists.mp outer
  exact d.capture _ _ addr eq eq

private theorem base_read {src : Input} {name : String} {prev : List String}
    (d : Laws args p a vm) (req : src.request p a = some (name,prev))
    (permit : ∀ x ∈ prev, ("pure:" ++ x) ∈ args) : Step p vm src.first src.next 0 := by
  cases src with
  | self => exact self_read
  | «local» => exact local_read
  | captured l r =>
    simp [Input.request,Option.bind_eq_some_iff,guard] at req
    obtain ⟨addr,hl,⟨hr,_⟩,_⟩ := req
    exact d.capture _ _ addr hl hr
  | external l r =>
    simp [Input.request,Option.bind_eq_some_iff] at req
    obtain ⟨n,eq,rfl,rfl⟩ := req
    exact d.external _ _ n eq (permit n (by simp))

-- The protected values can include the result of the first evaluation
-- itself. They can also be entirely different from the original tail.
theorem sequence (d : Laws args p a vm) {ls : List Label} {names : List String} {n : Nat}
    (shape : methods p n ls = some names) (permit : ∀ x ∈ names, ("pure:" ++ x) ∈ args)
    (room : n < s.stack.length) (ok : along p vm ls (.live s log) = .live t hist) :
    ∃ v, t = put (consumed s n) v ∧ hist = log ∧
      ∀ ys, along p vm ls (.live (keep s (n+1) ys) log) = .live (put (onStack s ys) v) log := by
  induction ls generalizing s n names with
  | nil =>
    by_cases h : n = 0
    · subst n
      cases ok
      cases st : t.stack with
      | nil => simp [st] at room
      | cons v vs =>
        refine ⟨v,by simp [consumed,put,st]; rw [← st],rfl,fun ys => ?_⟩
        simp [along,keep,onStack,put,st]
    · simp [methods,h] at shape
  | cons l ls ih =>
    change along _ _ ls (scalar p vm l (.live s log)) = _ at ok
    cases go : scalar p vm l (.live s log) with
    | stop => rw [go,stopped] at ok; contradiction
    | live u h =>
      rw [go] at ok
      rw [methods] at shape
      split at shape
      · rename_i arg
        obtain ⟨w,rfl,rfl,repeatArg⟩ := argument d arg _ _ _ _ (Nat.zero_le _) go
        obtain ⟨v,eq,histEq,again⟩ := ih shape permit (by simp [put,onStack,room]) ok
        refine ⟨v,by simpa [consumed,put,onStack] using eq,histEq,fun ys => ?_⟩
        change along _ _ ls (scalar p vm l _) = _
        rw [show keep s (n+1) ys = keep s 0 (s.stack.take (n+1) ++ ys) from rfl,repeatArg]
        exact again ys
      · simp [guard,Option.bind_eq_some_iff] at shape
        obtain ⟨name,id,lt,more,hmore,rfl⟩ := shape
        obtain ⟨w,rfl,rfl,recur⟩ :=
          d.call l name id (permit name (by simp)) _ _ _ _ (by omega) go
        obtain ⟨v,eq,histEq,again⟩ := ih hmore (fun x h => permit x (List.mem_cons_of_mem _ h))
          (by simp [put,onStack]; omega) ok
        refine ⟨v,?_,histEq,fun ys => ?_⟩
        · simpa [consumed,put,onStack,List.drop_drop,show arity l+1+(n-arity l) = n+1 by omega] using eq
        change along _ _ ls (scalar p vm l _) = _
        let rest := (s.stack.drop (arity l+1)).take (n-arity l)
        have front : keep s (n+1) ys = keep s (arity l+1) (rest ++ ys) := by
          simp only [keep,rest,← List.append_assoc,← List.take_add,
            show arity l+1+(n-arity l) = n+1 by omega]
        rw [front,recur]
        exact again ys

theorem replay {x : Receiver} (d : Laws args p a vm) (auth : x.permitted args p a)
    (ok : run (scalar p vm) x.first (.live s log) = .live t hist) :
    ∃ v, t = put s v ∧ hist = log ∧
      ∀ ys, run (scalar p vm) x.again (.live (onStack s ys) log) = .live (put (onStack s ys) v) log := by
  simp [Receiver.permitted,Receiver.names,Option.any_eq_true,Option.bind_eq_some_iff,
    List.all_eq_true] at auth
  obtain ⟨_,_,⟨name,prev,req,names,h,rfl⟩,permit⟩ := auth
  have first := base_read d req (fun x mem => permit x (List.mem_append_left _ mem))
  have success : along p vm x.calls (scalar p vm x.base.first (.live s log)) = .live t hist := by
    simpa [run,Receiver.first,along] using ok
  cases beginRead : scalar p vm x.base.first (.live s log) with
  | stop => rw [beginRead,stopped] at success; contradiction
  | live u recd =>
    obtain ⟨w,rfl,rfl,read⟩ := first _ _ _ _ (Nat.zero_le _) beginRead
    rw [beginRead] at success
    obtain ⟨v,hv,histEq,again⟩ := sequence d h
      (fun n mem => permit n (List.mem_append_right _ mem)) (by simp [put]) success
    refine ⟨v,hv,histEq,fun ys => ?_⟩
    have result : along p vm x.calls (scalar p vm x.base.next (.live (onStack s ys) recd)) =
        .live (put (onStack s ys) v) recd := by
      rw [show onStack s ys = keep s 0 ys from rfl,read]
      exact again ys
    simpa [run,Receiver.again,along] using result

end Site.Exec.Replay.Frame
