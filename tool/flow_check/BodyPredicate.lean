import BodySegments

/-! Primitive dispatch is a contract only for the actual operator, and
    only with nil as RHS for a binary comparison. Calls used to produce
    the receiver can be shared by the two intervals. -/
namespace Site.Exec.Pred
open Flow Flow.Machine Predicate

variable {H : Type} {p : Pool} {vm : Runtime H} {u : Unary} {us : List Unary}

def prepare (u : Unary) (s : State H) :=
  if u.binary then {s with stack := Value.nil :: s.stack} else s

def reply (u : Unary) (s : State H) : Except (Result H) (State H) :=
  match s.stack with
  | [] => .error .invalid
  | v :: rest => .ok {s with stack := .bool (u.test v) :: rest}

def Standard (p : Pool) (vm : Runtime H) (u : Unary) :=
  ∀ s : State H, vm.primitive p u.call (prepare u s) = reply u s

def Rules (p : Pool) (vm : Runtime H) (xs : List Unary) :=
  ∀ u ∈ xs, Standard p vm u

def exit (us : List Unary) (s : State H) (log : History) :=
  match s.stack with
  | [] => if us.isEmpty then Batch.live s log else Batch.stop .invalid log
  | v :: rest => Batch.live {s with stack := Predicate.apply us v :: rest} log

private theorem send_call (s : State H) (log : History) (u : Unary) :
    along p vm u.code (.live s log) =
      match vm.primitive p u.call (prepare u s) with
      | .ok t => .live t log
      | .error e => .stop e log := by
  have op : ∀ t, Flow.Machine.advance p vm u.call t =
      (false,applyEffect (vm.primitive p u.call t)) := fun _ => rfl
  have code : along p vm u.code (.live s log) =
      scalar p vm u.call (.live (prepare u s) log) := by cases u <;> rfl
  rw [code]
  simp only [scalar,step,op,record]
  cases vm.primitive p u.call (prepare u s) <;> rfl

theorem evaluated (laws : Rules p vm us) (s : State H) (log : History) :
    along p vm (us.flatMap Unary.code) (.live s log) = exit us s log := by
  induction us generalizing s with
  | nil =>
    cases h : s.stack <;> simp [along,exit,h,Predicate.apply]
    rw [← h]
  | cons u xs ih =>
    have law := laws u List.mem_cons_self s
    have rest := ih (fun a ha => laws a (List.mem_cons_of_mem _ ha))
    rw [List.flatMap_cons]
    unfold along
    rw [List.foldl_append]
    change along p vm _ (along p vm u.code _) = _
    rw [send_call,law]
    cases h : s.stack with
    | nil => simp [reply,exit,h]
    | cons v vs => simp [reply,h,rest,exit,Predicate.apply]

theorem nonempty (us : List Unary) (h : us ≠ []) : us.flatMap Unary.code ≠ [] := by
  cases us with
  | nil => contradiction
  | cons u _ => cases u <;> simp [Unary.code,Unary.binary]

def Ready (src : Source) (s : State H) :=
  ∀ v rest, s.stack = v :: rest → src.admits v

theorem exact_value {xs ys : List Unary} (left : Rules p vm xs) (right : Rules p vm ys)
    (lx : xs ≠ []) (ry : ys ≠ []) (s : State H) (log : History)
    (same : ∀ v rest, s.stack = v :: rest → Predicate.apply xs v = Predicate.apply ys v) :
    along p vm (xs.flatMap Unary.code) (.live s log) =
      along p vm (ys.flatMap Unary.code) (.live s log) := by
  rw [evaluated left,evaluated right]
  cases h : s.stack with
  | nil => simp [exit,h,lx,ry]
  | cons v rest => simp [exit,h,same v rest h]

theorem ignored (laws : Rules p vm us) (s : State H) (log : History) :
    along p vm (words us .discard) (.live s log) = scalar p vm (plain "pop") (.live s log) := by
  simp only [words,Use.last,along,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change scalar p vm _ (along p vm _ _) = _
  rw [evaluated laws]
  cases h : s.stack with
  | nil =>
    cases us <;> simp [exit,scalar,step,advance,plain,h,record]
  | cons => simp [exit,scalar,step,advance,plain,h,record]

-- The promise concerns only this exact producer, on a successful return.
-- Equivalent names elsewhere may occur on a different instruction shape.
def Promises (p : Pool) (vm : Runtime H) : Source → Prop
  | .returned l _ given => ∀ s t, (step p vm l s).2 = .take 0 t →
      ∃ v rest, t.stack = v :: rest ∧ given.info.ok v
  | _ => True

def Requires (p : Pool) (vm : Runtime H) (c : Change) :=
  Rules p vm (c.left ++ c.right) ∧ Promises p vm c.source

theorem first {name : String} {l : Label} {s t : State H} {k : Nat}
    (matched : ReturnLaw.matchesCall p name l)
    (go : (step p vm l s).2 = .take k t) : k = 0 := by
  rcases successor go with h | ⟨_,branch⟩
  · exact h
  simp only [ReturnLaw.matchesCall] at matched
  split at matched <;> simp_all

theorem prepared {src : Source} {m : Nat} {args : List String} {l : Label}
    (ok : src.permitted m args p) (law : Promises p vm src) (mem : l ∈ src.code)
    {s t : State H} {k : Nat} (go : (step p vm l s).2 = .take k t) : Ready src t := by
  cases src with
  | any => simp [Source.code] at mem
  | returned op name given =>
    simp only [Source.code,List.mem_singleton] at mem
    subst l
    simp only [Source.permitted,Bool.and_eq_true] at ok
    have eq := first ok.2 go
    subst k
    obtain ⟨v,rest,stk,h⟩ := law s t go
    intro x xs read
    have same := List.cons.inj (read.symm.trans stk)
    exact same.1.symm ▸ h
  | literal load val =>
    simp only [Source.code,List.mem_singleton] at mem
    subst l
    cases load
    simp only [Source.permitted,decide_eq_true_eq,loaded] at ok
    split at ok
    · cases Option.some.inj ok
      cases go
      intro x xs read
      exact (List.cons.inj read).1.symm
    · simp only [step,advance,ok,Action.take.injEq] at go
      obtain ⟨_,rfl⟩ := go
      intro x xs read
      exact (List.cons.inj read).1.symm
    · contradiction

end Site.Exec.Pred
