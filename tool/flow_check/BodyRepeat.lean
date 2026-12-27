import BodyReadFrame

/-! Reusing the value of a test is weaker than requiring a truthy
    result. On the false arm nothing is repeated, and false and nil
    must both remain possible. On the other arm replay is required
    from the state *after* evaluating the common expression. -/
namespace Site.Exec.Repeat
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {vm : Runtime H} {args : List String}
  {a : Body} {q : Receiver} {s : State H} {log : History}

def first (r : Receiver) := r.base.first :: r.calls
def again (r : Receiver) := r.base.next :: r.calls

def Same (p : Pool) (vm : Runtime H) (s : State H) (log : History) (r : Receiver) :=
  ∀ t hist, along p vm (first r) (.live s log) = .live t hist →
    ∃ u v, t = put u v ∧
      (v.truth → along p vm (again r) (.live u hist) = .live t hist)

def direct (r : Receiver) : Bool :=
  match r.base with
  | .local .. | .self _ => r.calls.isEmpty
  | _ => false

def cacheKey (p : Pool) (r : Receiver) : Option String :=
  match r.base,r.calls with
  | .self _,[l] => callName p l
  | _,_ => none

def cached (args : List String) (p : Pool) (r : Receiver) :=
  (cacheKey p r).any fun n => args.contains ("unobserved-repeat:" ++ n)

def required (args : List String) (p : Pool) (a : Body) (r : Receiver) : Option (List String) := do
  if r.permitted args p a then
    return (← r.names p a).map ("pure:" ++ ·)
  guard (cached args p r)
  return ["unobserved-repeat:" ++ (← cacheKey p r)]

-- A first successful miss may update the state and history. Only
-- the second evaluation on the taken arm has to be a silent hit.
def Hit (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s log t hist, scalar p vm l (.live (put s s.self) log) = .live t hist →
    ∃ u v, t = put u v ∧ (v.truth → scalar p vm l (.live (put u u.self) hist) = .live t hist)

def Premise (args : List String) (p : Pool) (a : Body) (vm : Runtime H) (r : Receiver) : Prop :=
  if direct r then True
  else if r.permitted args p a then Replay.Frame.Laws args p a vm
  else cached args p r ∧ ∃ e l, r.base = .self e ∧ r.calls = [l] ∧ Hit p vm l

theorem localValue (ok : direct q) : Same p vm s log q := by
  rintro t hist done
  obtain ⟨base,xs⟩ := q
  cases base <;> simp only [direct,List.isEmpty_iff] at ok <;> try contradiction
  · subst xs
    cases done
    exact ⟨s,s.self,rfl,fun _ => rfl⟩
  · subst xs
    obtain ⟨v,h,rfl,rfl⟩ := (Replay.local_load _ _ _ _).mp done
    exact ⟨s,v,rfl,fun _ => (Replay.local_load _ _ _ _).mpr ⟨v,h,rfl,rfl⟩⟩

theorem pureValue (laws : Replay.Frame.Laws args p a vm) (allowed : q.permitted args p a) :
    Same p vm s log q := by
  intro t hist done
  have read : run (scalar p vm) q.first (.live s log) = .live t hist := by
    simpa [run,Receiver.first,along,first] using done
  obtain ⟨v,rfl,rfl,back⟩ := Replay.Frame.replay laws allowed read
  refine ⟨s,v,rfl,fun _ => ?_⟩
  simpa [run,Receiver.again,along,again,Replay.Frame.onStack] using back s.stack

theorem sound (ok : Premise args p a vm q) : Same p vm s log q := by
  unfold Premise at ok
  split at ok
  · exact localValue (by assumption)
  split at ok
  · exact pureValue ok (by assumption)
  obtain ⟨_,e,l,h,k,hit⟩ := ok
  simp only [Same,first,again,h,k,Input.first,Input.next]
  exact hit s log

end Site.Exec.Repeat

namespace Site.Exec.Answer.Rebuild
open Flow Flow.Machine
variable {H : Type} {p : Pool} {vm : Runtime H} {args : List String}
  {a : Body} {r : Rebuild} {s : State H} {log : History}

def required (r : Rebuild) (args : List String) (p : Pool) (a : Body) : Option (List String) :=
  match r with
  | .read q => Repeat.required args p a q
  | .literal src l =>
    if src.allowed args p && decide (Methods.constant p l = some (.bool true)) then
      some [src.condition]
    else none

def Premise (r : Rebuild) (args : List String) (p : Pool) (a : Body) (vm : Runtime H) : Prop :=
  match r with
  | .read q => Repeat.Premise args p a vm q
  | .literal src l => src.named p ∧ Methods.constant p l = some (.bool true) ∧ Returns p vm src

def Same (r : Rebuild) (p : Pool) (vm : Runtime H) (s : State H) (log : History) :=
  ∀ t hist, along p vm r.first (.live s log) = .live t hist →
    ∃ u v, t = put u v ∧
      (v.truth → along p vm r.again (.live u hist) = .live t hist)

theorem sound (ok : r.Premise args p a vm) : r.Same p vm s log := by
  cases r with
  | read q => exact Repeat.sound (q := q) ok
  | literal src l =>
    obtain ⟨auth,const,law⟩ := ok
    intro t hist done
    obtain ⟨b,tail,eq⟩ := Answer.exact auth law done
    let u := {t with stack := tail}
    have z : t = put u (.bool b) := by simp [u,put,← eq]
    refine ⟨u,_,z,?_⟩
    intro yes
    cases b
    · contradiction
    · rw [z]
      exact Replay.inert const

end Site.Exec.Answer.Rebuild
