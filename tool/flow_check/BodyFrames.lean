import BodyOrigins

/-! Frame invariants on the unbounded machine, including parked
    callers. Returning a value and rethrowing an exception both use
    the same restoration proof. No PC, fuel or stack-depth cutoff. -/
namespace Site.Exec.Stack.Frames
open Flow Flow.Machine Origin

variable {H : Type}

abbrev Fact (H : Type) := Nat → State H → Prop

def Holds (P : State H → Prop) : Move H → Prop
  | .take _ t | .stop (.raised _ t) => P t
  | _ => True

-- Quantify over *all* possible returned states, even if the current
-- call will fail or never return. No precondition on the callee's exit.
def Parked (host : Host H) (F : Fact H) (f : Saved H) :=
  ∀ j (t : State H),
    F f.index (match f.token with
      | none => {f.state with world := t.world}
      | some v =>
        let (locals,world) := host.restore f.index j v f.state t
        {f.state with locals,world})

structure Stable (a : Image) (host : Host H) (initial : Process H) (F : Fact H) : Prop where
  root : ∀ i pc s, initial = start i pc s → F i s
  stack : ∀ i s xs, F i s → F i {s with stack := xs}
  ordinary : ∀ i pc s op, At a host initial i pc s → fetch (atIndex a i) pc = some op →
    host.router.allow a.pool i op.label → F i s →
    Holds (F i) (step a.pool (host.vm i) op.label s).2
  pop : ∀ i v s w t, F i s → host.pop i v s = .error (w,t) → F i t
  handler : ∀ i h, h ∈ rows (atIndex a i) → h.child ≠ 0 → childFrame h → ∀ v s gap, F i s →
    F (h.child-1) ⟨[],#[v],s.self,host.capture i (h.child-1) v s⟩ ∧
    Parked host F ⟨i,h.cont,gap,some v,s⟩
  call : ∀ i pc s op q, At a host initial i pc s → fetch (atIndex a i) pc = some op →
    ¬host.router.allow a.pool i op.label → F i s →
    prepare host.router a.pool (signatures a) i op.label s = some q →
    F q.target q.callee ∧ Parked host F ⟨i,nextPC op,false,none,q.caller⟩

private def Top (a : Image) (F : Fact H) (i : Nat) : Place H → Prop
  | .pc _ s => F i s
  | .trap hs _ s => F i s ∧ ∀ h ∈ hs, h ∈ rows (atIndex a i)
  | .done _ => True

private def Good (a : Image) (host : Host H) (F : Fact H) (x : Process H) :=
  Top a F x.index x.top.place ∧ ∀ f ∈ x.rest, Parked host F f

variable {a : Image} {host : Host H} {initial : Process H} {F : Fact H}
  {i pc : Nat} {s : State H} {rest : List (Saved H)} {log : History}

private theorem pushed {f : Saved H} {p : Cursor H}
    (parked : ∀ g ∈ rest, Parked host F g)
    (ok : Top a F i p.place ∧ Parked host F f) : Good a host F ⟨i,f :: rest,p⟩ := by
  refine ⟨ok.1,?_⟩
  intro g member
  rcases List.mem_cons.mp member with rfl | tail
  · exact ok.2
  · exact parked g tail

private theorem ordinary {op : Op} (proof : Stable a host initial F)
    (input : F i s) (seen : At a host initial i pc s)
    (found : fetch (atIndex a i) pc = some op) (pass : host.router.allow a.pool i op.label) :
    Top a F i (tick a.pool (service host i) (atIndex a i) ⟨.pc pc s,log⟩).place := by
  have fact := proof.ordinary _ _ _ _ seen found pass input
  simp only [tick,found,service]
  cases h : (step a.pool (host.vm i) op.label s).2 with
  | take k t =>
    rw [h] at fact
    exact fact
  | stop r =>
    rw [h] at fact
    cases r with
    | raised => exact ⟨fact,active_rows _ _⟩
    | _ => trivial

private theorem call {op : Op} (proof : Stable a host initial F)
    (parked : ∀ g ∈ rest, Parked host F g) (input : F i s)
    (seen : At a host initial i pc s) (found : fetch (atIndex a i) pc = some op)
    (route : ¬host.router.allow a.pool i op.label) : Good a host F (invoke a host i rest op s log) := by
  simp only [invoke]
  split
  · exact ⟨trivial,parked⟩
  rename_i q made
  split
  · exact ⟨trivial,parked⟩
  exact pushed parked (proof.call i pc s op q seen found route input made)

private theorem handler {h : Handler} (proof : Stable a host initial F)
    (parked : ∀ g ∈ rest, Parked host F g) (input : F i s)
    (member : h ∈ rows (atIndex a i)) (v : Value) : Good a host F (enter a host i rest h v s log) := by
  unfold enter
  split
  · split
    · exact ⟨trivial,parked⟩
    · rename_i ok
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ok
      apply pushed parked
      exact proof.handler i h member ok.2 (by assumption) v _ (decide (s.stack.length < h.sp))
        (proof.stack i s (s.stack.drop (s.stack.length - h.sp)) input)
  · rename_i other
    simp only [handle,if_neg other]
    split
    · exact ⟨trivial,parked⟩
    · exact ⟨proof.stack i s _ input,parked⟩

private theorem restored {f : Saved H} (proof : Stable a host initial F)
    (saved : Parked host F f) (r : Result H) :
    Top a F f.index (back a host i f r log).place := by
  cases r with
  | invalid => trivial
  | raised v s => exact ⟨saved i s,active_rows _ _⟩
  | returned v s =>
    simp only [back]
    split
    · trivial
    · exact proof.stack _ _ _ (saved i s)

private theorem propagate (proof : Stable a host initial F) (x : Process H)
    (reach : ∃ k, Stack.run a host k initial = x) (ok : Good a host F x) :
    Good a host F (Stack.advance a host x) := by
  obtain ⟨i,rest,⟨place,log⟩⟩ := x
  obtain ⟨k,here⟩ := reach
  obtain ⟨top,parked⟩ := ok
  cases place with
  | pc pc s =>
    simp only [Stack.advance]
    split
    · exact ⟨trivial,parked⟩
    rename_i op found
    split
    · exact ⟨ordinary proof top ⟨k,rest,log,here⟩ found (by assumption),parked⟩
    · exact call proof parked top ⟨k,rest,log,here⟩ found (by assumption)
  | trap hs v s =>
    simp only [Stack.advance]
    split
    · split
      · exact ⟨trivial,parked⟩
      · exact ⟨⟨proof.pop i v s _ _ top.1 (by assumption),top.2⟩,parked⟩
    · rename_i h chosen
      exact handler proof parked top.1 (top.2 h (List.mem_of_find?_eq_some chosen)) v
  | done r =>
    cases rest with
    | nil => exact ⟨trivial,parked⟩
    | cons f tail =>
      exact ⟨restored proof (parked f (by simp)) r,fun _ mem => parked _ (List.mem_cons_of_mem _ mem)⟩

theorem invariant (init : Started a initial) (proof : Stable a host initial F)
    (seen : At a host initial i pc s) : F i s := by
  have all (k : Nat) : Good a host F (Stack.run a host k initial) := by
    induction k with
    | zero =>
      obtain ⟨j,x,t,h,_⟩ := init
      rw [h]
      exact ⟨proof.root _ _ _ h,by simp [Stack.run,walk,start]⟩
    | succ k ih =>
      change Good a host F (walk _ (k+1) initial)
      rw [walk_add]
      exact propagate proof _ ⟨k,rfl⟩ ih
  obtain ⟨k,rest,log,reached⟩ := seen
  have ok := all k
  rw [reached] at ok
  exact ok.1

end Site.Exec.Stack.Frames
