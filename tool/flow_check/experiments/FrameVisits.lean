import BodyStack

/-! Discharge the hypotheses of the stack theorem for individual runs
    with integer operands. This audit is optional, never a source of
    production rewrites. A timeout, invalid execution or unknown law
    cannot be used to establish the precondition. -/
namespace FrameVisits
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

variable {H : Type} [DecidableEq H] {a b : Image} {host : Host H}
  {m : Nat} {args : List String} {maps : Maps}

def number (p : Site.Pool) (vm : Runtime H) (t : Test) (s : State H) (log : History) :
    Option (PLift (Numeric p vm t s log)) :=
  match s with
  | ⟨.integer i :: rest,locals,self,world⟩ =>
    let base : State H := ⟨rest,locals,self,world⟩
    let order := some (compare i 0)
    let lhs := put (put base (.integer i)) (.integer 0)
    let rhs := put base (.integer i)
    if ok : scalar p vm (send t.op 1) (.live lhs log) = boolean base log (compareZero order t) ∧
        scalar p vm (send t.pred 0) (.live rhs log) = boolean base log (predicate order t) then
      some ⟨⟨.integer i,base,rfl,⟨⟨order,rfl,ok.1,ok.2⟩⟩⟩⟩
    else none
  | _ => none

def discharge (args : List String) (p : Site.Pool) (vm : Runtime H) (s : State H) (log : History) :
    (part : Part) → Option (PLift (Need args p vm s log part))
  | .same | .endPC => some ⟨trivial⟩
  | .law _ (.number _ t) _ _ => number p vm t s log
  | _ => none

def visit (args : List String) (a : Image) (maps : Maps) (host : Host H)
    (x : Process H) : Bool :=
  match x.top.place with
  | .pc pc s => (maps x.index).all fun row =>
    row.x != pc || ((discharge args a.pool (host.vm x.index) s x.top.history row.part).isSome &&
      localOnly (host.router.allow a.pool x.index) row.part)
  | _ => true

def complete : Process H → Bool
  | ⟨_,[],⟨.done (.returned _ _),_⟩⟩ | ⟨_,[],⟨.done (.raised _ _),_⟩⟩ => true
  | _ => false

def check (args : List String) (a : Image) (maps : Maps) (host : Host H) : Nat → Process H → Bool
  | 0, x => complete x
  | n+1, x => complete x || (visit args a maps host x && check args a maps host n (Stack.advance a host x))

def Terminates (a : Image) (host : Host H) (x : Process H) :=
  ∃ i v log, v ≠ .invalid ∧ Stack.Returns a host x i v log

private theorem ended {x : Process H} (closed : complete x) :
    Terminates a host x ∧ ∀ k, visit args a maps host (Stack.run a host k x) := by
  obtain ⟨i,rest,⟨place,log⟩⟩ := x
  cases rest <;> cases place <;> try contradiction
  rename_i r
  have stable (k : Nat) : Stack.run a host k ⟨i,[],⟨.done r,log⟩⟩ = ⟨i,[],⟨.done r,log⟩⟩ := by
    induction k <;> simp [Stack.run,walk,Stack.advance] at * <;> assumption
  exact ⟨⟨i,r,log,by cases r <;> first | contradiction | simp,0,rfl⟩,
    fun k => by rw [stable]; rfl⟩

private theorem every {n : Nat} {x : Process H} (ok : check args a maps host n x) :
    Terminates a host x ∧ ∀ k, visit args a maps host (Stack.run a host k x) := by
  induction n generalizing x with
  | zero => exact ended ok
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with closed | ⟨v,tail⟩
    · exact ended closed
    obtain ⟨⟨i,out,log,good,k,done⟩,all⟩ := ih tail
    refine ⟨⟨i,out,log,good,k+1,done⟩,?_⟩
    intro k
    cases k with
    | zero => exact v
    | succ j => exact all j

theorem conditions {n : Nat} {x : Process H} (ok : check args a maps host n x) :
    Stack.Conditions args a maps host x := by
  intro k i rest pc s log eq t member here
  have h := (every ok).2 k
  rw [eq] at h
  simp only [visit,List.all_eq_true] at h
  have used := h _ member
  simp only [here,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Option.isSome_iff_exists] at used
  obtain ⟨⟨proof,_⟩,pass⟩ := used
  exact ⟨proof.down,pass⟩

-- The trace checker uses only the pre-edit run. The second execution
-- is a consequence of the proof. The independent MRI probe still tests
-- both sides against every observed word and stack.
theorem agreement {i x y n : Nat} {s : State H}
    (linked : LinkedImage m args a b maps)
    (entry : (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (ok : check args a maps host n (Stack.start i x s)) :
    Stack.Agreement a b host (Stack.start i x s) (Stack.start i y s) ∧
    ∃ j v log, v ≠ .invalid ∧ Stack.Returns a host (Stack.start i x s) j v log ∧
      Stack.Returns b host (Stack.start i y s) j v log := by
  have pair := Stack.agreement linked (y := Stack.start i y s)
    ⟨.nil,.pc ((linked.bodies i).optional.2 _ entry)⟩ (conditions ok)
  obtain ⟨j,v,log,good,left⟩ := (every ok).1
  exact ⟨pair,j,v,log,good,left,(pair.returns _ _ _).mp left⟩

theorem binary {i x y n count : Nat} {s : State H} {left right : IBF.Input}
    (accepted : Exec.verify m args left right = .ok (some count))
    (l : Site.readFor args left = .ok (some a)) (r : Site.readFor args right = .ok (some b))
    (entry : (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (ok : check args a (plans m args a b) host n (Stack.start i x s)) :
    Stack.Agreement a b host (Stack.start i x s) (Stack.start i y s) ∧
    ∃ j v log, v ≠ .invalid ∧ Stack.Returns a host (Stack.start i x s) j v log ∧
      Stack.Returns b host (Stack.start i y s) j v log := by
  obtain ⟨a',b',h,k,linked⟩ := linked_image accepted
  rw [l] at h
  rw [r] at k
  cases h
  cases k
  exact agreement linked entry ok

end FrameVisits
