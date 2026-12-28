import BodyBranches
import BodyLaws

/-! Skip a sequence of tests only when every branch falls through on
    the value now on the stack. These paths preserve the complete stack
    and the history. In particular no branch polls for an interrupt. -/
namespace Site.Exec.Skip
open Flow Flow.Machine Site.Fallthrough Contracts
open Site.Predicate (Jump)
variable {H : Type} {p : Pool} {a b : Body} {r : Links} {x y u v : Nat}
  {allow : Label → Bool} {s : State H} {rt : Services H} {m : Nat} {args : List String}

def checkPath (a : Body) (finish : Nat) : Nat → List Jump → Bool
  | start,[] => start == finish
  | start,k::rest =>
    decide (fetch a start = some ⟨plain "dup",start,none⟩) &&
    (Pred.target a (start+1) k).isSome && checkPath a finish (start+3) rest

def letsThrough (allow : Label → Bool) (xs : List Jump) := (xs.flatMap test).all allow

private theorem misses {v : Value} {given : Return} {k : Jump} (fact : given.info.ok v)
    (ok : extendsInfo given k) : branch k.name v = false := by
  cases k with
  | ifTrue => contradiction
  | ifNil =>
    have h := (covers_iff given .nonNil).mp ok v fact
    simp [Jump.name,branch,h.1 rfl]
  | ifFalse =>
    obtain ⟨nn,nf,_⟩ := (covers_iff given .truthy).mp ok v fact
    have neither : v ≠ .nil ∧ v ≠ .bool false := ⟨nn rfl,nf rfl⟩
    cases v <;> simp_all [Jump.name,branch,Value.truth]

theorem through {xs : List Jump} {given : Return} {w : Value} {tail : List Value}
    (rt : Services H) (p : Pool) (s : State H) (log : History)
    (code : checkPath a u x xs) (pass : letsThrough allow xs) (tests : passes given xs)
    (stk : s.stack = w :: tail) (fact : given.info.ok w) :
    ∃ n, Path p rt a allow n ⟨.pc x s,log⟩ ⟨.pc u s,log⟩ := by
  induction xs generalizing x with
  | nil =>
    simp [checkPath] at code
    subst u
    exact ⟨0,.nil⟩
  | cons k rest ih =>
    simp only [checkPath,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at code
    simp only [letsThrough,List.flatMap_cons,test,List.cons_append,List.nil_append,List.all_cons,
      Bool.and_eq_true] at pass
    simp only [passes,List.all_cons,Bool.and_eq_true] at tests
    obtain ⟨⟨dup,dst,found⟩,after⟩ := code
    have skip := misses fact tests.1
    obtain ⟨n,h⟩ := ih after pass.2.2 tests.2
    refine ⟨n+1+1,.cons dup pass.1 ?_⟩
    have d : tick p rt a ⟨.pc x s,log⟩ = ⟨.pc (x+1) (put s w),log⟩ := by
      simp [tick,dup,step,advance,plain,stk,record,action,nextPC,put]
    rw [d]
    have read := Pred.located found
    refine .cons read pass.2.1 ?_
    rw [Pred.jump_tick read]
    simpa [Pred.decideEdge,Predicate.observe,put,skip] using h

def check (a b : Body) (r : Links) (x y u v : Nat) (c : Change) :=
  let l := Op.mk c.call x none
  let k := Op.mk c.call y none
  r u v &&
    decide (fetch a x = some l ∧ fetch b y = some k ∧
      active a (nextPC l) = active a u ∧ active b (nextPC k) = active b v) &&
    checkPath a u (nextPC l) c.left && checkPath b v (nextPC k) c.right

def permits (allow : Label → Bool) (c : Change) :=
  allow c.call && letsThrough allow c.left && letsThrough allow c.right

def need (p : Pool) (vm : Runtime H) (c : Change) :=
  ∀ s t, (step p vm c.call s).2 = .take 0 t →
    ∃ v rest, t.stack = v :: rest ∧ c.given.info.ok v

-- A continuation can have the very same branch label as another
-- projected instruction in this body. A history-preserving interval
-- remains valid under every projection of the log.
def Still (p : Pool) (rt : Services H) (a b : Body) (r : Links)
    (allow : Label → Bool) (x y : Nat) (s : State H) (log : History) :=
  ∃ n m u v, 0 < n ∧ 0 < m ∧ Path p rt a allow n ⟨.pc x s,log⟩ u ∧
    Path p rt b allow m ⟨.pc y s,log⟩ v ∧ Aligned r u v ∧ u.history = log ∧ v.history = log

private theorem noPoll {l : Label} {name : String}
    (matched : ReturnLaw.matchesCall p name l) :
    record log (step p rt.vm l s).1 = log := by
  unfold ReturnLaw.matchesCall at matched
  split at matched <;> first | contradiction | rfl

theorem unchanged {c : Change} (closed : Closed r a b)
    (auth : c.permitted m args p) (ok : check a b r x y u v c) (pass : permits allow c)
    (law : need p rt.vm c) (s : State H) (log : History) :
    Still p rt a b r allow x y s log := by
  simp only [Change.permitted,Bool.and_eq_true] at auth
  obtain ⟨⟨⟨⟨_,matched⟩,left⟩,right⟩,_⟩ := auth
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨edge,op,op',rows,rows'⟩,aCode⟩,bCode⟩ := ok
  simp only [permits,Bool.and_eq_true] at pass
  have clear := noPoll (rt := rt) (s := s) (log := log) matched
  cases go : (step p rt.vm c.call s).2 with
  | stop e =>
    refine ⟨1,1,_,_,by decide,by decide,.cons op pass.1.1 .nil,.cons op' pass.1.1 .nil,?_⟩
    simp only [tick,op,op',go,action,rows,rows',clear]
    refine ⟨.finish (closed _ _ edge) _ _,?_⟩
    cases e <;> exact ⟨rfl,rfl⟩
  | take k t =>
    have zero := Pred.first matched go
    subst k
    obtain ⟨w,tail,stk,h⟩ := law s t go
    let hist := record log (step p rt.vm c.call s).1
    obtain ⟨l,aPath⟩ := through rt p t hist aCode pass.1.2 left stk h
    obtain ⟨n,bPath⟩ := through rt p t hist bCode pass.2 right stk h
    refine ⟨l+1,n+1,⟨.pc u t,hist⟩,⟨.pc v t,hist⟩,Nat.succ_pos _,Nat.succ_pos _,
      .cons op pass.1.1 ?_,.cons op' pass.1.1 ?_,.pc edge,clear,clear⟩
    · simpa [tick,op,go,action] using aPath
    · simpa [tick,op',go,action] using bPath

theorem sound {c : Change} (closed : Closed r a b)
    (auth : c.permitted m args p) (ok : check a b r x y u v c) (pass : permits allow c)
    (law : need p rt.vm c) (s : State H) (log : History) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨n,k,i,j,hn,hk,left,right,paired,_⟩ := unchanged closed auth ok pass law s log
  exact ⟨n,k,i,j,hn,hk,left,right,paired⟩

end Site.Exec.Skip
