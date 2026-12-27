import BodySimulation

/-! Lift one ordinary instruction or a whole straight-line interval to
    the interpreter. Check every fetch and every potential escape PC. -/
namespace Site.Exec
open Flow Flow.Machine

variable {H : Type} {p : Pool} {rt : Services H} {a b : Body} {r : Links}

def targets (r : Links) : Option Nat → Option Nat → Bool
  | none,none => true
  | some x,some y => r x y
  | _,_ => false

private theorem next_target {x y : Option Nat} (dst : targets r x y)
    {i j : Nat} (fall : r i j) : r (x.getD i) (y.getD j) := by
  cases x <;> cases y <;> simp [targets] at dst ⊢ <;> assumption

-- The common case exposes the original operation and both return PCs
-- to machines that can call other ISeqs. Only local rules take a hop.
inductive Transit (p : Pool) (rt : Services H) (a b : Body) (r : Links)
    (allow : Label → Bool) (i j : Nat) (s : State H) (log : History) : Prop where
  | shared {x y} : fetch a i = some x → fetch b j = some y → x.label = y.label →
      targets r x.dest y.dest → r (nextPC x) (nextPC y) → Transit p rt a b r allow i j s log
  | missing : fetch a i = none → fetch b j = none → Transit p rt a b r allow i j s log
  | localSteps : Hop p rt a b r allow i j s log → Transit p rt a b r allow i j s log

variable {allow : Label → Bool}

theorem common (p : Pool) (rt : Services H) (closed : Closed r a b)
    {i j : Nat} {x y : Op} (left : fetch a i = some x) (right : fetch b j = some y)
    (same : x.label = y.label) (dst : targets r x.dest y.dest) (fall : r (nextPC x) (nextPC y))
    (s : State H) (log : History) :
    Aligned r (tick p rt a ⟨.pc i s,log⟩) (tick p rt b ⟨.pc j s,log⟩) := by
  simp only [tick,left,right,same]
  cases (step p rt.vm y.label s).2 with
  | stop e => exact .finish (closed _ _ fall) _ _
  | take k t =>
    simp only [action]
    split
    · exact .pc (next_target dst fall)
    · exact .pc fall

theorem Transit.progress {i j : Nat} {s : State H} {log : History}
    (h : Transit p rt a b r allow i j s log) (closed : Closed r a b) :
    Progress p rt a b r ⟨.pc i s,log⟩ ⟨.pc j s,log⟩ := by
  cases h with
  | shared hx hy l dst fall => exact .one (common p rt closed hx hy l dst fall s log)
  | missing hx hy =>
    apply Progress.one
    simp only [tick,hx,hy]
    exact .done
  | localSteps path => exact path.progress

-- Keep the interrupted state and the exact history. A failure absorbs
-- the rest of the list without fetching another instruction.
inductive Batch (H : Type) where
  | live (s : State H) (log : History)
  | stop (v : Result H) (log : History)
  deriving DecidableEq

def scalar (p : Pool) (vm : Runtime H) (l : Label) : Batch H → Batch H
  | .stop v log => .stop v log
  | .live s log =>
    let out := step p vm l s
    let log' := record log out.1
    match out.2 with
    | .take _ t => .live t log'
    | .stop v => .stop v log'

def resume (rows : List Handler) (pc : Nat) : Batch H → Cursor H
  | .live s log => ⟨.pc pc s,log⟩
  | .stop v log => finish rows log v

def along (p : Pool) (vm : Runtime H) (ls : List Label) (x : Batch H) :=
  ls.foldl (fun t l => scalar p vm l t) x

@[simp] theorem stopped (p : Pool) (vm : Runtime H) (ls : List Label) (v : Result H) (log : History) :
    along p vm ls (.stop v log) = .stop v log := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

def straight (b : Body) (rows : List Handler) (endPC : Nat) : Nat → List Label → Bool
  | i, [] => i == endPC
  | i, l :: rest =>
    let op := Op.mk l i none
    decide (fetch b i = some op ∧ active b (nextPC op) = rows) &&
      straight b rows endPC (nextPC op) rest

private theorem single (p : Pool) (rt : Services H) {i : Nat} {l : Label}
    {rows : List Handler} (found : fetch a i = some ⟨l,i,none⟩)
    (same : active a (nextPC ⟨l,i,none⟩) = rows) (s : State H) (log : History) :
    tick p rt a ⟨.pc i s,log⟩ =
      resume rows (nextPC ⟨l,i,none⟩) (scalar p rt.vm l (.live s log)) := by
  simp only [tick,found,scalar]
  cases (step p rt.vm l s).2 <;> simp [action,same,resume]

theorem following (p : Pool) (rt : Services H) {rows : List Handler} {i j : Nat} {ls : List Label}
    (h : straight a rows j i ls) (ok : ls.all allow) (s : State H) (log : History) :
    ∃ n, (ls ≠ [] → 0 < n) ∧ Path p rt a allow n ⟨.pc i s,log⟩
      (resume rows j (along p rt.vm ls (.live s log))) := by
  induction ls generalizing i s log with
  | nil =>
    simp [straight] at h
    subst i
    exact ⟨0,by simp,.nil⟩
  | cons l ls ih =>
    simp only [straight,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have one := single p rt h.1.1 h.1.2 s log
    change ∃ n, _ ∧ Path _ _ _ _ n _ (resume rows j (along p rt.vm ls (scalar p rt.vm l (.live s log))))
    cases hv : scalar p rt.vm l (.live s log) with
    | stop v e =>
      refine ⟨1,by simp,.cons h.1.1 ok.1 ?_⟩
      rw [one,hv,stopped]
      exact .nil
    | live t e =>
      obtain ⟨n,_,done⟩ := ih h.2 ok.2 t e
      refine ⟨n+1,by simp,.cons h.1.1 ok.1 ?_⟩
      rw [one,hv]
      exact done

theorem straight_progress {i j x y : Nat} {ls rs : Array Label}
    {xs ys : List Handler} (left : straight a xs i x ls.toList)
    (right : straight b ys j y rs.toList) (pos : ls.toList ≠ [] ∧ rs.toList ≠ [])
    (allowed : ls.toList.all allow ∧ rs.toList.all allow)
    (handlers : Rows r xs ys) (link : r i j) {s : State H} {log : History}
    (localEq : run (scalar p rt.vm) ls (.live s log) = run (scalar p rt.vm) rs (.live s log)) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨n,hn,l⟩ := following p rt left allowed.1 s log
  obtain ⟨m,hm,k⟩ := following p rt right allowed.2 s log
  refine ⟨n,m,_,_,hn pos.1,hm pos.2,l,k,?_⟩
  unfold Site.run at localEq
  rw [← Array.foldl_toList,← Array.foldl_toList] at localEq
  unfold along
  rw [localEq]
  cases List.foldl (fun t l => scalar p rt.vm l t) (Batch.live s log) rs.toList with
  | live => exact .pc link
  | stop => exact .finish handlers _ _

end Site.Exec
