import BodyStack

/-! Invert any visit to an instruction in the unbounded stack machine.
    Static predecessor arguments must account for all non-local entries,
    including return from a method, not just the encoded branch offsets. -/
namespace Site.Exec.Stack.Origin
open Flow Flow.Machine

variable {H : Type}

def At (a : Image) (host : Host H) (initial : Process H) (i pc : Nat) (s : State H) : Prop :=
  ∃ n rest log, Stack.run a host n initial = ⟨i,rest,⟨.pc pc s,log⟩⟩

def entry (b : Body) (pc : Nat) := pc == 0 || (entries b).contains pc
def rows (b : Body) := (table b.frame.handlers.toList).getD []

-- A possible return, even if the callee never returns on this run.
def resumeAt (b : Body) (allow : Label → Bool) (pc : Nat) :=
  (rows b).any (·.cont == pc) ||
    b.code.toList.any fun op => nextPC op == pc && !allow op.label

def reaches (op : Op) (pc : Nat) :=
  nextPC op == pc || op.dest == some pc

def From (a : Image) (host : Host H) (initial : Process H) (i pc : Nat) (t : State H) :=
  let b := atIndex a i
  entry b pc ∨ resumeAt b (host.router.allow a.pool i) pc ∨
    ∃ op ∈ b.code, fetch b op.pc = some op ∧ reaches op pc ∧ host.router.allow a.pool i op.label ∧
      ∃ s k, At a host initial i op.pc s ∧ (step a.pool (host.vm i) op.label s).2 = .take k t

private def Ready (a : Image) (host : Host H) (rest : List (Saved H)) :=
  ∀ f ∈ rest, resumeAt (atIndex a f.index) (host.router.allow a.pool f.index) f.pc

private def Proper (a : Image) (host : Host H) (initial : Process H) (i : Nat) : Place H → Prop
  | .pc pc s => From a host initial i pc s
  | .trap hs _ _ => ∀ h ∈ hs, h ∈ rows (atIndex a i)
  | .done _ => True

private def Valid (a : Image) (host : Host H) (initial x : Process H) :=
  Ready a host x.rest ∧ Proper a host initial x.index x.top.place

variable {a : Image} {host : Host H} {initial : Process H}
  {i : Nat} {s : State H} {log : History} {rest : List (Saved H)}

private theorem saved {f : Saved H} (prior : Ready a host rest)
    (pc : resumeAt (atIndex a f.index) (host.router.allow a.pool f.index) f.pc) :
    Ready a host (f :: rest) := by
  intro x member
  rcases List.mem_cons.mp member with rfl | h
  · exact pc
  · exact prior x h

theorem active_rows (pc : Nat) (b : Body) :
    ∀ h ∈ active b pc, h ∈ rows b := fun _ h => (List.mem_filter.mp h).1

private theorem taken {op : Op} {k : Nat} {t : State H} {pc : Nat}
    (input : At a host initial i pc s) (found : fetch (atIndex a i) pc = some op)
    (allow : host.router.allow a.pool i op.label)
    (move : (step a.pool (host.vm i) op.label s).2 = .take k t) :
    From a host initial i (if k == 0 then op.dest.getD (nextPC op) else nextPC op) t := by
  have pos : op.pc = pc := by simpa using Array.find?_some found
  refine .inr (.inr ⟨op,Array.mem_of_find?_eq_some found,by rw [pos,found],?_,allow,s,k,pos.symm ▸ input,move⟩)
  by_cases zero : k = 0 <;> cases hd : op.dest <;> simp [reaches,hd,zero]

private theorem ordinary {op : Op} {pc : Nat}
    (input : At a host initial i pc s) (found : fetch (atIndex a i) pc = some op)
    (allow : host.router.allow a.pool i op.label) :
    Proper a host initial i
      (tick a.pool (service host i) (atIndex a i) ⟨.pc pc s,log⟩).place := by
  simp only [tick,found,service]
  cases move : (step a.pool (host.vm i) op.label s).2 with
  | take k t => exact taken input found allow move
  | stop r =>
    cases r with
    | raised => exact active_rows _ _
    | _ => trivial

private theorem send {op : Op} (prior : Ready a host rest) (here : op ∈ (atIndex a i).code)
    (route : ¬host.router.allow a.pool i op.label) :
    Valid a host initial (invoke a host i rest op s log) := by
  simp only [invoke]
  split
  · exact ⟨prior,trivial⟩
  split
  · exact ⟨prior,trivial⟩
  rename_i q pc incoming
  refine ⟨saved prior ?_,Or.inl ?_⟩
  · simp only [resumeAt,Bool.or_eq_true,List.any_eq_true]
    exact .inr ⟨op,Array.mem_toList_iff.mpr here,by simp [route]⟩
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.mem_of_getElem? incoming)))

private theorem handler {h : Handler} (prior : Ready a host rest)
    (member : h ∈ rows (atIndex a i)) (v : Value) :
    Valid a host initial (enter a host i rest h v s log) := by
  have ret : resumeAt (atIndex a i) (host.router.allow a.pool i) h.cont := by
    simp only [resumeAt,Bool.or_eq_true,List.any_eq_true]
    exact .inl ⟨h,member,by simp⟩
  unfold enter
  split
  · split
    · exact ⟨prior,trivial⟩
    · exact ⟨saved prior ret,Or.inl (by simp [entry])⟩
  · rename_i other
    simp only [handle,if_neg other]
    split
    · exact ⟨prior,trivial⟩
    · exact ⟨prior,Or.inr (Or.inl ret)⟩

private theorem returned {f : Saved H} (prior : Ready a host (f :: rest)) (r : Result H) :
    Valid a host initial ⟨f.index,rest,back a host i f r log⟩ := by
  refine ⟨fun x mem => prior x (List.mem_cons_of_mem _ mem),?_⟩
  cases r with
  | invalid => trivial
  | raised => exact active_rows _ _
  | returned =>
    simp only [back]
    split
    · trivial
    · exact Or.inr (Or.inl (prior f (by simp)))

private theorem preserved (x : Process H) (reach : ∃ n, Stack.run a host n initial = x)
    (valid : Valid a host initial x) : Valid a host initial (Stack.advance a host x) := by
  obtain ⟨i,rest,⟨place,log⟩⟩ := x
  obtain ⟨n,here⟩ := reach
  obtain ⟨prior,current⟩ := valid
  cases place with
  | pc pc s =>
    simp only [Stack.advance]
    split
    · exact ⟨prior,trivial⟩
    rename_i op found
    split
    · exact ⟨prior,ordinary ⟨n,rest,log,here⟩ found (by assumption)⟩
    · exact send prior (Array.mem_of_find?_eq_some found) (by assumption)
  | trap list v s =>
    simp only [Stack.advance]
    split
    · split
      · exact ⟨prior,trivial⟩
      · exact ⟨prior,current⟩
    · rename_i h found
      exact handler prior (current h (List.mem_of_find?_eq_some found)) v
  | done r =>
    cases rest with
    | nil => exact ⟨prior,current⟩
    | cons f rest => exact returned prior r

def Started (a : Image) (initial : Process H) :=
  ∃ i pc s, initial = start i pc s ∧ entry (atIndex a i) pc

theorem from_visit {pc : Nat} (startOK : Started a initial) (input : At a host initial i pc s) :
    From a host initial i pc s := by
  have all (n : Nat) : Valid a host initial (Stack.run a host n initial) := by
    induction n with
    | zero =>
      obtain ⟨j,x,t,rfl,ok⟩ := startOK
      exact ⟨by simp [Ready,Stack.run,walk,start],Or.inl ok⟩
    | succ n ih =>
      change Valid a host initial (walk _ (n+1) initial)
      rw [walk_add]
      exact preserved _ ⟨n,rfl⟩ ih
  obtain ⟨n,rest,log,h⟩ := input
  have ok := all n
  rw [h] at ok
  exact ok.2

-- Check that the specified labels, newest first, precede this point
-- on *every* path. Stop at ordinary entry, handler or call returns.
-- Never use an assumption about a source instruction on a bypass.
def preceding (b : Body) (allow : Label → Bool) : List Label → Nat → Bool
  | [],_ => true
  | l :: more,pc =>
    !entry b pc && !resumeAt b allow pc &&
      b.code.toList.all fun op => !reaches op pc ||
        (decide (op.label = l) && op.dest.isNone && allow op.label && preceding b allow more op.pc)

def previous (pc : Nat) (l : Label) := pc - (1 + l.operands.length)

private theorem offset {op : Op} {pc : Nat} (dest : reaches op pc) (plain : op.dest.isNone) :
    previous pc op.label = op.pc := by
  simp only [Option.isNone_iff_eq_none] at plain
  simp [reaches,plain,nextPC] at dest
  unfold previous
  omega

inductive Past (a : Image) (host : Host H) (initial : Process H) (i : Nat) :
    List Label → Nat → State H → Prop where
  | nil {pc s} : Past a host initial i [] pc s
  | step {l s t pc k more} :
      (fetch (atIndex a i) (previous pc l)).map Op.label = some l →
      At a host initial i (previous pc l) s → (step a.pool (host.vm i) l s).2 = .take k t →
      Past a host initial i more (previous pc l) s → Past a host initial i (l :: more) pc t

theorem past {ls : List Label} {pc : Nat} (init : Started a initial)
    (input : At a host initial i pc s)
    (cert : preceding (atIndex a i) (host.router.allow a.pool i) ls pc) :
    Past a host initial i ls pc s := by
  induction ls generalizing pc s with
  | nil => exact .nil
  | cons l more ih =>
    simp only [preceding,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at cert
    rcases from_visit init input with e | r | ⟨op,mem,found,dest,_,u,k,before,go⟩
    · simp [e] at cert
    · simp [r] at cert
    have h := cert.2 op (Array.mem_toList_iff.mpr mem)
    simp only [dest,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← h.1.1.1]
    have eq := offset dest h.1.1.2
    refine .step (by rw [eq,found]; rfl) (by rw [eq]; exact before) go ?_
    rw [eq]
    exact ih before h.2

end Site.Exec.Stack.Origin
