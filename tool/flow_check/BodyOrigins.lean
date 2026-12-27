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
-- Only rescue and ensure enter a handler ISeq. Other rows can carry
-- a child reference (e.g. break), but use a continuation in the parent.
def childFrame (h : Handler) := h.kind == 3 || h.kind == 5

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

-- A proof rule for arbitrary PC-indexed invariants. Separate entries
-- keep argument binding, exception entries and resumptions distinct.
abbrev Predicate (H : Type) := Nat → Nat → State H → Prop

-- Keep a witness for the owner of each suspended frame. Unrelated
-- methods cannot initiate a handler or re-enter at a continuation.
def Owner (P : Predicate H) (i : Nat) := ∃ pc s, P i pc s

private def Ready (a : Image) (host : Host H) (P : Predicate H) (rest : List (Saved H)) :=
  ∀ f ∈ rest, Owner P f.index ∧
    resumeAt (atIndex a f.index) (host.router.allow a.pool f.index) f.pc

structure Rules (a : Image) (host : Host H) (initial : Process H) (P : Predicate H) : Prop where
  root : ∀ i pc s, initial = start i pc s → entry (atIndex a i) pc → P i pc s
  resume : ∀ i pc s, Owner P i → resumeAt (atIndex a i) (host.router.allow a.pool i) pc → P i pc s
  child : ∀ i h, Owner P i → h ∈ rows (atIndex a i) → h.child ≠ 0 → childFrame h → ∀ s, P (h.child-1) 0 s
  call : ∀ i pc s op q x, P i pc s → At a host initial i pc s → fetch (atIndex a i) pc = some op →
    ¬host.router.allow a.pool i op.label →
    prepare host.router a.pool (signatures a) i op.label s = some q →
    (entries (atIndex a q.target))[q.ordinal]? = some x → P q.target x q.callee
  edge : ∀ i pc s op k t, At a host initial i pc s → fetch (atIndex a i) pc = some op →
    host.router.allow a.pool i op.label → P i pc s →
    (step a.pool (host.vm i) op.label s).2 = .take k t →
    P i (if k == 0 then op.dest.getD (nextPC op) else nextPC op) t

private def Proper (a : Image) (P : Predicate H) (i : Nat) : Place H → Prop
  | .pc pc s => P i pc s
  | .trap hs _ _ => Owner P i ∧ ∀ h ∈ hs, h ∈ rows (atIndex a i)
  | .done _ => True

private def Valid (a : Image) (host : Host H) (P : Predicate H) (x : Process H) :=
  Ready a host P x.rest ∧ Proper a P x.index x.top.place

variable {a : Image} {host : Host H} {initial : Process H} {P : Predicate H}
  {i : Nat} {s : State H} {log : History} {rest : List (Saved H)}

private theorem saved {f : Saved H} (prior : Ready a host P rest)
    (owner : Owner P f.index) (pc : resumeAt (atIndex a f.index) (host.router.allow a.pool f.index) f.pc) :
    Ready a host P (f :: rest) := by
  intro x member
  rcases List.mem_cons.mp member with rfl | h
  · exact ⟨owner,pc⟩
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

private theorem ordinary (rules : Rules a host initial P) {op : Op} {pc : Nat}
    (prior : P i pc s)
    (input : At a host initial i pc s) (found : fetch (atIndex a i) pc = some op)
    (allow : host.router.allow a.pool i op.label) :
    Proper a P i
      (tick a.pool (service host i) (atIndex a i) ⟨.pc pc s,log⟩).place := by
  simp only [tick,found,service]
  cases move : (step a.pool (host.vm i) op.label s).2 with
  | take k t => exact rules.edge i pc s op k t input found allow prior move
  | stop r =>
    cases r with
    | raised => exact ⟨⟨pc,s,prior⟩,active_rows _ _⟩
    | _ => trivial

private theorem send (rules : Rules a host initial P) {op : Op} {x : Nat}
    (prior : Ready a host P rest) (now : P i x s) (seen : At a host initial i x s)
    (found : fetch (atIndex a i) x = some op)
    (route : ¬host.router.allow a.pool i op.label) :
    Valid a host P (invoke a host i rest op s log) := by
  simp only [invoke]
  split
  · exact ⟨prior,trivial⟩
  rename_i q made
  split
  · exact ⟨prior,trivial⟩
  rename_i pc incoming
  refine ⟨saved prior ⟨x,s,now⟩ ?_,rules.call i x s op q pc now seen found route made incoming⟩
  · simp only [resumeAt,Bool.or_eq_true,List.any_eq_true]
    exact .inr ⟨op,Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found),by simp [route]⟩

private theorem handler (rules : Rules a host initial P) {h : Handler} (prior : Ready a host P rest)
    (owner : Owner P i) (member : h ∈ rows (atIndex a i)) (v : Value) :
    Valid a host P (enter a host i rest h v s log) := by
  have ret : resumeAt (atIndex a i) (host.router.allow a.pool i) h.cont := by
    simp only [resumeAt,Bool.or_eq_true,List.any_eq_true]
    exact .inl ⟨h,member,by simp⟩
  unfold enter
  split
  · split
    · exact ⟨prior,trivial⟩
    · rename_i ok
      refine ⟨saved prior owner ret,rules.child i h owner member ?_ (by assumption) _⟩
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ok
      exact ok.2
  · rename_i other
    simp only [handle,if_neg other]
    split
    · exact ⟨prior,trivial⟩
    · exact ⟨prior,rules.resume _ _ _ owner ret⟩

private theorem returned (rules : Rules a host initial P) {f : Saved H} (prior : Ready a host P (f :: rest)) (r : Result H) :
    Valid a host P ⟨f.index,rest,back a host i f r log⟩ := by
  refine ⟨fun x mem => prior x (List.mem_cons_of_mem _ mem),?_⟩
  cases r with
  | invalid => trivial
  | raised => exact ⟨(prior f (by simp)).1,active_rows _ _⟩
  | returned =>
    simp only [back]
    split
    · trivial
    · exact rules.resume _ _ _ (prior f (by simp)).1 (prior f (by simp)).2

private theorem preserved (rules : Rules a host initial P) (x : Process H) (reach : ∃ n, Stack.run a host n initial = x)
    (valid : Valid a host P x) : Valid a host P (Stack.advance a host x) := by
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
    · exact ⟨prior,ordinary rules current ⟨n,rest,log,here⟩ found (by assumption)⟩
    · exact send rules prior current ⟨n,rest,log,here⟩ found (by assumption)
  | trap list v s =>
    simp only [Stack.advance]
    split
    · split
      · exact ⟨prior,trivial⟩
      · exact ⟨prior,current⟩
    · rename_i h found
      exact handler rules prior current.1 (current.2 h (List.mem_of_find?_eq_some found)) v
  | done r =>
    cases rest with
    | nil => exact ⟨prior,current⟩
    | cons f rest => exact returned rules prior r

def Started (a : Image) (initial : Process H) :=
  ∃ i pc s, initial = start i pc s ∧ entry (atIndex a i) pc

theorem invariant {pc : Nat} (startOK : Started a initial) (rules : Rules a host initial P)
    (input : At a host initial i pc s) : P i pc s := by
  have all (n : Nat) : Valid a host P (Stack.run a host n initial) := by
    induction n with
    | zero =>
      obtain ⟨j,x,t,h,ok⟩ := startOK
      rw [h]
      exact ⟨by simp [Ready,Stack.run,walk,start],rules.root _ _ _ h ok⟩
    | succ n ih =>
      change Valid a host P (walk _ (n+1) initial)
      rw [walk_add]
      exact preserved rules _ ⟨n,rfl⟩ ih
  obtain ⟨n,rest,log,h⟩ := input
  have ok := all n
  rw [h] at ok
  exact ok.2

theorem from_visit {pc : Nat} (startOK : Started a initial) (input : At a host initial i pc s) :
    From a host initial i pc s := by
  apply invariant (P := From a host initial) startOK _ input
  constructor
  · exact fun _ _ _ _ ok => .inl ok
  · exact fun _ _ _ _ ok => .inr (.inl ok)
  · exact fun _ _ _ _ _ _ _ => .inl (by simp [entry])
  · intro _ _ _ _ _ _ _ _ _ _ _ incoming
    exact .inl (Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.mem_of_getElem? incoming))))
  · exact fun _ _ _ _ _ _ seen found allow _ move => taken seen found allow move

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
