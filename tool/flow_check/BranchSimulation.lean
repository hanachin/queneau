import BranchRows

/-! Each frame uses one of three proven step relations. Conditions may
    depend on the actual state at a visit. Projecting earlier marks only
    changes the log, so the entry checker supplies them for any log. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps

def Prior (m : Nat) (args : List String) (p : Pool) (a b : Body) (w : Plan) (extra : List Nat) :=
  (extra = [] ∧ Pair m args p a b w) ∨ Jumps.Checked ⟨m,args,p⟩ a b w extra

structure Matched (m : Nat) (args : List String) (a b : Image)
    (maps : Maps) (ma mb : Masks) : Prop where
  pool : a.pool = b.pool
  size : a.bodies.size = b.bodies.size
  bodies : ∀ i,
    (ma i = [] ∧ Prior m args a.pool (atIndex a i) (atIndex b i) (maps i) (mb i)) ∨
    Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) (maps i) (ma i) (mb i)

variable {H : Type} {m : Nat} {args : List String} {a b : Image} {maps : Maps}
  {ma mb mask : Masks} {host : Host H} {x y : Process H} {i : Nat}

theorem Matched.connections (h : Matched m args a b maps ma mb) : Connections a b maps := by
  refine ⟨h.pool,h.size,?_⟩
  intro i
  rcases h.bodies i with ⟨_,⟨_,pair⟩ | old⟩ | fresh
  · exact pair.frameMap
  · exact old.frames
  · exact fresh.frames

def Silent (a : Image) (host : Host H) (mask : Masks) (x : Process H) :=
  ∀ i {pc r s log}, Jumps.Reaches a host mask x (here i r pc s log) → (mask i).contains pc →
    if isTest (atIndex a i) pc then
      ∀ v tail, s.stack = v :: tail → v.truth →
        (host.vm i).interrupt {s with stack := tail} = .ok {s with stack := tail}
    else (host.vm i).interrupt s = .ok s

def Demands (args : List String) (a : Image) (maps : Maps) (host : Host H) (x : Process H) :=
  ∀ i (p : Point), p ∈ maps i → ∀ t, (∃ n rest log, Stack.run a host n x = here i rest p.x t log) →
    ∀ log, Need args a.pool (host.vm i) t log p.part ∧ localOnly (host.router.allow a.pool i) p.part

theorem Silent.tests (quiet : Silent a host mask x)
    (only : ∀ p ∈ mask i, isTest (atIndex a i) p) : QuietAt a host mask x i := by
  intro pc r s log v tail seen mem stack yes
  have h := quiet i seen mem
  rw [if_pos (only pc (List.contains_iff_mem.mp mem))] at h
  exact h v tail stack yes

theorem Silent.jumps (quiet : Silent b host mb y)
    (old : Prior m args a.pool (atIndex a i) (atIndex b i) (maps i) (mb i)) :
    IdleAt b host mb y i := by
  intro pc r s log seen mem
  have h := quiet i seen mem
  rcases old with ⟨off,_⟩ | checked
  · simp [off] at mem
  have no : ¬ isTest (atIndex b i) pc := by
    intro test
    obtain ⟨op,dst,read,jump⟩ := checked.extras mem
    obtain ⟨u,branch,_⟩ := test_has_target test
    rw [read] at branch
    cases branch
    have bad := congrArg Label.opcode (forward_ok jump).2.1
    exact (by decide : ¬ "branchif" = "jump") bad
  rwa [if_neg no] at h

private theorem lift (a : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (only : ∀ p ∈ mask i, isTest (atIndex a i) p) :
    Embeds a.pool (service host i) (atIndex a i)
      (fun l => host.router.allow a.pool i l && visible l)
      (projected a host mask) (Process.mk i rest) := by
  intro pc s log op read yes
  obtain ⟨allow,showOp⟩ := Bool.and_eq_true_iff.mp yes
  have off : (mask i).contains pc = false := by
    apply Bool.eq_false_iff.mpr
    intro mem
    obtain ⟨dst,branch,_⟩ := test_has_target (only pc (List.contains_iff_mem.mp mem))
    rw [read] at branch
    cases branch
    contradiction
  exact visibleStep off read allow

theorem simulation (h : Matched m args a b maps ma mb)
    (entry : Together maps x y) (demands : Demands args a maps host x)
    (ca : ∀ j, ControlsAt a host j) (cb : ∀ j, ControlsAt b host j)
    (qa : Silent a host ma x) (qb : Silent b host mb y) :
    Sync (projected a host ma) (projected b host mb) (Together maps) x y := by
  apply syncFrom h.connections entry
  intro i j k l r s log rest eq before after
  have need : ∀ p ∈ maps i, p.x = j → Need args a.pool (host.vm i) s log p.part ∧
      localOnly (host.router.allow a.pool i) p.part := by
    intro p mem heq
    subst j
    obtain ⟨n,hist,hit⟩ := before.actual_state
    exact demands i p mem s ⟨n,l,hist,hit⟩ log
  rcases h.bodies i with ⟨off,prior⟩ | cut
  · have controls : Controls b host := fun n label ok => cb n label (Bool.or_eq_true_iff.mpr (.inl ok))
    exact checkedProgress h.connections controls (qb.jumps prior) rest off prior need eq after
  obtain ⟨t,mem,rfl,rfl,valid⟩ := cut.point eq
  obtain ⟨pre,pass⟩ := need t mem rfl
  rcases valid with ⟨off,off',protectedSteps,checked⟩ | ⟨c,u,v,part,code⟩
  · cases Exec.point (rt := service host i) (s := s) (log := log) cut.frames.closed
        checked pre (both pass protectedSteps) with
    | missing hx hy => exact regular h.connections rest off off' (.inr ⟨hx,hy⟩)
    | shared hx hy same dst cont =>
      exact regular h.connections rest off off' (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [left.embed (lift a host i l cut.facts.2.1)]
      rw [h.pool] at right
      rw [right.embed (lift b host i r cut.facts.2.2.1)]
      exact ⟨rest,aligned⟩
  · rw [part] at pre pass
    exact call h.connections (ca i) (cb i) (qa.tests cut.facts.2.1) (qb.tests cut.facts.2.2.1)
      rest before after code pre pass

-- Even before assuming silence, the mask can hide at most one poll
-- with the exact live stack. It cannot hide a call, throw, return or
-- handler entry. In an elision frame it can only select branchif.
def PollOnly (a : Image) (host : Host H) (i pc : Nat) :=
  (∃ op dst, fetch (atIndex a i) pc = some op ∧ op.dest = some dst ∧ pc < dst ∧
    dst ≤ (atIndex a i).size ∧ (op.label = plain "branchif" ∨ op.label = plain "jump")) ∧
  ∀ rest s log, emitted a host (here i rest pc s log) = [] ∨
    emitted a host (here i rest pc s log) = [.poll s.stack]

private theorem localMark {pc : Nat} {op : Op} (read : fetch (atIndex a i) pc = some op)
    (pass : host.router.allow a.pool i op.label)
    (rest : List (Saved H)) (s : State H) (log : History) :
    emitted a host (here i rest pc s log) = [] ∨ emitted a host (here i rest pc s log) = [.poll s.stack] := by
  simp only [emitted,here,relog,Stack.advance,read,pass,if_true,tick,service]
  generalize e : (step a.pool (host.vm i) op.label s).2 = move
  have kept : ∀ h, (action (atIndex a i) op h move).history = h := by
    intro h
    cases move with
    | take => rfl
    | stop out => cases out <;> rfl
  simp only [kept,record]
  split <;> simp [step]

theorem testOnly {pc : Nat} (ca : ControlsAt a host i) (test : isTest (atIndex a i) pc) :
    PollOnly a host i pc := by
  obtain ⟨dst,read,lo,hi⟩ := test_has_target test
  refine ⟨⟨_,dst,read,rfl,by omega,Nat.le_of_lt hi,.inl rfl⟩,?_⟩
  exact localMark read (ca (plain "branchif") (by decide))

theorem jumpOnly {pc : Nat} {op : Op} {dst : Nat} (control : ControlsAt b host i)
    (read : fetch (atIndex b i) pc = some op)
    (jump : forward (atIndex b i) pc op = some dst) : PollOnly b host i pc := by
  obtain ⟨_,label,dest,lo,hi⟩ := forward_ok jump
  refine ⟨⟨_,dst,read,dest,lo,hi,.inr label⟩,?_⟩
  apply localMark read
  rw [label]
  exact control _ (by decide)

theorem Matched.onlyPoll (h : Matched m args a b maps ma mb)
    (ca : ∀ i, ControlsAt a host i) (cb : ∀ i, ControlsAt b host i) :
    (∀ i pc, pc ∈ ma i → PollOnly a host i pc) ∧ (∀ i pc, pc ∈ mb i → PollOnly b host i pc) := by
  constructor
  · intro i pc mem
    rcases h.bodies i with ⟨empty,_⟩ | fresh
    · simp [empty] at mem
    exact testOnly (ca i) (fresh.facts.2.1 pc mem)
  · intro i pc mem
    rcases h.bodies i with ⟨_,⟨empty,_⟩ | checked⟩ | fresh
    · simp [empty] at mem
    · obtain ⟨op,dst,read,jump⟩ := checked.extras (List.contains_iff_mem.mpr mem)
      exact jumpOnly (cb i) read jump
    · exact testOnly (cb i) (fresh.facts.2.2.1 pc mem)

end Site.Exec.Elision
