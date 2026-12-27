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

-- Include each unmatched conditional poll, plus unmatched forward
-- jumps in previously certified frames. Paired polls are absent.
def obligations (a : Image) (left : Bool) (maps : Maps) (mask : Masks) : Masks :=
  fun i => due (atIndex a i) left (maps i) (mask i)

def Silent (a : Image) (host : Host H) (mask owed : Masks) (x : Process H) :=
  ∀ i {pc r s log}, Jumps.Reaches a host mask x (here i r pc s log) → (owed i).contains pc →
    (∀ v tail, s.stack = v :: tail → chosen (atIndex a i) pc v →
        (host.vm i).interrupt {s with stack := tail} = .ok {s with stack := tail}) ∧
    (¬isTest (atIndex a i) pc → (host.vm i).interrupt s = .ok s)

def Demands (args : List String) (a : Image) (maps : Maps) (host : Host H) (x : Process H) :=
  ∀ i (p : Point), p ∈ maps i → ∀ t, (∃ n rest log, Stack.run a host n x = here i rest p.x t log) →
    ∀ log, Need args a.pool (host.vm i) t log p.part ∧ localOnly (host.router.allow a.pool i) p.part

theorem Silent.tests {owed : Masks} (quiet : Silent a host mask owed x) :
    QuietAt a host mask x i (owed i) := by
  intro pc r s log v tail seen mem stack yes
  exact (quiet i seen mem).1 v tail stack yes

theorem Silent.forward {owed : Masks} (quiet : Silent a host mask owed x) :
    Decision.QuietJump a host mask x i (owed i) := by
  intro pc r s log seen marked
  exact (quiet i seen marked).2

theorem Silent.jumps (quiet : Silent b host mb (obligations b false maps mb) y)
    (old : Prior m args a.pool (atIndex a i) (atIndex b i) (maps i) (mb i)) :
    IdleAt b host mb y i := by
  intro pc r s log seen mem
  rcases old with ⟨off,_⟩ | checked
  · simp [off] at mem
  have no : ¬ isTest (atIndex b i) pc := by
    intro test
    obtain ⟨op,dst,read,jump⟩ := checked.extras mem
    obtain ⟨l,u,branch,t,_⟩ := test_has_target test
    rw [read] at branch
    cases branch
    have bad := (forward_ok jump).2.1
    change l = _ at bad
    subst l
    contradiction
  have required : (obligations b false maps mb i).contains pc := by
    simp [obligations,due,List.contains_iff_mem.mp mem,no]
  exact (quiet i seen required).2 no

private theorem lift (a : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (only : ∀ p ∈ mask i, leftMark (atIndex a i) p) : Choice.LocalPath a host mask i rest := by
  intro pc s log op read yes
  obtain ⟨allow,showOp⟩ := Bool.and_eq_true_iff.mp yes
  have off : (mask i).contains pc = false := by
    apply Bool.eq_false_iff.mpr
    intro mem
    rcases Bool.or_eq_true_iff.mp (only pc (List.contains_iff_mem.mp mem)) with test | jump
    · obtain ⟨l,dst,branch,t,_⟩ := test_has_target test
      rw [read] at branch
      cases branch
      simp [visible,t] at showOp
    · rw [read] at jump
      obtain ⟨_,go⟩ := Option.isSome_iff_exists.mp jump
      simp [visible,(forward_ok go).2.1,plain] at showOp
  exact visibleStep off read allow

theorem embedUnmarked (a : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (mask : Masks) (keep : Label → Bool)
    (only : ∀ op, keep op → unmarked (atIndex a i) (mask i) op) :
    Embeds a.pool (service host i) (atIndex a i) (fun l => host.router.allow a.pool i l && keep l)
      (projected a host mask) (Process.mk i rest) := by
  intro pc s log op read yes
  obtain ⟨allow,showOp⟩ := Bool.and_eq_true_iff.mp yes
  have off : (mask i).contains pc = false := by
    apply Bool.eq_false_iff.mpr
    intro mark
    have clear := List.all_eq_true.mp (only op.label showOp) pc (List.contains_iff_mem.mp mark)
    simp [read] at clear
  exact visibleStep off read allow

theorem simulation (h : Matched m args a b maps ma mb)
    (entry : Together maps x y) (demands : Demands args a maps host x)
    (ca : ∀ j, ControlsAt a host j) (cb : ∀ j, ControlsAt b host j)
    (qa : Silent a host ma (obligations a true maps ma) x)
    (qb : Silent b host mb (obligations b false maps mb) y) :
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
  have ha := lift a host i l cut.facts.2.1
  have hb := lift (mask := mb) b host i r fun pc mem =>
    Bool.or_eq_true_iff.mpr (.inl (cut.facts.2.2.1 pc mem))
  rcases valid with ⟨off,off',protectedSteps,checked | other⟩ | ⟨c,u,v,part,code⟩ |
    ⟨q,p,p',endRead,u,v,part,safe,code⟩ |
    ⟨d,u,v,part,safe,code⟩
  · cases Exec.point (rt := service host i) (s := s) (log := log) cut.frames.closed
        checked pre (both pass protectedSteps) with
    | missing hx hy => exact regular h.connections rest off off' (.inr ⟨hx,hy⟩)
    | shared hx hy same dst cont =>
      exact regular h.connections rest off off' (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      let keep := kept (atIndex a i) (atIndex b i) (ma i) (mb i)
      rw [left.embed (embedUnmarked a host i l ma keep fun _ h => (Bool.and_eq_true_iff.mp h).1)]
      rw [h.pool] at right
      rw [right.embed (embedUnmarked b host i r mb keep fun _ h => (Bool.and_eq_true_iff.mp h).2)]
      exact ⟨rest,aligned⟩
  · cases other with
    | absent _ hx hy => exact regular h.connections rest off off' (.inr ⟨hx,hy⟩)
    | common _ hx hy same dst cont =>
      exact regular h.connections rest off off' (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | skip => contradiction
    | @transfer aOp bOp _ hx hy same dst last valid rows =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      have allow := cb i aOp.label (Bool.or_eq_true_iff.mpr (.inl last))
      simp only [walk,projected,omitted,off,off',reduceCtorEq,if_false,Stack.advance,hx,hy,← same,
        h.pool,allow,if_true]
      exact ⟨rest,transfer hx hy same dst last valid rows s log⟩
  · rw [part] at pre pass
    exact call h.connections (ca i) (cb i) qa.tests qb.tests rest before after code pre pass
  · rw [part] at pre pass safe
    exact Choice.sound h.connections (ca i) (cb i) qa.tests qb.tests rest before after code ha hb
      pre (both pass safe)
  · rw [part] at pre pass safe
    exact Decision.sound h.connections ⟨ca,qa.tests,qa.forward⟩ ⟨cb,qb.tests,qb.forward⟩
      rest before after code ha hb pre (both pass safe)

-- Even before assuming silence, the mask can hide at most one poll
-- with the exact live stack. It cannot hide a call, throw, return or
-- handler entry. A synchronized jump may still deliver an interrupt.
def PollOnly (a : Image) (host : Host H) (i pc : Nat) :=
  (∃ op dst, fetch (atIndex a i) pc = some op ∧ op.dest = some dst ∧ pc < dst ∧
    dst ≤ (atIndex a i).size ∧ (tests op.label ∨ op.label = plain "jump")) ∧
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
  obtain ⟨l,dst,read,test,lo,hi⟩ := test_has_target test
  refine ⟨⟨_,dst,read,rfl,by omega,Nat.le_of_lt hi,.inl test⟩,?_⟩
  apply localMark read
  apply ca
  change (terminal l || _) = true
  rcases of_decide_eq_true test with rfl | rfl | rfl <;> rfl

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
    rcases Bool.or_eq_true_iff.mp (fresh.facts.2.1 pc mem) with branch | jump
    · exact testOnly (ca i) branch
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp jump
    obtain ⟨_,read,go⟩ := Option.bind_eq_some_iff.mp found
    exact jumpOnly (ca i) read go
  · intro i pc mem
    rcases h.bodies i with ⟨_,⟨empty,_⟩ | checked⟩ | fresh
    · simp [empty] at mem
    · obtain ⟨op,dst,read,jump⟩ := checked.extras (List.contains_iff_mem.mpr mem)
      exact jumpOnly (cb i) read jump
    · exact testOnly (cb i) (fresh.facts.2.2.1 pc mem)

end Site.Exec.Elision
