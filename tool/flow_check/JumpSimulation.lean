import TraceAgreement

/-! Relate two stacks with a checked scheme per frame. Extra jumps
    cannot starve the other run because every skipped PC increases
    and is bounded by the current ISeq's encoded size. -/
namespace Site.Exec.Jumps
open Flow Flow.Machine Stack

structure Matched (m : Nat) (args : List String) (a b : Image)
    (maps : Maps) (mask : Masks) : Prop where
  pool : a.pool = b.pool
  size : a.bodies.size = b.bodies.size
  bodies : ∀ i, (mask i = [] ∧ Pair m args a.pool (atIndex a i) (atIndex b i) (maps i)) ∨
    Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) (maps i) (mask i)

variable {H : Type} {m : Nat} {args : List String} {a b : Image} {maps : Maps}
  {mask prior : Masks} {host : Host H}

theorem Matched.connections (h : Matched m args a b maps mask) : Connections a b maps := by
  refine ⟨h.pool,h.size,?_⟩
  intro i
  rcases h.bodies i with ⟨_,ok⟩ | ok
  · exact ok.frameMap
  · exact ok.frames

theorem Matched.onlyPoll (h : Matched m args a b maps mask)
    {x : Process H} (control : Controls b host) (idle : Idle b host mask x)
    {n i pc : Nat} {rest : List (Saved H)} {s : State H} {log : History}
    (hit : Stack.run b host n x = ⟨i,rest,⟨.pc pc s,log⟩⟩)
    (yes : (mask i).contains pc) :
    ∃ op dst, fetch (atIndex b i) pc = some op ∧ op.label = plain "jump" ∧
      op.dest = some dst ∧ pc < dst ∧ dst ≤ (atIndex b i).size ∧
      emitted b host (Stack.run b host n x) = [.poll s.stack] ∧
      Stack.run b host (n+1) x = ⟨i,rest,⟨.pc dst s,.poll s.stack :: log⟩⟩ := by
  rcases h.bodies i with ⟨off,_⟩ | ok
  · simp [off] at yes
  obtain ⟨op,dst,found,jump⟩ := ok.extras yes
  obtain ⟨_,label,dest,lo,hi⟩ := forward_ok jump
  have quiet := idle n i rest pc s log hit yes
  refine ⟨op,dst,found,label,dest,lo,hi,?_,?_⟩
  · rw [hit]
    exact (skip control yes found jump quiet rest log).2
  have pass := control i (plain "jump") (by decide)
  unfold plain at pass
  unfold Stack.run at hit ⊢
  rw [walk_add,hit]
  simp only [walk,Stack.advance,found,label,pass,if_true,tick,service,step,Machine.advance,plain,
    quiet,applyEffect,action,dest]
  rfl

theorem transfer {p : Pool} {rt : Services H} {u v : Body} {r : Links}
    {i j : Nat} {x y : Op} (hx : fetch u i = some x) (hy : fetch v j = some y)
    (same : x.label = y.label) (targetsOK : targets r x.dest y.dest)
    (last : terminal x.label) (valid : (x.label.opcode != "jump" || x.dest.isSome))
    (rows : Rows r (active u (nextPC x)) (active v (nextPC y)))
    (s : State H) (log : History) :
    Aligned r (tick p rt u ⟨.pc i s,log⟩) (tick p rt v ⟨.pc j s,log⟩) := by
  simp only [tick,hx,hy,← same]
  generalize x.label = l at last valid ⊢
  obtain ⟨op,e,xs⟩ := l
  simp [terminal] at last
  obtain ⟨rfl,rfl | rfl⟩ := last
  · have stopped : ∃ out, (step p rt.vm ⟨"leave",e,[]⟩ s).2 = .stop out := by
      cases stk : s.stack with
      | nil => simp [step,Machine.advance,stk]
      | cons v tail => cases tail <;> simp [step,Machine.advance,stk]
    obtain ⟨out,eq⟩ := stopped
    rw [eq]
    exact .finish rows _ _
  · cases dst : x.dest <;> simp [dst] at valid
    cases other : y.dest <;> simp [targets,dst,other] at targetsOK
    have jump : (step p rt.vm ⟨"jump",e,[]⟩ s).2 = applyEffect (rt.vm.interrupt s) := rfl
    rw [jump]
    cases rt.vm.interrupt s with
    | ok => simp only [applyEffect,action,dst,other]; exact .pc targetsOK
    | error => exact .finish rows _ _

theorem projected_embeds (b : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (off : mask i = []) :
    Embeds b.pool (service host i) (atIndex b i) (host.router.allow b.pool i)
      (projected b host mask) (Process.mk i rest) := by
  intro pc s log op here yes
  simp only [projected,omitted,off,List.contains_nil,reduceCtorEq,if_false]
  exact embeds b host i rest pc s log op here yes

theorem regular (connected : Connections a b maps) {i j k : Nat} {l r : List (Saved H)}
    {s : State H} {log : History} (rest : Pending maps l r)
    (start : (prior i).contains j = false) (off : (mask i).contains k = false)
    (step : (∃ x y, fetch (atIndex a i) j = some x ∧ fetch (atIndex b i) k = some y ∧
      x.label = y.label ∧ targets (links (maps i)) x.dest y.dest ∧
        links (maps i) (nextPC x) (nextPC y)) ∨
      (fetch (atIndex a i) j = none ∧ fetch (atIndex b i) k = none)) :
    Next a b host maps prior mask ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩ := by
  refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
  rcases step with ⟨x,y,hx,hy,same,dst,cont⟩ | ⟨hx,hy⟩
  · simp only [walk,projected,omitted,start,off,reduceCtorEq,if_false,Stack.advance,hx,hy,same,
      ← connected.pool]
    split
    · exact ⟨rest,common a.pool (service host i) (connected.bodies i).closed hx hy same dst cont s log⟩
    · exact invoke_pair connected host rest same cont s log
  · simp only [walk,projected,omitted,start,off,reduceCtorEq,if_false,Stack.advance,hx,hy]
    exact ⟨rest,.done⟩

def IdleAt (b : Image) (host : Host H) (mask : Masks) (x : Process H) (i : Nat) :=
  ∀ {pc rest s log}, Reaches b host mask x ⟨i,rest,⟨.pc pc s,log⟩⟩ →
    (mask i).contains pc → (host.vm i).interrupt s = .ok s

private theorem relax (connected : Connections a b maps)
    {init : Process H} (control : Controls b host) {i : Nat} (idle : IdleAt b host mask init i)
    {j k : Nat} {l r : List (Saved H)} {s : State H} {log : History}
    (rest : Pending maps l r) (leftOff : prior i = [])
    (ok : Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) (maps i) (mask i))
    (need : ∀ t ∈ maps i, t.x = j → Need args a.pool (host.vm i) s log t.part ∧
        localOnly (host.router.allow a.pool i) t.part)
    (here : links (maps i) j k)
    (reach : ∃ n, walk (projected b host mask) n init = ⟨i,r,⟨.pc k s,log⟩⟩) :
    Next a b host maps prior mask ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩ := by
  have start : (prior i).contains j = false := by simp [leftOff]
  rcases ok.point here with ⟨t,mem,rfl,rfl,off,safe,checked⟩ | row
  · obtain ⟨pre,pass⟩ := need t mem rfl
    cases Exec.point (rt := service host i) (s := s) (log := log) ok.frames.closed
        checked pre (both pass safe) with
    | missing hx hy => exact regular connected rest start off (.inr ⟨hx,hy⟩)
    | shared hx hy same dst cont =>
      exact regular connected rest start off (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [left.embed (fun pc u history op found yes =>
        projected_embeds a host i l leftOff pc u history op found (Bool.and_eq_true_iff.mp yes).1)]
      rw [connected.pool] at right
      have lift : Embeds b.pool (service host i) (atIndex b i)
          (fun label => host.router.allow b.pool i label && retained label)
          (projected b host mask) (Process.mk i r) := by
        intro pc u history op found yes
        obtain ⟨allow,kept⟩ := Bool.and_eq_true_iff.mp yes
        have visible : (mask i).contains pc = false := by
          apply Bool.eq_false_iff.mpr
          intro marked
          obtain ⟨y,dst,got,fwd⟩ := ok.extras marked
          rw [found] at got
          cases got
          simp [retained,(forward_ok fwd).2.1,plain] at kept
        simp only [projected,omitted,visible,reduceCtorEq,if_false]
        exact embeds b host i r pc u history op found allow
      rw [right.embed lift]
      exact ⟨rest,aligned⟩
  cases row with
  | absent off hx hy => exact regular connected rest start off (.inr ⟨hx,hy⟩)
  | common off hx hy same dst cont =>
    exact regular connected rest start off (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
  | @transfer x y off hx hy same dst last valid rows =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    have pass := control i x.label last
    simp only [walk,projected,omitted,start,off,reduceCtorEq,if_false,Stack.advance,hx,hy,← same,
      connected.pool,pass,if_true]
    exact ⟨rest,transfer hx hy same dst last valid rows s log⟩
  | @skip y dst yes found jump linkNext =>
    have move := (skip control yes found jump (idle reach yes) r log).1
    have after : ∃ n, walk (projected b host mask) n init = ⟨i,r,⟨.pc dst s,log⟩⟩ := by
      obtain ⟨n,hit⟩ := reach
      exact ⟨n+1,by rw [walk_add,hit]; exact move⟩
    have limits := forward_ok jump
    obtain ⟨n,m,hn,hm,finished⟩ := relax connected control idle rest leftOff ok need linkNext after
    refine ⟨n,m+1,hn,Nat.succ_pos _,?_⟩
    rw [walk,move]
    exact finished
termination_by (atIndex b i).size - k
decreasing_by omega

-- A body checked by the original point or forward-jump rules can
-- appear in a run whose other frames have left-hand projections.
theorem checkedProgress (connected : Connections a b maps) {init : Process H}
    (control : Controls b host) {i : Nat} (idle : IdleAt b host mask init i)
    {j k : Nat} {l r : List (Saved H)} {s : State H} {log : History}
    (rest : Pending maps l r) (leftOff : prior i = [])
    (body : (mask i = [] ∧ Pair m args a.pool (atIndex a i) (atIndex b i) (maps i)) ∨
      Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) (maps i) (mask i))
    (obligations : ∀ t ∈ maps i, t.x = j → Need args a.pool (host.vm i) s log t.part ∧
        localOnly (host.router.allow a.pool i) t.part)
    (here : links (maps i) j k)
    (after : Reaches b host mask init ⟨i,r,⟨.pc k s,log⟩⟩) :
    Next a b host maps prior mask ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩ := by
  rcases body with ⟨off,pair⟩ | ok
  · have start : (prior i).contains j = false := by simp [leftOff]
    have stop : (mask i).contains k = false := by simp [off]
    cases pair.transit (rt := service host i) here obligations with
    | missing hx hy => exact regular connected rest start stop (.inr ⟨hx,hy⟩)
    | shared hx hy same dst cont =>
      exact regular connected rest start stop (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [left.embed (projected_embeds a host i l leftOff)]
      rw [connected.pool] at right
      rw [right.embed (projected_embeds b host i r off)]
      exact ⟨rest,aligned⟩
  · exact relax connected control idle rest leftOff ok obligations here after

theorem simulation (linked : Matched m args a b maps mask) {x y : Process H}
    (entry : Together maps x y) (need : Stack.Conditions args a maps host x)
    (control : Controls b host) (idle : Idle b host mask y) :
    Sync (Stack.advance a host) (projected b host mask) (Together maps) x y := by
  rw [← unmarked a host]
  apply syncFrom linked.connections entry
  intro i j k l r s log rest here before after
  rw [Reaches,unmarked] at before
  obtain ⟨n,hit⟩ := before
  exact checkedProgress linked.connections control (fun h => visited idle h) rest rfl (linked.bodies i)
    (need n i l j s log hit) here after

structure Agreement (a b : Image) (host : Host H) (mask : Masks) (x y : Process H) : Prop where
  returns : ∀ i v log, Stack.Returns a host x i v log ↔ Returns b host mask y i v log
  outcome : ∀ i v, (∃ log, Stack.Returns a host x i v log) ↔ ∃ log, Stack.Returns b host y i v log
  diverges : Stack.Diverges a host x ↔ Stack.Diverges b host y
  valid : Stack.Valid a host x ↔ Stack.Valid b host y
  observes : ∀ events, Stack.Observes a host x events ↔ Observes b host mask y events

theorem agreement (linked : Matched m args a b maps mask) {x y : Process H}
    (entry : Together maps x y) (need : Stack.Conditions args a maps host x)
    (control : Controls b host) (idle : Idle b host mask y) :
    Agreement a b host mask x y := by
  have sync := simulation linked entry need control idle
  rw [← unmarked a host] at sync
  have h := visibleAgreement sync
  exact ⟨fun i v log => emptyReturns.symm.trans (h.returns i v log),h.outcome,h.diverges,h.valid,
    fun events => emptyObserves.symm.trans (h.observes events)⟩

end Site.Exec.Jumps
