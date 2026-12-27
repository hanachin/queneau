import JumpHistory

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
  {mask : Masks} {host : Host H}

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

private theorem transfer {p : Pool} {rt : Services H} {u v : Body} {r : Links}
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

private theorem projected_embeds (b : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (off : mask i = []) :
    Embeds b.pool (service host i) (atIndex b i) (host.router.allow b.pool i)
      (projected b host mask) (Process.mk i rest) := by
  intro pc s log op here yes
  simp only [projected,omitted,off,List.contains_nil,reduceCtorEq,if_false]
  exact embeds b host i rest pc s log op here yes

private def Next (a b : Image) (host : Host H) (maps : Maps) (mask : Masks) (u v : Process H) :=
  ∃ n m, 0 < n ∧ 0 < m ∧
    Together maps (walk (Stack.advance a host) n u) (walk (projected b host mask) m v)

private theorem regular (connected : Connections a b maps) {i j k : Nat} {l r : List (Saved H)}
    {s : State H} {log : History} (rest : Pending maps l r) (off : (mask i).contains k = false)
    (step : (∃ x y, fetch (atIndex a i) j = some x ∧ fetch (atIndex b i) k = some y ∧
      x.label = y.label ∧ targets (links (maps i)) x.dest y.dest ∧
        links (maps i) (nextPC x) (nextPC y)) ∨
      (fetch (atIndex a i) j = none ∧ fetch (atIndex b i) k = none)) :
    Next a b host maps mask ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩ := by
  refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
  rcases step with ⟨x,y,hx,hy,same,dst,cont⟩ | ⟨hx,hy⟩
  · simp only [walk,projected,omitted,off,reduceCtorEq,if_false,Stack.advance,hx,hy,same,
      ← connected.pool]
    split
    · exact ⟨rest,common a.pool (service host i) (connected.bodies i).closed hx hy same dst cont s log⟩
    · exact invoke_pair connected host rest same cont s log
  · simp only [walk,projected,omitted,off,reduceCtorEq,if_false,Stack.advance,hx,hy]
    exact ⟨rest,.done⟩

private theorem relax (connected : Connections a b maps)
    {init : Process H} (control : Controls b host) (idle : Idle b host mask init)
    {i j k : Nat} {l r : List (Saved H)} {s : State H} {log : History}
    (rest : Pending maps l r)
    (ok : Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) (maps i) (mask i))
    (need : ∀ t ∈ maps i, t.x = j → Need args a.pool (host.vm i) s log t.part ∧
        localOnly (host.router.allow a.pool i) t.part)
    (here : links (maps i) j k)
    (reach : ∃ n, walk (projected b host mask) n init = ⟨i,r,⟨.pc k s,log⟩⟩) :
    Next a b host maps mask ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩ := by
  rcases ok.point here with ⟨t,mem,rfl,rfl,off,safe,checked⟩ | row
  · obtain ⟨pre,pass⟩ := need t mem rfl
    cases Exec.point (rt := service host i) (s := s) (log := log) ok.frames.closed
        checked pre (both pass safe) with
    | missing hx hy => exact regular connected rest off (.inr ⟨hx,hy⟩)
    | shared hx hy same dst cont =>
      exact regular connected rest off (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [left.embed (fun pc u history op found yes =>
        embeds a host i l pc u history op found (Bool.and_eq_true_iff.mp yes).1)]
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
  | absent off hx hy => exact regular connected rest off (.inr ⟨hx,hy⟩)
  | common off hx hy same dst cont =>
    exact regular connected rest off (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
  | @transfer x y off hx hy same dst last valid rows =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    have pass := control i x.label last
    simp only [walk,projected,omitted,off,reduceCtorEq,if_false,Stack.advance,hx,hy,← same,
      connected.pool,pass,if_true]
    exact ⟨rest,transfer hx hy same dst last valid rows s log⟩
  | @skip y dst yes found jump linkNext =>
    have move := (skip control yes found jump (visited idle reach yes) r log).1
    have after : ∃ n, walk (projected b host mask) n init = ⟨i,r,⟨.pc dst s,log⟩⟩ := by
      obtain ⟨n,hit⟩ := reach
      exact ⟨n+1,by rw [walk_add,hit]; exact move⟩
    have limits := forward_ok jump
    obtain ⟨n,m,hn,hm,finished⟩ := relax connected control idle rest ok need linkNext after
    refine ⟨n,m+1,hn,Nat.succ_pos _,?_⟩
    rw [walk,move]
    exact finished
termination_by (atIndex b i).size - k
decreasing_by omega

theorem simulation (linked : Matched m args a b maps mask) {x y : Process H}
    (entry : Together maps x y) (need : Stack.Conditions args a maps host x)
    (control : Controls b host) (idle : Idle b host mask y) :
    Sync (Stack.advance a host) (projected b host mask) (Together maps) x y := by
  have connected := linked.connections
  have step : ∀ u v, (∃ n, Stack.run a host n x = u) →
      (∃ k, walk (projected b host mask) k y = v) → Together maps u v →
      Next a b host maps mask u v := by
    rintro u v ⟨n,reach⟩ after eq
    obtain @⟨i,l,r,_,_,rest,top⟩ := eq
    cases top with
    | @pc j k s log entryPC =>
      rcases linked.bodies i with ⟨off,pair⟩ | ok
      · have here : (mask i).contains k = false := by simp [off]
        have obligations := need n i l j s log reach
        cases pair.transit (rt := service host i) entryPC obligations with
        | missing hx hy => exact regular connected rest here (.inr ⟨hx,hy⟩)
        | shared hx hy same dst cont =>
          exact regular connected rest here (.inl ⟨_,_,hx,hy,same,dst,cont⟩)
        | localSteps hop =>
          obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
          refine ⟨n,m,hn,hm,?_⟩
          rw [left.embed (embeds a host i l)]
          rw [connected.pool] at right
          rw [right.embed (projected_embeds b host i r off)]
          exact ⟨rest,aligned⟩
      · exact relax connected control idle rest ok (need n i l j s log reach) entryPC after
    | @trap ls rs v s log rows =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,projected,omitted,reduceCtorEq,if_false,Stack.advance]
      have picked := catching rows (host.reason i v s)
      generalize ls.find? _ = first at *
      generalize rs.find? _ = second at *
      cases picked with
      | none =>
        cases host.pop i v s with
        | ok => exact ⟨rest,.done⟩
        | error pair => cases pair; exact ⟨rest,.trap rows⟩
      | some row => exact enter_pair connected host rest row v s log
    | @done out log =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      cases rest with
      | nil => exact ⟨.nil,.done⟩
      | cons pc tail => exact ⟨tail,resume_pair connected host pc out log⟩
  intro k
  induction k with
  | zero => exact ⟨0,0,Nat.le_refl _,Nat.le_refl _,entry⟩
  | succ k ih =>
    obtain ⟨n,m,hn,hm,eq⟩ := ih
    obtain ⟨u,v,hu,hv,aligned⟩ := step _ _ ⟨n,rfl⟩ ⟨m,rfl⟩ eq
    refine ⟨n+u,m+v,by omega,by omega,?_⟩
    rw [walk_add,walk_add]
    exact aligned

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
  have returns : ∀ i v log, Stack.Returns a host x i v log ↔ Returns b host mask y i v log := by
    intro i v log
    rw [stops]
    apply sync.returns _ rfl rfl
    rintro _ _ ⟨pending,top⟩
    cases pending <;> cases top <;> simp
  have outcome : ∀ i v, (∃ log, Stack.Returns a host x i v log) ↔
      ∃ log, Stack.Returns b host y i v log := by
    intro i v
    simp only [returns,result]
  refine ⟨returns,outcome,?_,?_,?_⟩
  · simp only [Stack.Diverges,← not_exists,outcome]
  · simp only [Stack.Valid,← not_exists,outcome]
  · intro events
    have obs := sync.observes (fun x => x.top.history) Stack.more more
      (fun _ _ h => by obtain ⟨_,eq⟩ := h; exact eq.history) events
    simp only [actual] at obs
    exact obs

end Site.Exec.Jumps
