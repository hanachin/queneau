import JumpHistory

/-! Synchronize complete executions when either instruction stream
    has explicitly selected observations. Each frame supplies a proof
    of progress at paired PCs. Shared calls, returns, unwinding, retry
    and entry into a handler use the very same continuation relation.
    The masks never alter machine states or interception of exceptions. -/
namespace Site.Exec.Jumps
open Flow Flow.Machine Stack
variable {H : Type} {a b : Image} {maps : Maps}
  {left right : Masks} {host : Host H}

def Next (a b : Image) (host : Host H) (maps : Maps) (left right : Masks) (u v : Process H) :=
  ∃ n m, 0 < n ∧ 0 < m ∧
    Together maps (walk (projected a host left) n u) (walk (projected b host right) m v)

def Reaches (a : Image) (host : Host H) (mask : Masks) (x u : Process H) :=
  ∃ n, walk (projected a host mask) n x = u

theorem Reaches.actual_state {mask : Masks} {x : Process H} {i rest place log}
    (seen : Reaches a host mask x ⟨i,rest,⟨place,log⟩⟩) :
    ∃ k real, Stack.run a host k x = ⟨i,rest,⟨place,real⟩⟩ := by
  obtain ⟨k,hit⟩ := seen
  rw [actual] at hit
  generalize e : Stack.run a host k x = u at hit
  obtain ⟨_,_,⟨_,real⟩⟩ := u
  cases hit
  exact ⟨k,real,e⟩

theorem Reaches.after {mask : Masks} {x u v : Process H}
    (seen : Reaches a host mask x u) (step : projected a host mask u = v) :
    Reaches a host mask x v := by
  obtain ⟨k,h⟩ := seen
  exact ⟨k+1,by rw [walk_add,h]; exact step⟩

def Progress (a b : Image) (host : Host H) (maps : Maps) (left right : Masks)
    (x y : Process H) :=
  ∀ {i j k l r s log}, Pending maps l r → links (maps i) j k →
    Reaches a host left x ⟨i,l,⟨.pc j s,log⟩⟩ →
    Reaches b host right y ⟨i,r,⟨.pc k s,log⟩⟩ →
    Next a b host maps left right ⟨i,l,⟨.pc j s,log⟩⟩ ⟨i,r,⟨.pc k s,log⟩⟩

theorem syncFrom (connected : Connections a b maps) {x y : Process H}
    (entry : Together maps x y) (pc : Progress a b host maps left right x y) :
    Sync (projected a host left) (projected b host right) (Together maps) x y := by
  have step : ∀ u v, Reaches a host left x u → Reaches b host right y v → Together maps u v →
      Next a b host maps left right u v := by
    rintro u v before after eq
    obtain @⟨i,l,r,_,_,rest,top⟩ := eq
    cases top with
    | pc entryPC => exact pc rest entryPC before after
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

structure VisibleAgreement (a b : Image) (host : Host H) (left right : Masks) (x y : Process H) : Prop where
  returns : ∀ i v log, Returns a host left x i v log ↔ Returns b host right y i v log
  outcome : ∀ i v, (∃ log, Stack.Returns a host x i v log) ↔ ∃ log, Stack.Returns b host y i v log
  diverges : Stack.Diverges a host x ↔ Stack.Diverges b host y
  valid : Stack.Valid a host x ↔ Stack.Valid b host y
  observes : ∀ events, Observes a host left x events ↔ Observes b host right y events

theorem visibleAgreement {x y : Process H}
    (sync : Sync (projected a host left) (projected b host right) (Together maps) x y) :
    VisibleAgreement a b host left right x y := by
  have returns : ∀ i v log, Returns a host left x i v log ↔ Returns b host right y i v log := by
    intro i v log
    rw [stops,stops]
    apply sync.returns _ rfl rfl
    rintro _ _ ⟨pending,top⟩
    cases pending <;> cases top <;> simp
  have outcome : ∀ i v, (∃ log, Stack.Returns a host x i v log) ↔
      ∃ log, Stack.Returns b host y i v log := by
    intro i v
    rw [← result (mask := left), ← result (mask := right)]
    simp only [returns]
  refine ⟨returns,outcome,?_,?_,?_⟩
  · simp only [Stack.Diverges,← not_exists,outcome]
  · simp only [Stack.Valid,← not_exists,outcome]
  · intro events
    have obs := sync.observes (fun x => x.top.history) more more
      (fun _ _ h => by obtain ⟨_,eq⟩ := h; exact eq.history) events
    simp only [actual] at obs
    exact obs

def empty : Masks := fun _ => []

theorem unmarked (a : Image) (host : Host H) : projected a host empty = Stack.advance a host := by
  funext x
  unfold projected omitted
  cases x.top.place <;> rfl

theorem emptyReturns {x : Process H} {i : Nat} {v : Result H} {log : History} :
    Returns a host empty x i v log ↔ Stack.Returns a host x i v log := by
  rw [stops,unmarked]
  rfl

theorem emptyObserves {x : Process H} {events : List Mark} :
    Observes a host empty x events ↔ Stack.Observes a host x events := by
  have same (n : Nat) : visible a host empty x n = (Stack.run a host n x).top.history := by
    have h := congrArg (fun v => v.top.history) (actual a host empty x n)
    rw [unmarked] at h
    exact h.symm
  simp only [Observes,same,Stack.Observes]

end Site.Exec.Jumps
