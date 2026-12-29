import FrameFile

/-! Record the inputs of retained operations when a frame proof is
    combined with a per-visit contract. The execution is always the
    original Frames.advance, including both edges of opt_new and the
    lexical environment of this activation. A contract has its own
    observation inside the checked interval. It cannot change any
    transition, saved PC, side effect, poll or handler. -/
namespace Site.Exec.Frames.Trace
open Flow Flow.Machine Stack

abbrev Mask := Nat → Nat → Bool

variable {H : Type} {a b : Image} {u : Engine H} {maps : Maps} {left right : Mask}

def interior (side : Bool) (pc : Nat) (t : Point) :=
  match t.part with
  | .law _ _ x y =>
    if side then decide (t.x ≤ pc ∧ pc < x) else decide (t.y ≤ pc ∧ pc < y)
  | _ => false

def mask (plans : Maps) (side : Bool) : Mask :=
  fun i pc => (plans i).any (interior side pc)

def insideLaw (m : Mask) (x : Process H) :=
  match x.top.place with
  | .pc pc _ => m x.index pc
  | _ => false

def drive (a : Image) (u : Engine H) (m : Mask) (x : Run H) : Run H :=
  let y := Frames.advance a u x
  (y.1,if insideLaw m x.1 then x.2 else y.2)

-- Even a completely incorrect mask cannot choose an edge or hide a
-- poll in the history. All hypotheses below refer to unmodified runs.
theorem actual (m : Mask) (n : Nat) {x y : Run H} (same : x.1 = y.1) :
    (walk (drive a u m) n x).1 = (walk (Frames.advance a u) n y).1 := by
  induction n generalizing x y with
  | zero => exact same
  | succ n ih =>
    apply ih
    obtain ⟨l,xs⟩ := x
    obtain ⟨r,ys⟩ := y
    change l = r at same
    subst r
    obtain ⟨i,rest,place,log⟩ := l
    cases place <;> simp only [drive,Frames.advance] <;> first | split <;> rfl | rfl

theorem embeds (a : Image) (u : Engine H) (m : Mask) (i : Nat)
    (rest : List (Saved H)) (visits : Journal H) :
    Embeds a.pool (withParent (u.parent i) (service u.host i)) (atIndex a i)
      localOp (drive a u m) (embed i rest visits) := by
  intro pc s log op here yes
  unfold drive
  rw [Frames.embeds a u i rest visits _ _ _ _ here yes]
  simp [embed]

-- Unchanged, retained operations include calls, writes to captured
-- variables, allocations, and operations with events. Record the
-- entire incoming state, not just the arguments of a call.
theorem retained {i x : Nat} {op : Op} {rest : List (Saved H)} {s : State H}
    {log : History} {vs : Journal H} (found : fetch (atIndex a i) x = some op)
    (kept : left i x = false) (external : localOp op.label = false) :
    (drive a u left (embed i rest vs ⟨.pc x s,log⟩)).2 = (i,op.label,s,log) :: vs := by
  simp [drive,insideLaw,embed,Frames.advance,found,kept,external]

def Progress (a b : Image) (u : Engine H) (plans : Maps) (x y : Run H) :=
  ∃ n m, 0 < n ∧ 0 < m ∧ Related plans
    (walk (drive a u (mask plans true)) n x) (walk (drive b u (mask plans false)) m y)

-- The existing move proof can traverse only event-free local operations
-- and the retained leave. Both instances embed without restrictions on
-- the external router, even if it tries to intercept swap.
theorem transit (conn : Connections a b maps) {i j k : Nat}
    {l r : List (Saved H)} (pending : Pending maps l r) (visits : Journal H)
    (keep : mask maps true i j = false ∧ mask maps false i k = false)
    {s : State H} {log : History}
    (t : Transit a.pool (withParent (u.parent i) (service u.host i))
      (atIndex a i) (atIndex b i) (links (maps i)) localOp j k s log) :
    Progress a b u maps (embed i l visits ⟨.pc j s,log⟩) (embed i r visits ⟨.pc k s,log⟩) := by
  cases t with
  | missing hx hy =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,drive,embed,Frames.advance,hx,hy,ite_self]
    exact ⟨⟨pending,.done⟩,rfl⟩
  | @shared x y hx hy same dst fall =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,drive,embed,insideLaw,keep.1,keep.2,Frames.advance,hx,hy]
    exact ⟨execute_pair conn pending hx hy same dst fall s log,by simp [same]⟩
  | localSteps hop =>
    obtain ⟨n,m,_,_,hn,hm,lhs,rhs,aligned⟩ := hop
    refine ⟨n,m,hn,hm,?_⟩
    rw [conn.pool] at rhs
    rw [lhs.embed (embeds a u _ i l visits),rhs.embed (embeds b u _ i r visits)]
    exact ⟨⟨pending,aligned⟩,rfl⟩

-- Discharge the lift of a straight-line law one original instruction
-- at a time. The interpreter handles the exceptional edge immediately.
def plainPath (ls : List Label) := ls.all (fun l => l.opcode != "opt_new")

private theorem bound {x : Body} {ls : List Label} {i j : Nat} {rows : List Handler}
    (h : straight x rows j i ls) : i ≤ j := by
  induction ls generalizing i with
  | nil => simp [straight] at h; omega
  | cons l ls ih =>
    have := ih (Bool.and_eq_true_iff.mp h).2
    simp only [nextPC] at this
    omega

-- Only actual calls can be routed. A contract that includes a literal
-- or a local read owes no routing premise for that operation.
def inlineAt (u : Engine H) (p : Pool) (i : Nat) (l : Label) :=
  !GuardFlow.hasCall l || u.host.router.allow p i l

theorem follow {i start stop : Nat} {ls : List Label} {rows : List Handler}
    (found : straight (atIndex a i) rows stop start ls)
    (covered : ∀ pc, start ≤ pc → pc < stop → left i pc)
    (noNew : plainPath ls) (allowed : ls.all (inlineAt u a.pool i))
    (rest : List (Saved H)) (visits : Journal H) (s : State H) (log : History) :
    ∃ n, (ls ≠ [] → 0 < n) ∧
      walk (drive a u left) n (embed i rest visits ⟨.pc start s,log⟩) =
      embed i rest visits (resume rows stop (along a.pool (reading (u.parent i) (u.host.vm i))
        ls (.live s log))) := by
  induction ls generalizing start s log with
  | nil =>
    simp [straight] at found
    subst start
    exact ⟨0,by simp,rfl⟩
  | cons z zs ih =>
    simp only [straight,Bool.and_eq_true,decide_eq_true_eq] at found
    simp only [plainPath,List.all_cons,Bool.and_eq_true,bne_iff_ne] at noNew
    simp only [List.all_cons,Bool.and_eq_true] at allowed
    have route := allowed.1
    unfold inlineAt at route
    let next := nextPC ⟨z,start,none⟩
    have small : start < next := by simp [next,nextPC]; omega
    have le : next ≤ stop := bound found.2
    have muted := covered start (Nat.le_refl _) (Nat.lt_of_lt_of_le small le)
    let act := scalar a.pool (reading (u.parent i) (u.host.vm i)) z (.live s log)
    have one : drive a u left (embed i rest visits ⟨.pc start s,log⟩) =
        embed i rest visits (resume rows next act) := by
      simp only [drive,insideLaw,embed,muted,if_true,Frames.advance,found.1.1,execute,
        beq_eq_false_iff_ne.mpr noNew.1,route,if_neg Bool.false_ne_true,
        tick,service,withParent,act,scalar]
      cases (Flow.Machine.step a.pool (reading (u.parent i) (u.host.vm i)) z s).2 <;>
        simp [action,found.1.2,resume,next]
    change ∃ n, _ ∧ _ = embed i rest visits
      (resume rows stop (along a.pool (reading (u.parent i) (u.host.vm i)) zs act))
    cases ha : act with
    | stop v e =>
      refine ⟨1,by simp,?_⟩
      rw [walk,one,ha,stopped]; rfl
    | live t e =>
      obtain ⟨n,_,done⟩ := ih found.2
        (fun pc h => covered pc (Nat.le_trans (Nat.le_of_lt small) h)) noNew.2 allowed.2 t e
      refine ⟨n+1,by simp,?_⟩
      rw [walk,one,ha]
      exact done

-- From paired progress at every live PC, propagate it through any
-- number of call, pop, rescue, ensure and retry transitions.
def Synchronized (a b : Image) (u : Engine H) (maps : Maps) :=
  Sync (drive a u (mask maps true)) (drive b u (mask maps false)) (Related maps)

theorem sync (conn : Connections a b maps) {x y : Run H} (entry : Related maps x y)
    (next : ∀ n i l r j k s log visits, Pending maps l r → links (maps i) j k →
      (walk (Frames.advance a u) n x).1 = ⟨i,l,⟨.pc j s,log⟩⟩ →
      Progress a b u maps (embed i l visits ⟨.pc j s,log⟩) (embed i r visits ⟨.pc k s,log⟩)) :
    Synchronized a b u maps x y := by
  apply synchronize entry
  rintro ⟨p,v⟩ ⟨q,w⟩ ⟨n,seen⟩ ⟨together,eq⟩
  change v = w at eq
  subst w
  change Together maps p q at together
  obtain @⟨i,l,r,_,_,rest,t⟩ := together
  cases t with
  | @pc j k s log pc =>
    apply next n i l r j k s log v rest pc
    rw [← actual (mask maps true) n (x := x) rfl,seen]
  | @trap ls rs token s log rows =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,drive,Frames.advance,Stack.advance,ite_self]
    generalize left : ls.find? _ = first
    generalize right : rs.find? _ = second
    have picked := catching rows (u.host.reason i token s)
    rw [left,right] at picked
    cases picked with
    | none =>
      cases u.host.pop i token s with
      | ok => exact ⟨⟨rest,.done⟩,rfl⟩
      | error pair => cases pair; exact ⟨⟨rest,.trap rows⟩,rfl⟩
    | some row => exact ⟨enter_pair conn u.host rest row token s log,rfl⟩
  | @done out log =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    cases rest with
    | nil => exact ⟨⟨.nil,.done⟩,rfl⟩
    | cons pc tail => exact ⟨⟨tail,resume_pair conn u.host pc out log⟩,rfl⟩

def Returns (a : Image) (u : Engine H) (m : Mask) (x : Run H)
    (i : Nat) (v : Result H) (log : History) (vs : Journal H) :=
  ∃ n, walk (drive a u m) n x = (⟨i,[],⟨.done v,log⟩⟩,vs)

def Inputs (a : Image) (u : Engine H) (m : Mask) (x : Run H) (vs : Journal H) :=
  ∃ n, vs.reverse <:+ (walk (drive a u m) n x).2

private theorem more (m : Mask) (x : Run H) :
    x.2 <:+ (drive a u m x).2 := by
  simp only [drive]
  split
  · exact List.suffix_rfl
  · exact journal_more _

-- The result and poll/unwind trace are those of the original frame
-- machine. The extra fields compare retained inputs, including prefixes
-- of executions which do not return.
structure Agreement (a b : Image) (u : Engine H) (maps : Maps) (x y : Run H) : Prop where
  returns : ∀ i v log, (∃ vs, Frames.Returns a u x i v log vs) ↔
    (∃ vs, Frames.Returns b u y i v log vs)
  diverges : Frames.Diverges a u x ↔ Frames.Diverges b u y
  valid : Frames.Valid a u x ↔ Frames.Valid b u y
  polls : ∀ events, Observes a u x history events ↔ Observes b u y history events
  complete : ∀ i v log vs, Returns a u (mask maps true) x i v log vs ↔
    Returns b u (mask maps false) y i v log vs
  inputs : ∀ vs, Inputs a u (mask maps true) x vs ↔ Inputs b u (mask maps false) y vs

private theorem stop {x : Run H} {i : Nat} {v : Result H} {log : History} (m : Mask) :
    (∃ vs, Frames.Returns a u x i v log vs) ↔ (∃ vs, Returns a u m x i v log vs) := by
  constructor
  · rintro ⟨vs,n,h⟩
    refine ⟨_,n,Prod.ext ?_ rfl⟩
    rw [actual m n (y := x) rfl,h]
  · rintro ⟨vs,n,h⟩
    refine ⟨_,n,Prod.ext ?_ rfl⟩
    rw [← actual m n (x := x) rfl,h]

theorem agreement {x y : Run H} (h : Synchronized a b u maps x y) :
    Agreement a b u maps x y := by
  have complete : ∀ i v log vs, Returns a u (mask maps true) x i v log vs ↔
      Returns b u (mask maps false) y i v log vs := by
    intro i v log vs
    apply Sync.returns h _ rfl rfl
    rintro ⟨p,v⟩ ⟨q,w⟩ ⟨t,eq⟩
    change Together maps p q at t
    change v = w at eq
    subst w
    obtain ⟨pending,aligned⟩ := t
    cases pending <;> cases aligned <;> simp
  have same : ∀ i v log, (∃ vs, Frames.Returns a u x i v log vs) ↔
      (∃ vs, Frames.Returns b u y i v log vs) := by
    intro i v log
    rw [stop (mask maps true),stop (mask maps false) (a := b)]
    exact exists_congr (complete i v log)
  refine ⟨same,?_,?_,?_,complete,Sync.observes h Prod.snd (more _) (more _) (fun _ _ t => t.2)⟩
  · simp only [Frames.Diverges,← not_exists,same]
  · simp only [Frames.Valid,← not_exists,same]
  · have full : Sync (Frames.advance a u) (Frames.advance b u) (fun v w =>
        Together maps v.1 w.1) x y := by
      intro n
      obtain ⟨l,r,hl,hr,related⟩ := h n
      refine ⟨l,r,hl,hr,?_⟩
      change Together maps (walk (Frames.advance a u) l x).1 (walk (Frames.advance b u) r y).1
      rw [← actual (mask maps true) l (x := x) rfl,← actual (mask maps false) r (x := y) rfl]
      exact related.1
    apply Sync.observes full history history_more history_more
    rintro ⟨p,_⟩ ⟨q,_⟩ t
    change Together maps p q at t
    cases t with
    | intro _ eq => exact eq.history

end Site.Exec.Frames.Trace
