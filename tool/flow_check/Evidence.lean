import ScopeWire

/-!
No provider-specific types enter the proof. The caller pins the grants,
the two project versions and the receivers *before* consulting any provider.
A grant is a conditional premise about one normal return. Its truth and
runtime dispatch are not established by the name of a class.
-/
namespace Flow.Scoped.External
open Lean Contracts

structure Grant where
  origin : String
  owner : String
  method : String
  property : String
  deriving DecidableEq, FromJson

structure Target where
  site : Address
  owner : String
  deriving DecidableEq, FromJson

structure Policy where
  ticket : Ticket
  before : String
  after : String
  targets : List Target
  grants : List Grant
  deriving FromJson

structure Bound where
  pending : Pending
  policy : Policy
  pinned : pending.ticket = policy.ticket

structure Source where
  context : String
  grant : Grant
  deriving FromJson

structure Claim where
  site : Address
  before : Source
  after : Source
  deriving FromJson

structure Report where
  ticket : Ticket
  claims : List Claim
  deriving FromJson

def bindPolicy (p : Option Pending) (input : String) : Option Bound := do
  let plan ← p
  let cfg ← ((Json.parse input).bind fromJson? : Except String Policy).toOption
  if pinned : plan.ticket = cfg.ticket then
    guard (cfg.before.length == 64 && cfg.after.length == 64 && cfg.before != cfg.after)
    guard (cfg.targets.map Target.site == plan.conditions.map Question.atCall)
    return ⟨plan,cfg,pinned⟩
  else none

-- An unqualified method name authorizes only the zero-argument case.
-- For forwarding require a shape-specific grant, a matching class and
-- the operand witness from the checker. Validate it again on submission.
def permitted (g : Grant) (site : Address) : Prop :=
  g.method = site.key ∧
    ((site.argc = 0 ∧ (site.flags = 28 ∨ site.flags = 20)) ∨
      (0 < site.argc ∧ (site.flags = 20 ∨ site.flags = 36 ∨ site.flags = 4) ∧ site.forwarded?.map (·.owner) = some g.owner))

instance (g : Grant) (site : Address) : Decidable (permitted g site) := by
  unfold permitted
  infer_instance

-- Both sides must supply the *same* selected grant. The authorization
-- belongs to the user, not to the parser of the external tool's output.
def allowed (cfg : Policy) (r : Claim) : Bool :=
  let g := r.before.grant
  decide (r.before.context = cfg.before ∧ r.after.context = cfg.after ∧
    r.after.grant = g ∧ g ∈ cfg.grants ∧ (⟨r.site,g.owner⟩ : Target) ∈ cfg.targets ∧
    permitted g r.site)

def convert (cfg : Policy) (r : Claim) : Option Answer := do
  guard (allowed cfg r)
  let property ← (parseReturn r.before.grant.property).toOption
  return ⟨r.site,property⟩

theorem origin {cfg r a} (ok : convert cfg r = some a) :
    ∃ g ∈ cfg.grants, (⟨a.atCall,g.owner⟩ : Target) ∈ cfg.targets ∧
      permitted g a.atCall ∧
      r.site = a.atCall ∧ r.before = ⟨cfg.before,g⟩ ∧ r.after = ⟨cfg.after,g⟩ ∧
      parseReturn g.property = .ok a.given := by
  have permitted : allowed cfg r = true := by
    cases h : allowed cfg r with
    | true => rfl
    | false =>
      simp [convert,guard,h] at ok
      contradiction
  cases hp : parseReturn r.before.grant.property with
  | error => simp [convert,guard,permitted,hp,Except.toOption] at ok
  | ok given =>
    simp [convert,guard,permitted,hp,Except.toOption] at ok
    subst a
    simp only [allowed,decide_eq_true_eq] at permitted
    obtain ⟨l,r',both,grant,target,scope⟩ := permitted
    refine ⟨_,grant,target,scope,rfl,?_,?_,hp⟩
    · rw [←l]
    · rw [←r',←both]

-- There is no permissive fallback for an empty, extra, partial or
-- reordered report. Use the exact correspondence of the pending proof.
def verify (b : Bound) (report : Report) : Option (List Answer) := do
  let answers ← report.claims.mapM (convert b.policy)
  guard (authorize b.pending ⟨report.ticket,answers⟩)
  return answers

theorem evidence {cfg claims answers}
    (ok : List.mapM (convert cfg) claims = some answers) :
    ∀ a ∈ answers, ∃ r ∈ claims, convert cfg r = some a := by
  induction claims generalizing answers with
  | nil => simp at ok; simp [ok]
  | cons r rs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,as,hs,rfl⟩ := ok
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,ha⟩
    obtain ⟨q,hq,ok⟩ := ih hs x mem
    exact ⟨_,List.mem_cons_of_mem _ hq,ok⟩

theorem certified {b report answers} (ok : verify b report = some answers) :
    b.policy.ticket = report.ticket ∧
    (∀ a ∈ answers, ∃ r ∈ report.claims, convert b.policy r = some a) ∧
    ∃ x y, IBF.decode b.pending.left = .ok x ∧ IBF.decode b.pending.right = .ok y ∧
      x.literals = y.literals ∧ x.records.length = y.records.length ∧
      ∀ t ∈ (x.records.zip y.records).zipIdx, Agreement x.literals t.1.1 t.1.2 t.2 answers := by
  simp [verify,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨made,permitted⟩ := ok
  obtain ⟨ticket,proof⟩ := discharged permitted
  exact ⟨b.pinned.symm.trans ticket,evidence made,proof⟩

-- A provider cannot answer on behalf of a row proved locally. Each
-- displayed local index is a changed pair from these very images.
theorem internal_record {b report answers} (ok : verify b report = some answers)
    {i} (mem : i ∈ b.pending.internal) :
    b.pending.guards = true ∧ (∀ r ∈ answers, r.atCall.record ≠ i) ∧
    ∃ a c x y, IBF.decode b.pending.left = .ok a ∧ IBF.decode b.pending.right = .ok c ∧
      a.literals = c.literals ∧ a.records[i]? = some x ∧ c.records[i]? = some y ∧
      x ≠ y ∧ GuardIBF.Agreement false a.literals x y := by
  obtain ⟨on,unused,a,c,x,y,ha,hc,pool,hx,hy,diff,localProof⟩ := local_record b.pending.valid mem
  refine ⟨on,?_,a,c,x,y,ha,hc,pool,hx,hy,diff,localProof.sound⟩
  simp [verify,guard,Option.bind_eq_some_iff,authorize] at ok
  intro r h
  obtain ⟨q,within,eq⟩ := requested ok.2.2 r h
  rw [←eq]
  exact unused q within

-- A receipt accounts for every changed record in the same decoded pair.
-- In particular an omitted answer cannot silently drop a changed row.
theorem partition {b report answers} (ok : verify b report = some answers) :
    ∃ a c, IBF.decode b.pending.left = .ok a ∧ IBF.decode b.pending.right = .ok c ∧
      a.literals = c.literals ∧ a.records.length = c.records.length ∧
      ∀ t ∈ (a.records.zip c.records).zipIdx, t.1.1 ≠ t.1.2 →
        (t.2 ∈ b.pending.internal ↔ ∀ r ∈ answers, r.atCall.record ≠ t.2) := by
  obtain ⟨a,c,ha,hc,pool,len,_,_,ids,_⟩ := b.pending.valid
  refine ⟨a,c,ha,hc,pool,len,?_⟩
  intro t within changed
  constructor
  · intro mem
    exact (internal_record ok mem).2.1
  · intro unused
    have permitted := ok
    simp [verify,guard,Option.bind_eq_some_iff,authorize] at permitted
    have missing : ∀ q ∈ b.pending.conditions, q.atCall.record ≠ t.2 := by
      intro q mem
      obtain ⟨r,inside,eq,_⟩ := answered permitted.2.2 q mem
      rw [eq]
      exact unused r inside
    rw [ids]
    exact List.mem_filterMap.mpr ⟨t,within,by rw [if_pos ⟨changed,missing⟩]⟩

-- Every accepted answer refers to a real change, even though its
-- individual method was checked in an isolated copy of the left image.
theorem external_record {b report answers} (ok : verify b report = some answers)
    {r} (mem : r ∈ answers) :
    r.atCall.record ∉ b.pending.internal ∧
    ∃ a c x y, IBF.decode b.pending.left = .ok a ∧ IBF.decode b.pending.right = .ok c ∧
      a.literals = c.literals ∧ a.records[r.atCall.record]? = some x ∧
      c.records[r.atCall.record]? = some y ∧ x ≠ y := by
  refine ⟨fun h => (internal_record ok h).2.1 r mem rfl,?_⟩
  simp [verify,guard,Option.bind_eq_some_iff,authorize] at ok
  obtain ⟨q,inside,eq⟩ := requested ok.2.2 r mem
  obtain ⟨a,c,ha,hc,pool,_,_,_,_,_,real⟩ := b.pending.valid
  obtain ⟨⟨⟨x,y⟩,i⟩,within,req,idx,body,query⟩ := real q inside
  obtain ⟨hx,hy⟩ := List.getElem?_zip_eq_some.mp (List.mk_mem_zipIdx_iff_getElem?.mp within)
  have row : r.atCall.record = i := by rw [← eq]; exact (points query).1.trans idx
  rw [row]
  refine ⟨a,c,x,y,ha,hc,pool,hx,hy,?_⟩
  obtain ⟨_,u,v,_,_,_,_,left,right,diff,_⟩ := body
  change req.index = i at idx
  rw [idx] at left right
  have ex : x = u := Option.some.inj (hx.symm.trans left)
  have bound := (List.getElem?_eq_some_iff.mp hx).1
  have ey : y = v := by simpa [ReturnLaw.isolated,bound] using right
  exact ex ▸ ey ▸ diff

-- Even if the provider is wrong, each authorized answer with arguments
-- names the exact IBF reads and both method definitions we inspected.
theorem arguments {b report answers} (ok : verify b report = some answers)
    {a} (mem : a ∈ answers) (args : 0 < a.atCall.argc) :
    ∃ x y g info, IBF.decode b.pending.left = .ok x ∧ IBF.decode b.pending.right = .ok y ∧
      g ∈ b.policy.grants ∧ g.owner = info.owner ∧ permitted g a.atCall ∧
      a.atCall.forwarded? = some info ∧
      Forward.Valid x y a.atCall.record a.atCall.pc a.atCall.toCall info := by
  have ⟨_,issued,_⟩ := certified ok
  obtain ⟨r,_,converted⟩ := issued a mem
  obtain ⟨g,granted,_,scope,_⟩ := origin converted
  have mapped := (scope.2.resolve_left (fun h => Nat.ne_of_gt args h.1)).2.2
  obtain ⟨info,atCall,owner⟩ := Option.map_eq_some_iff.mp mapped
  simp [verify,guard,Option.bind_eq_some_iff,authorize] at ok
  obtain ⟨q,inQ,eq⟩ := requested ok.2.2 a mem
  obtain ⟨x,y,hx,hy,_,_,_,_,_,_,real⟩ := b.pending.valid
  obtain ⟨_,_,_,_,_,sent⟩ := real q inQ
  refine ⟨x,y,g,info,hx,hy,granted,owner.symm,scope,atCall,?_⟩
  rw [← eq]
  exact forwarded sent (eq ▸ atCall)

theorem actuals {b report answers} (ok : verify b report = some answers)
    {a} (mem : a ∈ answers) (args : 0 < a.atCall.argc) :
    ∃ x y g info, IBF.decode b.pending.left = .ok x ∧ IBF.decode b.pending.right = .ok y ∧
      g ∈ b.policy.grants ∧ g.owner = info.owner ∧ permitted g a.atCall ∧
      a.atCall.forwarded? = some info ∧
      Forward.Delivered x a.atCall.record a.atCall.pc a.atCall.toCall info.toLayout ∧
      Forward.Delivered y a.atCall.record a.atCall.pc a.atCall.toCall info.toLayout := by
  obtain ⟨x,y,g,info,hx,hy,hg,owner,perm,atCall,valid⟩ := arguments ok mem args
  exact ⟨x,y,g,info,hx,hy,hg,owner,perm,atCall,valid.delivered⟩

-- Tie a submitted block premise to both images, the checked child and
-- every transferred input. The premise itself only constrains a normal
-- return of the retained dispatch; it supplies no yield or purity law.
theorem blocks {b report answers} (ok : verify b report = some answers)
    {a child} (mem : a ∈ answers) (given : a.atCall.block? = some child) :
    ∃ x y g info body, IBF.decode b.pending.left = .ok x ∧ IBF.decode b.pending.right = .ok y ∧
      g ∈ b.policy.grants ∧ g.owner = info.owner ∧ permitted g a.atCall ∧
      a.atCall.forwarded? = some info ∧ Call.Child x y a.atCall.record child body ∧
      Forward.Delivered x a.atCall.record a.atCall.pc a.atCall.toCall info.toLayout ∧
      Forward.Delivered y a.atCall.record a.atCall.pc a.atCall.toCall info.toLayout := by
  have submitted := ok
  simp [verify,guard,Option.bind_eq_some_iff,authorize] at submitted
  obtain ⟨q,inQ,eq⟩ := requested submitted.2.2 a mem
  obtain ⟨x,y,hx,hy,_,_,_,_,_,_,real⟩ := b.pending.valid
  obtain ⟨_,_,_,_,_,sent⟩ := real q inQ
  have same := linked sent
  rw [eq] at same
  obtain ⟨size,body,both⟩ := same child given
  obtain ⟨_,_,g,info,hx',hy',granted,owner,perm,atCall,values⟩ := actuals ok mem size
  cases Except.ok.inj (hx.symm.trans hx')
  cases Except.ok.inj (hy.symm.trans hy')
  exact ⟨x,y,g,info,body,hx,hy,granted,owner,perm,atCall,both,values⟩

def submit (bound : Option Bound) (input : String) : Option Nat := do
  let b ← bound
  let report ← ((Json.parse input).bind fromJson? : Except String Report).toOption
  return (← verify b report).length

theorem checked {bound input n} (ok : submit bound input = some n) :
    ∃ b r answers, bound = some b ∧
      (Json.parse input).bind fromJson? = .ok r ∧ verify b r = some answers ∧ answers.length = n := by
  cases bound with
  | none => contradiction
  | some b =>
    cases hr : ((Json.parse input).bind fromJson? : Except String Report) with
    | error => simp [submit,hr,Except.toOption] at ok
    | ok r =>
      simp [submit,hr,Except.toOption,Option.bind_eq_some_iff] at ok
      obtain ⟨as,made,rfl⟩ := ok
      exact ⟨b,r,as,rfl,rfl,made,rfl⟩

end Flow.Scoped.External
