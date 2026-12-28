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

-- Only an argument-free send to self in the forms checked by the adapter.
-- Both sides must supply the *same* selected grant. The authorization
-- belongs to the user, not to the parser of the external tool's output.
def allowed (cfg : Policy) (r : Claim) : Bool :=
  let g := r.before.grant
  decide (r.before.context = cfg.before ∧ r.after.context = cfg.after ∧
    r.after.grant = g ∧ g ∈ cfg.grants ∧ (⟨r.site,g.owner⟩ : Target) ∈ cfg.targets ∧
    g.method = r.site.method ∧ r.site.argc = 0 ∧ (r.site.flags = 28 ∨ r.site.flags = 20))

def convert (cfg : Policy) (r : Claim) : Option Answer := do
  guard (allowed cfg r)
  let property ← (parseReturn r.before.grant.property).toOption
  return ⟨r.site,property⟩

theorem origin {cfg r a} (ok : convert cfg r = some a) :
    ∃ g ∈ cfg.grants, (⟨a.atCall,g.owner⟩ : Target) ∈ cfg.targets ∧
      g.method = a.atCall.method ∧ a.atCall.argc = 0 ∧
      (a.atCall.flags = 28 ∨ a.atCall.flags = 20) ∧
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
    obtain ⟨l,r',both,grant,target,m,n,k⟩ := permitted
    refine ⟨_,grant,target,m,n,k,rfl,?_,?_,hp⟩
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
