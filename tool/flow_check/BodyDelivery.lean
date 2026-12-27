import BodyLineage

/-! Limit a successful-return declaration to the actual receiver
    and keyword values. A name in the search hint is not sufficient.
    Check every path into the original call, on the actual operand
    stack. An arbitrary argument may call Ruby, mutate the world,
    raise, or rebind a constant already used as a receiver. -/
namespace Site.Exec.Stack.Delivery
open Flow Flow.Machine Site.Identity Origin Lineage

inductive Expect where
  | lookup (name : String)
  | exact (v : Value)
  deriving DecidableEq

structure Target where
  depth : Nat
  test : Expect
  deriving DecidableEq

def targets (site : Signature) : List Target :=
  site.owner.toList.map (fun owner => ⟨site.size,.lookup owner⟩) ++
    site.fixed.map (fun f => ⟨f.1,.exact f.2.value⟩)

abbrev ClassObjects := String → Value → Prop

def Expect.property (named : ClassObjects) : Expect → Value → Prop
  | .lookup name => named name
  | .exact v => (· = v)

structure Evidence where
  target : Target
  requests : List Lineage.Request
  deriving DecidableEq

structure Demand where
  change : Identity.Change
  proof : List Evidence
  deriving DecidableEq

-- A constant receiver must come from the stated path. Keyword
-- restrictions must be justified by literals, not by a postcondition
-- that a call or a parameter happens to supply the chosen value.
def permitted (a : Image) (i : Nat) (test : Expect) : Lineage.Request → Bool
  | .input .. => false
  | .output _ g (.constant v) =>
    !g.includes v || decide (test = .exact v)
  | .output _ _ (.operation op) =>
    match test with
    | .lookup name => decide (Signature.path a.pool (atIndex a i) op = some name)
    | .exact _ => false
  | .output .. => false
  | _ => true

def seed (pc : Nat) (goal : Target) : Lineage.Node := ⟨pc,.stack goal.depth,{}⟩

private def delivers (test : Expect) : Lineage.Request → Bool
  | .output _ g (.constant v) => decide (test = .exact v) && g.includes v
  | .output _ _ (.operation _) => true
  | _ => false

def explain (a : Image) (root i pc : Nat) (goal : Target) : Option (List Evidence) := do
  let start := seed pc goal
  let requests ← Lineage.validate a root i start (Lineage.propose (atIndex a i) start)
  guard (requests.all (permitted a i goal.test) && requests.any (delivers goal.test))
  return [⟨goal,requests⟩]

def inspect (a : Image) (root i pc : Nat) (c : Identity.Change) : Option Demand := do
  let goals := c.info.signature.toList.flatMap targets
  return ⟨c, ← Context.collect (explain a root i pc) goals⟩

variable {H : Type} {args : List String} {a : Image} {p : Pool} {vm : Runtime H}
  {host : Host H} {s t : State H} {root x i pc : Nat}
  {goal : Target} {c : Identity.Change} {w : Demand} {named : ClassObjects}

-- No assumptions on the contents of a local on entry. We only rely
-- on frame protection, stack effects and the named constant lookups.
def Relies (a : Image) (host : Host H) (i : Nat) (named : ClassObjects) : Lineage.Request → Prop
  | .protect slot _ => Local.Private a host i slot
  | .poll _ d => Poll (host.vm i) d
  | .operands _ => Operands.Primitives a.pool (host.vm i)
  | .output _ _ (.operation op) => ∀ owner, Signature.path a.pool (atIndex a i) op = some owner →
      Binding.Output a.pool (host.vm i) (named owner) op
  | _ => True

def Evidence.Holds (a : Image) (host : Host H) (i : Nat) (named : ClassObjects) (e : Evidence) :=
  ∀ r ∈ e.requests, Relies a host i named r

theorem justified {r : Lineage.Request} {test : Expect} (ok : permitted a i test r)
    (used : Relies a host i named r) :
    r.Holds a host s x i (test.property named) := by
  cases r with
  | protect => exact maintained used
  | poll | operands => exact used
  | input => contradiction
  | output pc g src =>
    cases src with
    | constant v =>
      intro selected
      simp [permitted,selected] at ok
      subst test
      rfl
    | operation op =>
      have isOwner : ∃ name, test = .lookup name ∧
          Signature.path a.pool (atIndex a i) op = some name := by
        cases test <;> simp [permitted] at ok ⊢
        exact ok
      obtain ⟨owner,rfl,h⟩ := isOwner
      intro initial k after go
      obtain ⟨val,rest,top,has⟩ := used owner h initial k after go
      exact ⟨val,rest,top,fun _ => has⟩
    | argument | field | packed => contradiction

def Present (named : ClassObjects) (s : State H) (q : Target) :=
  ∃ v, s.stack[q.depth]? = some v ∧ q.test.property named v

theorem dispatch {evidence : List Evidence}
    (ok : explain a root i pc goal = some evidence)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host)
    (data : ∀ e ∈ evidence, e.Holds a host i named) : Present named t goal := by
  simp [explain,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨reqs,checked,⟨auth,_⟩,rfl⟩ := ok
  have proof := data _ List.mem_cons_self
  have all : Lineage.Requires a host s x i (goal.test.property named) reqs :=
    fun r mem => justified (auth r mem) (proof r mem)
  obtain ⟨v,found,promised⟩ := Lineage.validated checked init seen calls all
  refine ⟨v,found,promised ?_⟩
  cases v with
  | bool b => cases b <;> rfl
  | _ => rfl

def Result (d : SameValue.Protocol args p vm) (site : Signature) (type : String)
    (named : ClassObjects) :=
  ∀ l, Signature.read p site.owner l = some site.base → Contract.mk type site.name ∈ args.filterMap resultPair →
    ∀ s : State H, (∀ g ∈ targets site, Present named s g) →
      ∀ n t, (step p vm l s).2 = .take n t → SameValue.Top p d.heap type t

def Requires (args : List String) (a : Image) (host : Host H) (i : Nat) (d : Demand) : Prop :=
  ∃ (env : SameValue.Protocol args a.pool (host.vm i)) (named : ClassObjects),
    (∀ e ∈ d.proof, e.Holds a host i named) ∧
    ∀ site, d.change.info.signature = some site → Result env site d.change.info.type named

theorem present_all {site : Signature} (ok : inspect a root i pc c = some w)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : ∀ e ∈ w.proof, e.Holds a host i named)
    (selected : c.info.signature = some site) :
    ∀ g ∈ targets site, Present named t g := by
  simp [inspect,Option.bind_eq_some_iff] at ok
  obtain ⟨proof,checked,rfl⟩ := ok
  intro g mem
  obtain ⟨es,found,sub⟩ := Context.contained checked
    (show g ∈ c.info.signature.toList.flatMap targets by simpa [selected] using mem)
  exact dispatch found init seen calls (fun e h => data e (sub e h))

-- Expose the actual operand vector proved at each dispatch. The
-- receiver index is MRI's encoded argc, including keyword values.
-- No hypothesis here states that a keyword equals the requested value.
theorem operands {site : Signature} (ok : inspect a root i pc c = some w)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : ∀ e ∈ w.proof, e.Holds a host i named)
    (selected : c.info.signature = some site) (allowed : c.info.valid args a.pool c.load) :
    ∃ mid flags keys block,
      c.load.operands = [.call (mid+1) flags site.size keys,.word block] ∧
      keys.mapM (sym a.pool) = some site.keywords ∧ site.block = (block != 0) ∧
      (∀ owner, site.owner = some owner → ∃ v, t.stack[site.size]? = some v ∧ named owner v) ∧
      (∀ f ∈ site.fixed, f.1 < site.keywords.length ∧ t.stack[f.1]? = some f.2.value) := by
  have actual := present_all ok init seen calls data selected
  have decl : Signature.read a.pool site.owner c.load = some site.base ∧ site.valid := by
    cases src : c.info.basis <;> simp [Source.signature,src] at selected
    subst site
    simp [Source.valid,src] at allowed
    exact ⟨allowed.1,allowed.2.1⟩
  obtain ⟨mid,flags,keys,child,shape,names,_,blk⟩ := Signature.exact_size decl.1
  refine ⟨mid,flags,keys,child,shape,names,blk,?_,?_⟩
  · intro owner h
    exact actual ⟨site.size,.lookup owner⟩ (by simp [targets,h])
  · intro f mem
    have bound := List.all_eq_true.mp (Bool.and_eq_true_iff.mp decl.2).1 _ mem
    have atSlot := actual ⟨f.1,.exact f.2.value⟩
      (List.mem_append_right _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
    obtain ⟨v,eq,same⟩ := atSlot
    exact ⟨of_decide_eq_true bound,eq.trans (congrArg some same)⟩

theorem ready (ok : inspect a root i pc c = some w) (init : Started a (start root x s))
    (seen : At a host (start root x s) i pc t) (calls : Scope.Opaque a host)
    (req : Requires args a host i w) : SameValue.Ready args a.pool (host.vm i) t c := by
  obtain ⟨d,named,data,result⟩ := req
  refine ⟨d,?_⟩
  intro site selected matchCall decl
  have values := present_all ok init seen calls data selected
  have same : w.change = c := by
    simp [inspect,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  rw [same] at result
  exact result _ selected _ matchCall decl t values

def scheme : Context.Scheme Demand where
  inspect _ a root i pc
    | .identity c _ _ => Delivery.inspect a root i pc c
    | _ => none
  requires args a host _ _ i d := Requires args a host i d
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · exact ready ok init seen calls req
    · contradiction

end Site.Exec.Stack.Delivery
