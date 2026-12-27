import BodyReadVM
import BodyProtocols

/-! For edits requiring no conditions on locals, the declared getter
    interface suffices for all initial states. Unrelated sends keep the
    ordinary routing policy and can still enter other checked methods. -/
namespace Site.Exec.Stack.Getters
open Flow Flow.Machine Replay.Model
variable {H : Type} {a b : Image} {m : Nat} {args : List String}

def named (args : List String) (p : Pool) (l : Label) :=
  (Reads.methodName p l).any fun n =>
    args.contains ("pure:" ++ n) || args.contains ("unobserved-repeat:" ++ n) || declaredReturn args n

def operator (args : List String) (p : Pool) (l : Label) :=
  ([.negate,.nilTest,.eqNil,.caseNil,.neNil] : List Predicate.Unary).any fun u =>
    decide (u.call = l) && args.contains u.assumption &&
      decide (p[atomId (symbol u.name)]? = some (symbol u.name))

-- When a name is also supplied as a getter, keep its implementation.
-- We cannot infer that it agrees with an ordinary predicate.
def available (args : List String) (p : Pool) (u : Predicate.Unary) :=
  operator args p u.call && !named args p u.call

def withPredicates (args : List String) (base : Runtime H) : Runtime H := {base with
  primitive := fun p l s =>
    if operator args p l then (Pred.ordinary base).primitive p l s
    else base.primitive p l s }

theorem tested {p : Pool} {b : Body} {u : Predicate.Unary} {d : Interface args H} {base : Runtime H}
    (ready : available args p u) : Pred.Standard p (runtime b (withPredicates args base) d) u := by
  simp only [available,named,Bool.and_eq_true,Bool.not_eq_true'] at ready
  have field : Reads.fieldName p b u.call = none := by cases u <;> rfl
  have noCapture : Reads.capture? u.call = none := by cases u <;> rfl
  intro s
  refine Eq.trans ?_ (Pred.standard p base u s)
  cases h : Reads.methodName p u.call with
  | none => simp [runtime,field,h,noCapture,withPredicates,ready.1]
  | some n =>
    have clean := ready.2
    simp only [h,Option.any,Bool.or_eq_false_iff] at clean
    simp only [runtime,h,withPredicates,ready.1,clean.1.1,clean.1.2,clean.2]
    rfl

def builtin (args : List String) (p : Pool) (l : Label) :=
  ["getlocal_WC_0","putself","putobject","putnil","getinstancevariable","getclassvariable","getglobal",
   "putobject_INT2FIX_0_","putobject_INT2FIX_1_","opt_getconstant_path","dup","pop","branchif","branchunless","branchnil","leave"].contains l.opcode ||
  (Reads.capture? l).isSome || named args p l || operator args p l

def provided (p : Pool) : Predicate.Source → Bool
  | .returned l name _ => decide (Reads.methodName p l = some name)
  | _ => true

def install (a : Image) (d : Nat → Interface args H) (base : Host H) : Host H := {base with
  vm := fun i => runtime (atIndex a i) (withPredicates args (base.vm i)) (d i)
  router := {base.router with selected := fun p i l => !builtin args p l && base.router.selected p i l} }

def covered (args : List String) (p : Pool) : Part → Bool
  | .read c .. => (Replay.contextSlot c).isNone && c.filters.all (available args p) && Replay.permits (builtin args p) c
  | .observed c .. => provided p c.source && (c.left ++ c.right).all (available args p) &&
      Pred.permits (builtin args p) c
  | .skip c .. => (!c.conversion && decide (Reads.methodName p c.call = some c.name)) && Skip.permits (builtin args p) c
  | .same | .endPC | .terminal _ => true
  | _ => false

def covers (args : List String) (a : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i => (maps i).all fun t => covered args a.pool t.part

private theorem push {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    (l : Label) (h : builtin args p l) : (install a d base).router.allow p i l := by
  simp [install,Router.allow,h]

private theorem observe {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    {c : Predicate.Change} (ok : Pred.permits (builtin args p) c) :
    Pred.permits ((install a d base).router.allow p i) c := by
  simp only [Pred.permits,Pred.localOps,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact ⟨fun l h => push l (ok.1 l h),
    fun l h => push l (ok.2.1 l h),fun l h => push l (ok.2.2 l h)⟩

private theorem operators {d : Nat → Interface args H} {base : Host H} {i : Nat}
    {us : List Predicate.Unary} (ok : us.all (available args a.pool)) :
    Pred.Rules a.pool ((install a d base).vm i) us :=
  fun u hu => tested (List.all_eq_true.mp ok u hu)

private theorem allow {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    {q : Reads.Change} (ok : Replay.permits (builtin args p) q) :
    Replay.permits ((install a d base).router.allow p i) q := by
  simp only [Replay.permits,Skip.letsThrough,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  obtain ⟨⟨⟨first,other⟩,prefixOK⟩,ok⟩ := ok
  refine ⟨⟨⟨Replay.Chain.weaken push first,Replay.Chain.weaken push other⟩,fun l h => push l (prefixOK l h)⟩,?_⟩
  exact ⟨⟨⟨fun l h => push l (ok.1.1.1 l h),
    ⟨fun l h => push l (ok.1.1.2.1 l h),fun l h => push l (ok.1.1.2.2 l h)⟩⟩,
    push _ ok.1.2⟩,push _ ok.2⟩

private theorem always {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    {c : Fallthrough.Change} (ok : Skip.permits (builtin args p) c) :
    Skip.permits ((install a d base).router.allow p i) c := by
  simp only [Skip.permits,Skip.letsThrough,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact ⟨⟨push _ ok.1.1,fun l h => push l (ok.1.2 l h)⟩,fun l h => push l (ok.2 l h)⟩

theorem conditions {d : Nat → Interface args H} {base : Host H} {initial : Process H}
    (linked : LinkedImage m args a b (plans m args a b))
    (supported : covers args a (plans m args a b)) :
    Conditions args a (plans m args a b) (install a d base) initial := by
  intro _ i _ _ s log _ t mem _
  have bound := Uniform.bound linked mem
  have ok := List.all_eq_true.mp (List.all_eq_true.mp supported i (List.mem_range.mpr bound)) t mem
  have permission := (linked.bodies i).permits mem
  obtain ⟨x,y,part⟩ := t
  cases part with
  | same | endPC => exact ⟨trivial,rfl⟩
  | terminal e =>
    have ok : builtin args a.pool (plain "leave" e) := rfl
    refine ⟨trivial,?_⟩
    change (install a d base).router.allow _ i (plain "leave" e)
    simp [install,Router.allow,ok]
  | guard | law | identity => contradiction
  | observed c u v =>
    simp only [covered,Bool.and_eq_true] at ok
    refine ⟨⟨operators ok.1.2,?_⟩,observe ok.2⟩
    have auth : c.permitted m args a.pool := permission
    have src := (Bool.and_eq_true_iff.mp auth).1
    have producer := ok.1.1
    cases eq : c.source with
    | any | literal => trivial
    | returned l n r =>
      rw [eq] at src producer
      simp only [Predicate.Source.permitted,Bool.and_eq_true,decide_eq_true_eq] at src
      exact fun _ _ => returned (d i) (of_decide_eq_true producer) src.1.2
  | read c pc pc' u v =>
    simp only [covered,Bool.and_eq_true] at ok
    refine ⟨⟨Replay.declared permission (declarations (d i) _ _ _) (operators ok.1.2),?_⟩,allow ok.2⟩
    intro n given
    rw [Option.isNone_iff_eq_none.mp ok.1.1] at given
    contradiction
  | skip c u v =>
    have auth : c.permitted m args a.pool := permission
    simp only [Fallthrough.Change.permitted,Bool.and_eq_true,decide_eq_true_eq] at auth
    simp only [covered,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨normal,named⟩,pass⟩ := ok
    refine ⟨?_,always pass⟩
    intro j t stepOK
    exact returned (d i) named (by simpa [normal] using auth.1.1.1.1.2) stepOK

theorem binary {x y : IBF.Input} {count : Nat} (ok : verify m args x y = .ok (some count)) :
    ∃ a b, Site.readFor args x = .ok (some a) ∧ Site.readFor args y = .ok (some b) ∧
      (covers args a (plans m args a b) →
      ∀ {H : Type} (d : Nat → Interface args H) (base : Host H) (i pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b (install a d base) (start i pc s) (start i pc' s)) := by
  obtain ⟨a,b,l,r,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,r,fun covered {_} d base i pc pc' s entry =>
    result (install a d base) i pc pc' s entry (conditions linked covered)⟩

end Site.Exec.Stack.Getters
