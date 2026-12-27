import BodyReadVM
import BodyProtocols

/-! For edits requiring no conditions on locals, the declared getter
    interface suffices for all initial states. Unrelated sends keep the
    ordinary routing policy and can still enter other checked methods. -/
namespace Site.Exec.Stack.Getters
open Flow Flow.Machine Replay.Model
variable {H : Type} {a b : Image} {m : Nat} {args : List String}

def builtin (args : List String) (p : Pool) (l : Label) :=
  ["getlocal_WC_0","putself","getinstancevariable","getclassvariable","getglobal",
   "opt_getconstant_path","dup","pop","branchunless","branchnil","leave"].contains l.opcode ||
  (Reads.callName p l).any (fun n => args.contains ("pure:" ++ n) || args.contains ("unobserved-repeat:" ++ n) ||
      declaredReturn args n)

def install (a : Image) (d : Nat → Interface args H) (base : Host H) : Host H := {base with
  vm := fun i => runtime (atIndex a i) (base.vm i) (d i)
  router := {base.router with selected := fun p i l => !builtin args p l && base.router.selected p i l} }

def covered (args : List String) (p : Pool) : Part → Bool
  | .read c .. => (Replay.slot c).isNone && Replay.permits (builtin args p) c
  | .skip c .. => (!c.conversion && decide (Reads.callName p c.call = some c.name)) && Skip.permits (builtin args p) c
  | .same | .endPC | .terminal _ => true
  | _ => false

def covers (args : List String) (a : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i => (maps i).all fun t => covered args a.pool t.part

private theorem allow {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    {q : Reads.Change} (ok : Replay.permits (builtin args p) q) :
    Replay.permits ((install a d base).router.allow p i) q := by
  have push : ∀ l, builtin args p l → (install a d base).router.allow p i l := by
    intro l h
    simp [install,Router.allow,h]
  simp only [Replay.permits,Skip.letsThrough,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact ⟨⟨⟨fun l h => push l (ok.1.1.1 l h),
    ⟨fun l h => push l (ok.1.1.2.1 l h),fun l h => push l (ok.1.1.2.2 l h)⟩⟩,
    push _ ok.1.2⟩,push _ ok.2⟩

private theorem always {d : Nat → Interface args H} {base : Host H} {p : Pool} {i : Nat}
    {c : Fallthrough.Change} (ok : Skip.permits (builtin args p) c) :
    Skip.permits ((install a d base).router.allow p i) c := by
  have push : ∀ l, builtin args p l → (install a d base).router.allow p i l := by
    intro l h
    simp [install,Router.allow,h]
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
  | guard | law | observed | identity => contradiction
  | read c pc pc' u v =>
    obtain ⟨noSlot,pass⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨⟨Replay.declared permission (declarations (d i) _ _ _),?_⟩,allow pass⟩
    intro n given
    rw [Option.isNone_iff_eq_none.mp noSlot] at given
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
