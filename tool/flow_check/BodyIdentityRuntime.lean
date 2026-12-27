import BodyIdentityVM
import BodyProtocols

/-! A whole file of typed changes needs no facts about initial slots.
    Only the selected producers and identity methods are primitive.
    Other calls can still enter ordinary frames of the checked file. -/
namespace Site.Exec.Stack.Typed
open Flow Flow.Machine SameValue.Model
variable {H : Type} {args : List String} {a b : Image} {m : Nat}

def builtin (args : List String) (p : Pool) (l : Label) : Bool :=
  ["dup","leave","branchnil","branchunless"].contains l.opcode ||
  (Methods.constant p l).isSome || (Identity.creates p l).isSome ||
  (Identity.methodName p l).any fun name =>
    (args.filterMap Identity.identityPair ++ args.filterMap Identity.resultPair).any (·.name == name)

def install (args : List String) (d : Nat → Interface H) (base : Host H) : Host H :=
  {base with
    vm := fun i => runtime args (d i) (base.vm i)
    router := {base.router with selected := fun p i l => !builtin args p l && base.router.selected p i l}}

def coversPart (args : List String) (p : Pool) : Part → Bool
  | .identity c .. => c.info.signature.isNone && SameValue.permit (builtin args p) c
  | .same | .endPC | .terminal _ => true
  | _ => false

def covers (args : List String) (a : Image) (maps : Maps) :=
  Identity.consistent args && (List.range a.bodies.size).all fun i =>
    (maps i).all fun t => coversPart args a.pool t.part

theorem conditions {d : Nat → Interface H} {base : Host H} {initial : Process H}
    (linked : LinkedImage m args a b (plans m args a b))
    (supported : covers args a (plans m args a b)) :
    Conditions args a (plans m args a b) (install args d base) initial := by
  intro _ i _ _ s log _ t mem _
  have bound := Uniform.bound linked mem
  obtain ⟨compatible,all⟩ := Bool.and_eq_true_iff.mp supported
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr bound)) t mem
  have keep : ∀ l, builtin args a.pool l → (install args d base).router.allow a.pool i l := by
    intro l h
    simp [install,Router.allow,h]
  obtain ⟨x,y,part⟩ := t
  cases part with
  | same | endPC => exact ⟨trivial,rfl⟩
  | terminal e => exact ⟨trivial,keep (plain "leave" e) rfl⟩
  | guard | law | observed | skip | read | pick | decision | hoist => contradiction
  | identity c u v =>
    obtain ⟨simple,ok⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨SameValue.basic simple ⟨protocol (d i) (base.vm i) compatible⟩,?_⟩
    simp only [localOnly,SameValue.permit,List.all_eq_true,Bool.and_eq_true] at ok ⊢
    exact ⟨fun l h => keep l (ok.1 l h),fun l h => keep l (ok.2 l h)⟩

theorem binary {x y : IBF.Input} {count : Nat} (ok : verify m args x y = .ok (some count)) :
    ∃ a b, Site.readPair args x y = .ok (some (a,b)) ∧
      (covers args a (plans m args a b) →
      ∀ {H : Type} (d : Nat → Interface H) (base : Host H) (i pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b (install args d base) (start i pc s) (start i pc' s)) := by
  obtain ⟨a,b,l,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,fun covered {_} d base i pc pc' s entry =>
    result (install args d base) i pc pc' s entry (conditions linked covered)⟩

end Site.Exec.Stack.Typed
