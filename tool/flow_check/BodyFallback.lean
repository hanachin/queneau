import BodyBindings

/-! A local may receive its value from either the entry or one or
    more assignments. At an ||= merge the fallthrough store can
    establish truthiness just like the taken edge of a guard. -/
namespace Site.Exec.Stack.Fallback
open Flow Flow.Machine Origin Local

def cut (b : Body) (allow : Label → Bool) (n : Nat) (op : Op) :=
  checkTest b allow n op || !unwritten n op.label

def established (b : Body) (allow : Label → Bool) (n : Nat) (marks : Region) (op : Op) :=
  if checkTest b allow n op then !marks.contains (falsePC op)
  else unwritten n op.label || (assignment b allow n op).any fun loc => Facts.creates loc.2

def test (b : Body) (allow : Label → Bool) (n pc : Nat) :=
  let marks := region b (cut b allow n) pc
  sealedAt b allow pc marks (cut b allow n) && interior b marks &&
    b.code.toList.all fun op => !incoming marks op || established b allow n marks op

variable {a : Image} {H : Type} {host : Host H} {s t : State H}
  {x root i n pc : Nat} {initial : Process H}

theorem true_at_merge (init : Started a initial) (seen : At a host initial i pc t)
    (ok : test (atIndex a i) (host.router.allow a.pool i) n pc)
    (only : directOnly a i) (privacy : Private a host i n)
    (alloc : Facts.Allocations a.pool (host.vm i)) : Has TrueValue t n := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at ok
  apply through init seen ok.1.1 only privacy (no_entry ok.1.2)
  intro op mem incoming
  have valid := ok.2 op mem
  simp only [incoming,Bool.not_true,Bool.false_or,established] at valid
  split
  · rename_i hit
    split at valid
    · exact at_test init privacy (by assumption) (by intro bad; simp [bad] at valid)
    · rename_i no
      simp [cut,no] at hit
      simp [hit] at valid
      cases found : assignment (atIndex a i) (host.router.allow a.pool i) n op with
      | none => simp [found] at valid
      | some src =>
        have creates : Facts.creates src.2 := by simpa [found] using valid
        apply assignment_slot init found
        intro u _ _ k v success
        exact alloc _ u k v creates success
  · rename_i no
    simp [cut] at no
    exact no.2

structure Summary where
  argument : Option Nat
  refined : Bool
  sources : List (Nat × Binding.Provider)
  deriving DecidableEq

-- This analysis needs an actual root slot. A non-argument is
-- admitted only when an initially nil value can be filtered out.
def inspect (a : Image) (root i n pc : Nat) : Option Summary := do
  let b := atIndex a i
  let marks := slice b n pc
  guard (root == i && directOnly a i && Local.closed b (fun _ => true) n pc marks)
  let refined := test b (fun _ => true) n pc
  let arg := ordinal (signature b) n
  guard (arg.isSome || refined)
  let providers ← Context.collect (Binding.store a root i n) (writes b n marks)
  return ⟨arg,refined,providers⟩

def Holds (a : Image) (host : Host H) (s : State H) (i n : Nat)
    (property : Value → Prop) (r : Summary) :=
  let weaker := Binding.Filter property r.refined
  Private a host i n ∧ Has weaker s n ∧
    (∀ item ∈ r.sources, Binding.Provides a host s i weaker item.2) ∧
    (r.refined → Facts.Allocations a.pool (host.vm i))

theorem resolved {r : Summary} {property : Value → Prop}
    (cert : inspect a root i n pc = some r) (init : Started a (start root x s))
    (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s i n property r) :
    Has property t n := by
  simp [inspect,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨⟨rfl,only,safe⟩,_,providers,all,rfl⟩ := cert
  let filtered := test (atIndex a root) (fun _ => true) n pc
  obtain ⟨privacy,initial,facts,alloc⟩ := data
  have first : Has (Binding.Filter property filtered) t n := by
    rw [← calls root] at safe
    apply region_slot init seen safe only privacy
    · constructor
      · intro y u eq _ _
        simp [start] at eq
        exact eq.2 ▸ initial
      · intro j y u op q dest _ _ route
        simp [calls j] at route
    · intro op mem
      obtain ⟨group,found,inside⟩ := Context.contained all mem
      simp [Binding.store,Option.bind_eq_some_iff] at found
      obtain ⟨pc,l,assign,p,src,rfl⟩ := found
      rw [← calls root] at assign
      exact assignment_slot init assign (Binding.provided src init calls
        (facts _ (inside _ (List.mem_singleton_self _))))
  obtain ⟨v,look,known⟩ := first
  refine ⟨v,look,?_⟩
  unfold Binding.Filter at known
  split at known
  · rename_i yes
    have success := alloc yes
    unfold filtered at yes
    rw [← calls root] at yes
    obtain ⟨z,found,valid⟩ := true_at_merge init seen yes only privacy success
    rw [look] at found
    exact known ((Option.some.inj found).symm ▸ valid)
  · exact known

end Site.Exec.Stack.Fallback

namespace Site.Exec.Stack.Binding
open Flow Flow.Machine Origin

-- Prefer a single input or a closed set of stores. If stores can
-- mix with the entry, retain both kinds of source.
inductive Variable where
  | direct (r : Requirement)
  | mixed (r : Fallback.Summary)
  deriving DecidableEq

def variableAt (a : Image) (root i n pc : Nat) : Option Variable :=
  match inspect a root i n pc false with
  | some r => some (.direct r)
  | none => (Fallback.inspect a root i n pc).map Variable.mixed

def Variable.Holds {H : Type} (a : Image) (host : Host H) (s : State H) (x i n : Nat)
    (property : Value → Prop) : Variable → Prop
  | .direct r => Binding.Holds a host s x i n property r
  | .mixed r => Fallback.Holds a host s i n property r

theorem variable_value {a : Image} {H : Type} {host : Host H} {s t : State H}
    {root x i n pc : Nat} {property : Value → Prop} {r : Variable}
    (cert : variableAt a root i n pc = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Variable.Holds a host s x i n property r) :
    Local.Has property t n := by
  unfold variableAt at cert
  split at cert
  · cases cert
    exact resolved (by assumption) init seen calls data
  · obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp cert
    exact Fallback.resolved ok init seen calls data

end Site.Exec.Stack.Binding
