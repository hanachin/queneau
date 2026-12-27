import BodyOrigins

/-! Restrict a proof to executions starting at a chosen ISeq. Calls
    supplied by the same primitive stay opaque. In the general theorem
    the scope must also contain every explicitly routed call target.
    Handler reachability is checked transitively, including after a
    return to a suspended frame. -/
namespace Site.Exec.Stack.Scope
open Flow Flow.Machine Origin

def containsHandlers (a : Image) (indices : List Nat) :=
  indices.all fun i => (rows (atIndex a i)).all fun h =>
    !childFrame h || h.child == 0 || indices.contains (h.child-1)

-- Worklist order is immaterial. The verifier below always checks the
-- transitive closure, even for cyclic, incomplete or malformed input.
def gather (a : Image) : Nat → List Nat → List Nat → List Nat
  | 0,_,seen => seen
  | _,[],seen => seen
  | fuel+1,i :: queue,seen =>
    let children := (rows (atIndex a i)).filterMap fun h =>
      if !childFrame h || h.child == 0 || seen.contains (h.child-1) then none else some (h.child-1)
    let fresh := children.eraseDups
    gather a fuel (fresh ++ queue) (fresh ++ seen)

def scope (a : Image) (i : Nat) := gather a (a.bodies.size+1) [i] [i]

def isolated (a : Image) (maps : Maps) (i : Nat) :=
  let indices := scope a i
  indices.contains i && containsHandlers a indices &&
    indices.all fun j => j == i || (maps j).isEmpty

variable {a : Image} {H : Type} {host : Host H} {initial : Process H} {i j pc : Nat}
  {s : State H} {maps : Maps} {indices : List Nat}

def Targets (a : Image) (host : Host H) (initial : Process H) (indices : List Nat) :=
  ∀ i ∈ indices, ∀ pc s op q, At a host initial i pc s →
    fetch (atIndex a i) pc = some op → ¬host.router.allow a.pool i op.label →
    prepare host.router a.pool (signatures a) i op.label s = some q → q.target ∈ indices

def Opaque (a : Image) (host : Host H) :=
  ∀ i, host.router.allow a.pool i = fun _ => true

theorem within (init : Started a initial) (root : initial.index ∈ indices)
    (closed : containsHandlers a indices) (calls : Targets a host initial indices)
    (visit : At a host initial j pc s) : j ∈ indices := by
  apply invariant (P := fun k _ _ => k ∈ indices) init _ visit
  constructor
  · intro k x t eq _
    rw [eq] at root
    exact root
  · exact fun _ _ _ prior _ => prior.choose_spec.choose_spec
  · intro k h prior mem ne enters _
    obtain ⟨_,_,owner⟩ := prior
    have ok := List.all_eq_true.mp (List.all_eq_true.mp closed k owner) h mem
    simpa [ne,enters] using ok
  · intro k x t op q _ member atX found selected made _
    exact calls k member x t op q atX found selected made
  · exact fun _ _ _ _ _ _ _ _ _ member _ => member

theorem focus (init : Started a initial) (entry : initial.index = i)
    (checked : isolated a maps i) (opaqueCalls : Opaque a host)
    (visit : At a host initial j pc s) {t : Point} (present : t ∈ maps j) :
    j = i := by
  simp only [isolated,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at checked
  have calls : Targets a host initial (scope a i) := by
    intro k _ _ _ _ _ _ _ other
    simp [opaqueCalls k] at other
  have mem := within init (entry.symm ▸ checked.1.1) checked.1.2 calls visit
  rcases Bool.or_eq_true_iff.mp (checked.2 j mem) with eq | empty
  · exact beq_iff_eq.mp eq
  · simp at empty
    simp [empty] at present

end Site.Exec.Stack.Scope
