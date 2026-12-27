import BodyReach
import BodyScope

/-! An initialized local may be used as an operand even if no
    information about its value, type or producer is available.
    Prove slot presence along a closed set of incoming edges. -/
namespace Site.Exec.Stack.FrameShape
open Flow Flow.Machine Origin Local

def present : SlotRelation := fun raised old new =>
  raised = false → old.isSome → new.isSome

variable {a : Image} {H : Type} {host : Host H} {i n k pc x : Nat}
  {s t : State H} {l : Label}

private theorem store {addr : Nat} (go : localSlot false addr s = Action.take k t)
    (exists_ : s.locals[n]?.isSome) : t.locals[n]?.isSome := by
  unfold localSlot at go
  split at go
  · contradiction
  split at go
  · contradiction
  split at go
  · contradiction
  split at go
  · contradiction
  cases go
  simp at exists_ ⊢
  exact exists_

theorem normal (shape : Effects a host i n present) (exists_ : s.locals[n]?.isSome)
    (go : (step a.pool (host.vm i) l s).2 = .take k t) : t.locals[n]?.isSome := by
  by_cases safe : unwritten n l
  · have ok := step_tracks shape l s safe
    rw [go] at ok
    exact ok rfl exists_
  obtain ⟨op,e,xs⟩ := l
  simp only [unwritten] at safe
  split at safe <;> first | contradiction | exact store go exists_

def admits (a : Image) (root i pc : Nat) :=
  let b := atIndex a i
  root == i && directOnly a i &&
    sealedAt b (fun _ => true) pc (region b (fun _ => false) pc) (fun _ => false)

-- Calls in the current analysis are opaque primitives. For a target
-- with a handler or return entry inside the region, refuse this proof.
theorem available {root : Nat} (cert : admits a root i pc)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (shape : Effects a host i n present)
    (exists_ : s.locals[n]?.isSome) : ∃ v, t.locals[n]? = some v := by
  simp only [admits,Bool.and_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨rfl,only⟩,ok⟩ := cert
  rw [← calls root] at ok
  let marks := region (atIndex a root) (fun _ => false) pc
  let P : Predicate H := fun j z u => j = root → marks.contains z → u.locals[n]?.isSome
  have valid := ok
  simp only [sealedAt,Bool.and_eq_true,List.all_eq_true] at valid
  suffices rules : Rules a host (start root x s) P from
    Option.isSome_iff_exists.mp (invariant init rules seen rfl valid.1.1)
  constructor
  · intro j y u h _ _ _
    cases h
    exact exists_
  · rintro _ _ _ _ resumed rfl hit
    exact (no_resume ok hit resumed).elim
  · intro j h _ mem ne enters _ target
    exact (no_handler only mem ne enters target).elim
  · intro j z u op q dest _ _ _ route
    rw [calls j] at route
    contradiction
  · rintro _ z u op j v _ read _ ih go rfl hit
    have edge := incoming_of_step go hit
    have whereAt : op.pc = z := by simpa using Array.find?_some read
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some read)
    have prior := (valid.2 op mem).2
    change (!incoming marks op || false || marks.contains op.pc) = true at prior
    simp [edge,whereAt] at prior
    exact normal shape (ih rfl prior) go

end Site.Exec.Stack.FrameShape
