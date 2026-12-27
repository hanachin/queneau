import BodyTruth

/-! Lift source and frame evidence back through the complete pair of binaries. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i n : Nat} {domain : Nat → Prop}

-- Choose a certified source. When either argument or assignment
-- analysis is inconclusive, retain the obligation at the read.
def Input (a : Image) (host : Host H) (initial : Process H) (i n pc : Nat) (domain : Nat → Prop) :=
  match choice a i n pc (host.router.allow a.pool i) with
  | some arg => Supplied a host initial i n arg domain
  | none =>
    match strategy a i n pc (host.router.allow a.pool i) with
    | some exits => Private a host i n ∧ Stores a host initial i n pc exits
        (Contract domain (guarded a i n pc (host.router.allow a.pool i)))
    | none => ∀ s, At a host initial i pc s → Slot domain s n

theorem read_slot {pc : Nat} (init : Started a initial)
    (given : Input a host initial i n pc domain) :
    ∀ s, At a host initial i pc s → Slot domain s n := by
  unfold Input at given
  split at given
  · exact fun _ seen => choice_slot (by assumption) init given seen
  · split at given
    · exact fun _ seen => from_assignment init seen (by assumption) given.1 given.2
    · exact given

def Premise (args : List String) (a : Image) (host : Host H) (initial : Process H)
    (i pc : Nat) (part : Part) (domain : Nat → Prop) : Requirement → Prop
  | .number x ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ t =>
    Input a host initial i n x domain ∧ Standard a.pool (host.vm i) domain false t
  | .reversed n t =>
    Input a host initial i n pc domain ∧ Standard a.pool (host.vm i) domain true t
  | other => Requires args a host initial i pc part domain other

variable {args : List String} {maps : Maps}

theorem implies {pc : Nat} {part : Part} {r : Requirement} (init : Started a initial)
    (given : Premise args a host initial i pc part domain r) :
    Requires args a host initial i pc part domain r := by
  unfold Premise at given
  split at given
  · exact ⟨read_slot init given.1,given.2⟩
  · exact ⟨read_slot init given.1,given.2⟩
  · exact given

def Inputs (args : List String) (a : Image) (maps : Maps) (host : Host H)
    (initial : Process H) (domain : Nat → Prop) :=
  ∀ i, ∀ point ∈ maps i,
    let allow := host.router.allow a.pool i
    localOnly allow point.part ∧ Premise args a host initial i point.x point.part domain
      (infer (atIndex a i) allow point.x point.part)

theorem sources (init : Started a initial) (given : Inputs args a maps host initial domain) :
    Source.Inputs args a maps host initial domain := by
  intro i p h
  exact ⟨(given i p h).1,implies init (given i p h).2⟩

theorem binary {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H) (domain : Nat → Prop),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a (plans m args a b) host (start i x s) domain →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,proof⟩ := Source.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host i x y s dom entry facts
  apply proof host i x y s dom entry
  apply sources _ facts
  refine ⟨i,x,s,rfl,?_⟩
  rcases entry with ⟨rfl,rfl⟩ | mem
  · simp [Origin.entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Local
