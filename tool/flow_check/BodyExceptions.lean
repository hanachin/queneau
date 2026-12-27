import BodyExceptionSources

/-! Combine class contracts with the existing local and numeric proofs.
    Also certify entire entries whose changed sites are all exception
    constructions, including changed handlers in the same scope. -/
namespace Site.Exec.Stack.Exceptions
open Flow Flow.Machine Origin Source

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {args : List String} {i pc : Nat} {s : State H} {maps : Maps} {domain : Nat → Prop}

def supported (args : List String) (a : Image) (allow : Label → Bool) (i pc : Nat) : Part → Bool
  | .same | .endPC => true
  | .law _ (.exception load n) _ _ =>
    (identify args a.pool (atIndex a i) allow pc load n).isSome
  | _ => false

def Available (args : List String) (a : Image) (host : Host H) (i : Nat) : Part → Prop
  | .same | .endPC => True
  | _ => Nonempty (Registry args a host i)

def premise (args : List String) (a : Image) (host : Host H) (initial : Process H)
    (i pc : Nat) (domain : Nat → Prop) (part : Part) : Prop :=
  let allow := host.router.allow a.pool i
  if supported args a allow i pc part then
    Available args a host i part
  else
    Local.Premise args a host initial i pc part domain (infer (atIndex a i) allow pc part)

def Inputs (args : List String) (a : Image) (maps : Maps) (host : Host H)
    (initial : Process H) (domain : Nat → Prop) :=
  ∀ i, ∀ point ∈ maps i,
    localOnly (host.router.allow a.pool i) point.part ∧
    premise args a host initial i point.x domain point.part

private theorem matched {part : Part} (init : Started a initial) (seen : At a host initial i pc s)
    (cert : supported args a (host.router.allow a.pool i) i pc part)
    (assume : Available args a host i part)
    (log : History) : Need args a.pool (host.vm i) s log part := by
  unfold supported at cert
  split at cert
  · trivial
  · trivial
  · obtain ⟨loc,ok⟩ := Option.isSome_iff_exists.mp cert
    obtain ⟨env⟩ := assume
    exact established init seen env ok log
  · contradiction

theorem conditions (init : Started a initial)
    (facts : Inputs args a maps host initial domain) : Conditions args a maps host initial := by
  intro n i rest pc s log run t member eq
  subst pc
  have seen : At a host initial i t.x s := ⟨n,rest,log,run⟩
  obtain ⟨pass,req⟩ := facts i t member
  refine ⟨?_,pass⟩
  simp only [premise] at req
  split at req
  · exact matched init seen (by assumption) req log
  · exact infer_sound (domain := domain) init seen (Local.implies init req) log

def check (args : List String) (a : Image) (maps : Maps) (i : Nat) :=
  let indices := Scope.scope a i
  indices.contains i && Scope.containsHandlers a indices && !(maps i).isEmpty &&
    indices.all fun j =>
      (maps j).all fun pt => supported args a (fun _ => true) j pt.x pt.part

def Covered (args : List String) (a : Image) (host : Host H) (maps : Maps) (i : Nat) :=
  ∀ j ∈ Scope.scope a i, (maps j).isEmpty = false → Nonempty (Registry args a host j)

theorem whole {x : Nat} (init : Started a (start i x s)) (cert : check args a maps i)
    (opaqueCalls : Scope.Opaque a host) (facts : Covered args a host maps i) :
    Conditions args a maps host (start i x s) := by
  intro k j rest pc t log run pt member eq
  subst pc
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at cert
  have calls : Scope.Targets a host (start i x s) (Scope.scope a i) := by
    intro u _ _ _ _ _ _ _ route
    simp [opaqueCalls u] at route
  have seen : At a host (start i x s) j pt.x t := ⟨k,rest,log,run⟩
  have inScope := Scope.within init cert.1.1.1 cert.1.1.2 calls seen
  have ok := cert.2 j inScope pt member
  have reg := facts j inScope (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member))
  constructor
  · apply matched init seen _ _ log
    · rw [opaqueCalls j]
      exact ok
    · cases pt.part <;> first | trivial | exact reg
  · rw [opaqueCalls j]
    exact unrestricted _

theorem binary {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        ((∃ domain, Inputs args a (plans m args a b) host (start i x s) domain) ∨
          (check args a (plans m args a b) i ∧ Scope.Opaque a host ∧
            Covered args a host (plans m args a b) i)) →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,_,proof⟩ := Stack.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host i x y s ent claims
  apply proof host i x y s ent
  have init : Started a (start i x s) := by
    refine ⟨i,x,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  rcases claims with ⟨domain,facts⟩ | ⟨cert,opaqueCalls,facts⟩
  · exact conditions init facts
  · exact whole init cert opaqueCalls facts

end Site.Exec.Stack.Exceptions
