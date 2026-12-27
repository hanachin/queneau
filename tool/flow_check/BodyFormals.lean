import BodyScope
import BodyArithmetic

/-! A decidable sufficient condition for an entire entry under integer
    and frame contracts. The conclusion needs no per-visit facts.
    Edits in other, unreachable bodies may use unrelated rules. -/
namespace Site.Exec.Stack.Formals
open Flow Flow.Machine Origin Source Arithmetic

def localInputs : Requirement → List Nat
  | .number _ ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ _ | .reversed n _ => [n]
  | _ => []

def requires (b : Body) (p : Point) := infer b (fun _ => true) p.x p.part

def slots (a : Image) (maps : Maps) (i : Nat) :=
  ((maps i).flatMap fun t => localInputs (requires (atIndex a i) t)).eraseDups

def readable (a : Image) (i : Nat) (ns : List Nat) (pc : Nat) : Requirement → Bool
  | .none => true
  | .number x ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ _ =>
    ns.contains n && (Local.choice a i n x (fun _ => true)).isSome
  | .reversed n _ => ns.contains n && (Local.choice a i n pc (fun _ => true)).isSome
  | _ => false

def check (a : Image) (maps : Maps) (i : Nat) (ns : List Nat) :=
  !ns.isEmpty && Scope.isolated a maps i &&
    (maps i).all fun p => readable a i ns p.x (requires (atIndex a i) p)

variable {a : Image} {H : Type} {host : Host H} {initial : Process H}
  {i x : Nat} {s : State H} {maps : Maps} {ns : List Nat} {args : List String}

structure Environment (a : Image) (host : Host H) (i : Nat) (ns : List Nat) : Prop where
  opaqueCalls : Scope.Opaque a host
  arithmetic : Builtins a.pool (host.vm i)
  privateSlots : ∀ n ∈ ns, Local.Private a host i n

-- This assertion is made only on the caller's chosen entry state.
def Integers (s : State H) (ns : List Nat) :=
  ∀ n ∈ ns, Slot integers s n

private theorem formal {n pc : Nat}
    (env : Environment a host i ns) (values : Integers s ns)
    (inList : ns.contains n && (Local.choice a i n pc (fun _ => true)).isSome) :
    Local.Input a host (start i x s) i n pc integers := by
  simp only [Bool.and_eq_true,List.contains_iff_mem] at inList
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp inList.2
  unfold Local.Input
  rw [env.opaqueCalls i,found]
  constructor
  · exact env.privateSlots n inList.1
  · intro y t eq
    simp [start] at eq
    exact eq.2 ▸ values n inList.1
  · intro j y t op q _ _ routed
    simp [env.opaqueCalls j] at routed

private theorem facts {pc : Nat} {part : Part} {r : Requirement}
    (env : Environment a host i ns) (values : Integers s ns)
    (ok : readable a i ns pc r) :
    Local.Premise args a host (start i x s) i pc part integers r := by
  unfold readable at ok
  split at ok
  · trivial
  · exact ⟨formal env values ok,standard env.arithmetic _ _⟩
  · exact ⟨formal env values ok,standard env.arithmetic _ _⟩
  · contradiction

theorem conditions (checked : check a maps i ns) (init : Started a (start i x s))
    (env : Environment a host i ns) (values : Integers s ns) :
    Conditions args a maps host (start i x s) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at checked
  intro k j rest pc state log seen t mem eq
  subst pc
  have reached : At a host (start i x s) j t.x state := ⟨k,rest,log,seen⟩
  have same := Scope.focus init rfl checked.1.2 env.opaqueCalls reached mem
  change j = i at same
  subst j
  constructor
  · apply infer_sound (domain := integers) init reached _ log
    apply Local.implies init
    rw [env.opaqueCalls i]
    exact facts env values (checked.2 t mem)
  · rw [env.opaqueCalls i]
    exact unrestricted _

theorem binary {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ i ns, check a (plans m args a b) i ns →
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Environment a host i ns → Integers s ns →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,_,proof⟩ := Stack.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro i ns checked H host x y s ent env values
  apply proof host i x y s ent
  apply conditions checked _ env values
  refine ⟨i,x,s,rfl,?_⟩
  rcases ent with ⟨rfl,rfl⟩ | mem
  · simp [entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Formals
