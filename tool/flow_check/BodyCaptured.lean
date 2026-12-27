import BodyFields

/-! All-path numeric proof with captured variables and handlers.
    The layout and the list of reachable frames are checked separately
    from the analysis that proposes them. A missing ancestor only
    invalidates this stronger certificate. -/
namespace Site.Exec.Stack.Captured
open Flow Flow.Machine Origin Source Arithmetic Fields

abbrev Allow := Nat → Label → Bool

def outerInputs : Requirement → List Nat
  | .number _ ⟨"getlocal_WC_1",_,[.word (n+3)]⟩ _ => [n]
  | _ => []

def reads (a : Image) (maps : Maps) (allow : Allow) (i : Nat) :=
  (maps i).map fun p => infer (atIndex a i) (allow i) p.x p.part

def captures (a : Image) (maps : Maps) (allow : Allow) (i : Nat) :=
  ((reads a maps allow i).flatMap outerInputs).eraseDups

def propose (a : Image) (maps : Maps) (allow : Allow) (roots : List Nat) : Layout :=
  let indices := (roots.flatMap (Scope.scope a)).eraseDups
  let view := fun i =>
    let use := (reads a maps allow i).flatMap Formals.localInputs
    let inner := (rows (atIndex a i)).flatMap fun h =>
      if !childFrame h || h.child == 0 then [] else captures a maps allow (h.child-1)
    View.mk (use ++ inner).eraseDups (captures a maps allow i)
  ⟨indices,view⟩

def supports (v : View) : Requirement → Bool
  | .none => true
  | .number _ ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ _ | .reversed n _ => v.here.contains n
  | .number _ ⟨"getlocal_WC_1",_,[.word (n+3)]⟩ _ => v.outer.contains n
  | _ => false

def check (a : Image) (maps : Maps) (allow : Allow) (w : Layout) :=
  Fields.check a w && w.scope.all fun i =>
    (maps i).all fun p => localOnly (allow i) p.part &&
      supports (w.view i) (infer (atIndex a i) (allow i) p.x p.part)

-- To report an entry as needing only required argument slots, verify
-- its metadata. Captured entries need separate outer input evidence.
def entryOnly (a : Image) (w : Layout) (i : Nat) :=
  w.scope.contains i && (w.view i).outer.isEmpty && !(w.view i).here.isEmpty &&
    (w.view i).here.all fun n => (Local.ordinal (signature (atIndex a i)) n).isSome

variable {H : Type} {a : Image} {host : Host H} {initial : Process H} {parent : Parent H}
  {w : Layout} {maps : Maps} {args : List String} {i pc : Nat} {s : State H}

theorem from_parent {n e : Nat} (facts : RuntimeFacts a host parent)
    (seen : ∀ x t, At a host initial i x t → Fields.Valid w parent i t)
    (member : (w.view i).outer.contains n) :
    Produces a host initial i pc integers (word "getlocal_WC_1" (n+3) e) := by
  intro t _ atX k u go
  obtain ⟨v,read,number⟩ := (seen _ _ atX).2.2 n (List.contains_iff_mem.mp member)
  rw [facts.read i n e t v read] at go
  cases go
  exact ⟨v,_,rfl,number⟩

theorem sources {r : Requirement} {part : Part}
    (facts : RuntimeFacts a host parent)
    (seen : ∀ x t, At a host initial i x t → Fields.Valid w parent i t)
    (ok : supports (w.view i) r) : Requires args a host initial i pc part integers r := by
  unfold supports at ok
  split at ok
  · trivial
  · exact ⟨fun _ atX => (seen _ _ atX).2.1 _ (List.contains_iff_mem.mp ok),standard (facts.ops i) _ _⟩
  · exact ⟨fun _ atX => (seen _ _ atX).2.1 _ (List.contains_iff_mem.mp ok),standard (facts.ops i) _ _⟩
  · exact ⟨from_parent facts seen ok,standard (facts.ops i) _ _⟩
  · contradiction

theorem conditions {x : Nat} (init : Started a (start i x s))
    (cert : check a maps (host.router.allow a.pool) w)
    (facts : RuntimeFacts a host parent) (input : Fields.Valid w parent i s)
    (calls : Calls a host (start i x s) w parent) :
    Conditions args a maps host (start i x s) := by
  intro k j rest pc t log reached pt mem eq
  subst pc
  have seen := Fields.visit (j := j) (pc := pt.x) init (Bool.and_eq_true_iff.mp cert).1 facts input calls
    (t := t) ⟨k,rest,log,reached⟩
  simp only [check,Bool.and_eq_true,List.all_eq_true] at cert
  obtain ⟨pass,ok⟩ := cert.2 j seen.1 pt mem
  exact ⟨infer_sound (domain := integers) init ⟨k,rest,log,reached⟩
    (sources facts (fun _ _ => Fields.visit init cert.1 facts input calls) ok) log,pass⟩

theorem binary {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (parent : Parent H) (w : Layout),
        check a (plans m args a b) (host.router.allow a.pool) w →
        RuntimeFacts a host parent → ∀ i x y (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Fields.Valid w parent i s → Calls a host (start i x s) w parent →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,_,proof⟩ := Stack.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host parent w cert facts i x y s ent input calls
  apply proof host i x y s ent
  apply conditions _ cert facts input calls
  refine ⟨i,x,s,rfl,?_⟩
  rcases ent with ⟨rfl,rfl⟩ | mem
  · simp [entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Captured
