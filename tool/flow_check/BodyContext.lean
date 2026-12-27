import BodyScope

/-! Compose independent analyses. A certificate enumerates the input
    and host contracts needed at a chosen entry and its handlers.
    No runtime paths, numbers of visits or simulated final results
    are arguments of a contract. Missing analyses fail the whole entry. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine Origin

structure Scheme (α : Type) where
  inspect : List String → Image → Nat → Nat → Nat → Part → Option α
  -- The start PC distinguishes omitted positional arguments from
  -- explicit nil arguments, even with identical initial locals.
  requires : {H : Type} → List String → Image → Host H → State H → Nat → Nat → α → Prop
  sound : ∀ {H : Type} {args a root i pc part r} {host : Host H} {s t : State H} {x : Nat},
    inspect args a root i pc part = some r →
    Started a (start root x s) → At a host (start root x s) i pc t →
    Scope.Opaque a host → requires args a host s x i r →
    ∀ log, Need args a.pool (host.vm i) t log part

variable {α β H : Type}

def Scheme.orElse (f : Scheme α) (g : Scheme β) : Scheme (α ⊕ β) where
  inspect args a root i pc part :=
    match f.inspect args a root i pc part with
    | some r => some (.inl r)
    | none => (g.inspect args a root i pc part).map Sum.inr
  requires args a host s x i
    | .inl r => f.requires args a host s x i r
    | .inr r => g.requires args a host s x i r
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req
    split at ok
    · cases ok
      exact f.sound (by assumption) init seen calls req
    · obtain ⟨u,cert,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact g.sound cert init seen calls req

structure Claim (α : Type) where
  index : Nat
  pc : Nat
  demand : α
  deriving DecidableEq

def Scheme.point (f : Scheme α) (args : List String) (a : Image) (root i : Nat) (p : Point) :
    Option (List (Claim α)) :=
  match p.part with
  | .same | .endPC | .terminal _ => some []
  | part => (f.inspect args a root i p.x part).map fun r => [⟨i,p.x,r⟩]

def collect (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let here ← f x
    return here ++ (← collect f xs)

theorem contained {f : α → Option (List β)} {xs : List α} {ys : List β}
    (ok : collect f xs = some ys) {x : α} (mem : x ∈ xs) :
    ∃ zs, f x = some zs ∧ ∀ z ∈ zs, z ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons head rest ih =>
    simp [collect,Option.bind_eq_some_iff] at ok
    obtain ⟨l,left,r,right,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨l,left,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨zs,found,sub⟩ := ih right tail
      exact ⟨zs,found,fun z h => List.mem_append_right _ (sub z h)⟩

def Scheme.gather (f : Scheme α) (args : List String) (a : Image) (maps : Maps)
    (root : Nat) : Option (List (Claim α)) := do
  let indices := Scope.scope a root
  guard (indices.contains root && Scope.containsHandlers a indices)
  collect (fun i => collect (f.point args a root i) (maps i)) indices

-- The per-edit report is restricted to changed roots. A whole-file
-- check must gather claims even for an unchanged owner of a handler.
def Scheme.analyze (f : Scheme α) (args : List String) (a : Image) (maps : Maps)
    (root : Nat) : Option (List (Claim α)) :=
  if (maps root).isEmpty then none else f.gather args a maps root

def Scheme.Holds (f : Scheme α) (args : List String) (a : Image) (host : Host H)
    (s : State H) (x : Nat) (claims : List (Claim α)) :=
  ∀ c ∈ claims, f.requires args a host s x c.index c.demand

variable {a : Image} {host : Host H} {s : State H} {args : List String} {maps : Maps}
  {root x : Nat} {claims : List (Claim α)}

theorem Scheme.visit (f : Scheme α)
    (ok : f.gather args a maps root = some claims)
    (init : Started a (start root x s)) (calls : Scope.Opaque a host)
    (facts : f.Holds args a host s x claims) :
    ∀ i (p : Point), p ∈ maps i → ∀ t, At a host (start root x s) i p.x t →
      ∀ log, Need args a.pool (host.vm i) t log p.part ∧ localOnly (host.router.allow a.pool i) p.part := by
  intro i p member t seen log
  simp [gather,guard,Option.bind_eq_some_iff] at ok
  have routes : Scope.Targets a host (start root x s) (Scope.scope a root) := by
    intro u _ _ _ _ _ _ _ route
    simp [calls u] at route
  have here := Scope.within init ok.1.1 ok.1.2 routes seen
  obtain ⟨_,found,inside⟩ := contained ok.2 here
  obtain ⟨_,row,sub⟩ := contained found member
  refine ⟨?_,by rw [calls i]; exact unrestricted _⟩
  unfold point at row
  split at row
  · rw [show p.part = .same from by assumption]; trivial
  · rw [show p.part = .endPC from by assumption]; trivial
  · rename_i e h
    rw [h]
    trivial
  · obtain ⟨r,source,rfl⟩ := Option.map_eq_some_iff.mp row
    exact f.sound source init seen calls (facts _ (inside _ (sub _ (List.mem_singleton_self _)))) log

theorem Scheme.conditions (f : Scheme α)
    (ok : f.gather args a maps root = some claims)
    (init : Started a (start root x s)) (calls : Scope.Opaque a host)
    (facts : f.Holds args a host s x claims) :
    Conditions args a maps host (start root x s) := by
  intro k i rest pc t log run p member eq
  subst pc
  exact f.visit ok init calls facts i p member t ⟨k,rest,log,run⟩ log

theorem Scheme.gathered (f : Scheme α) {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readPair args left right = .ok (some (a,b)) ∧
      ∀ i claims, f.gather args a (plans m args a b) i = some claims →
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host → f.Holds args a host s x claims →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,_,proof⟩ := Stack.binary ok
  refine ⟨a,b,l,?_⟩
  intro i facts checked H host x y s ent calls inputs
  apply proof host i x y s ent
  apply f.conditions checked _ calls inputs
  refine ⟨i,x,s,rfl,?_⟩
  rcases ent with ⟨rfl,rfl⟩ | mem
  · simp [entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

theorem Scheme.binary (f : Scheme α) {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readPair args left right = .ok (some (a,b)) ∧
      ∀ i claims, f.analyze args a (plans m args a b) i = some claims →
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host → f.Holds args a host s x claims →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,proof⟩ := f.gathered ok
  refine ⟨a,b,l,?_⟩
  intro i claims checked
  unfold analyze at checked
  split at checked
  · contradiction
  · exact proof i claims checked

end Site.Exec.Stack.Context
