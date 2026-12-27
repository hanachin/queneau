import JumpDecision
import BodyProjection

/-! Entry obligations for every body, including unchanged owners of
    changed handlers. The static host premise is sufficient. The finer
    whole-execution theorem only requires silence on the extra visits. -/
namespace Site.Exec.Jumps
open Flow Flow.Machine Stack Stack.Origin Stack.Context Stack.Context.Dependencies

variable {H α : Type} {a b : Image} {host : Host H} {indices : Masks}
  {s : State H} {i x y : Nat} {m : Nat} {args : List String}

def scopeOK (b : Image) (i : Nat) :=
  let keys := Scope.scope b i
  keys.contains i && Scope.containsHandlers b keys

def sites (b : Image) (indices : Masks) (i : Nat) : List (Nat × Nat) :=
  (Scope.scope b i).flatMap fun j => (indices j).map (j,·)

-- Does not depend on runtime reachability. A host that can interrupt
-- other instructions in the same frame may instead use 'binary'.
def Quiet (host : Host H) (keys : List (Nat × Nat)) :=
  ∀ loc ∈ keys, ∀ s, (host.vm loc.1).interrupt s = .ok s

theorem sufficient (init : Started b (start i y s)) (closed : scopeOK b i)
    (calls : Scope.Opaque b host) (quiet : Quiet host (sites b indices i)) :
    Idle b host indices (start i y s) := by
  intro n j r pc t log hit mem
  have route : Scope.Targets b host (start i y s) (Scope.scope b i) := by
    intro k _ _ _ _ _ _ _ other
    simp [calls k] at other
  simp only [scopeOK,Bool.and_eq_true,List.contains_iff_mem] at closed
  have visit : At b host (start i y s) j pc t := ⟨n,r,log,hit⟩
  have inside := Scope.within init closed.1 closed.2 route visit
  apply quiet (j,pc) _ t
  exact List.mem_flatMap.mpr ⟨j,inside,List.mem_map.mpr ⟨pc,List.contains_iff_mem.mp mem,rfl⟩⟩

def audit (f : Scheme α) (m : Nat) (args : List String) (left right : IBF.Input) :
    Except String (Option (Context.Rows α)) := do
  let some (a,b) ← readPair args left right | return none
  if accept m args a b && (List.range b.bodies.size).all (scopeOK b) then
    return f.inventory args a (maps m args a b)
  return none

variable {left right : IBF.Input} {reports : Context.Rows α} {f : Scheme α}

private theorem report (ok : audit f m args left right = .ok (some reports)) :
    ∃ a b n, readPair args left right = .ok (some (a,b)) ∧
      verify m args left right = .ok (some n) ∧
      (∀ i, i < b.bodies.size → scopeOK b i) ∧
      f.inventory args a (maps m args a b) = some reports := by
  cases hl : readPair args left right <;>
    simp [audit,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · rename_i h
    have pass : accept m args a b := h.1
    let n := ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
    exact ⟨a,b,n,rfl,by simp [verify,evaluate,hl,bind,Except.bind,pure,Except.pure,pass,n],h.2,Except.ok.inj ok⟩
  · simp at ok

theorem file (ok : audit f m args left right = .ok (some reports)) :
    ∃ a b n, readPair args left right = .ok (some (a,b)) ∧
      verify m args left right = .ok (some n) ∧
      reports.length = a.bodies.size ∧ reports.length = b.bodies.size ∧
      ∀ i, i < a.bodies.size → ∃ cs, reports[i]? = some cs ∧
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host → f.Holds args a host s x cs →
        Quiet host (sites b (mask m args a b) i) →
        Agreement a b host (mask m args a b) (start i x s) (start i y s) := by
  obtain ⟨a,b,n,l,prod,bounds,inv⟩ := report ok
  obtain ⟨a',b',l',_,h,_,proof⟩ := binary prod
  rw [l] at l'
  cases l'
  obtain ⟨size,cert⟩ := f.indexed inv
  refine ⟨a,b,n,l,prod,size,size.trans h.size,?_⟩
  intro i hi
  have row := List.getElem?_eq_getElem (l := reports) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H host x y s ent calls facts quiet
  have calls' : Scope.Opaque b host := by unfold Scope.Opaque; rw [← h.pool]; exact calls
  apply proof host i x y s ent
  · apply f.conditions ((cert i hi).trans row) _ calls facts
    refine ⟨i,x,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  · intro j l _
    rw [calls' j]
  · apply sufficient _ (bounds i (h.size ▸ hi)) calls' quiet
    refine ⟨i,y,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).2))

theorem projection (p : Dependencies f) (ok : audit f m args left right = .ok (some reports)) :
    ∃ a b n, readPair args left right = .ok (some (a,b)) ∧
      verify m args left right = .ok (some n) ∧
      reports.length = a.bodies.size ∧ reports.length = b.bodies.size ∧
      ∀ i, i < a.bodies.size → ∃ cs, reports[i]? = some cs ∧
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host →
        (p.Admissible args a host x cs (p.context cs s) (fun n => s.locals[n]?) ∨
          ∃ xs, (p.required (atIndex a i) cs).isSome ∧
            Enters host.router (atIndex a i) xs x s ∧ p.Admissible args a host x cs none (inputAt (atIndex a i) xs)) →
        Quiet host (sites b (mask m args a b) i) →
        Agreement a b host (mask m args a b) (start i x s) (start i y s) := by
  obtain ⟨a,b,n,l,prod,sz,sz',cert⟩ := file ok
  refine ⟨a,b,n,l,prod,sz,sz',?_⟩
  intro i hi
  obtain ⟨cs,row,proof⟩ := cert i hi
  refine ⟨cs,row,?_⟩
  intro H host x y s ent calls h
  apply proof host x y s ent calls
  rcases h with direct | ⟨xs,selected,bound,admitted⟩
  · exact (p.admissible_iff s).mp direct
  · exact (p.accepts_iff selected bound.bound).mp admitted

end Site.Exec.Jumps
