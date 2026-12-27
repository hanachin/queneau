import BranchDecision
import JumpEntry

/-! Every entry, including omitted optional arguments and unchanged
    owners of modified handlers. A precise premise applies to actual
    marked visits. A stronger static one is independent of the run. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Stack.Origin Stack.Context Stack.Context.Dependencies
open Site.Exec.Jumps (Masks scopeOK Quiet sites VisibleAgreement)

variable {H α : Type} {a b : Image} {host : Host H} {indices required : Masks}
  {s : State H} {i x y : Nat} {m : Nat} {args : List String}

theorem sufficient (init : Started b (start i y s)) (closed : scopeOK b i)
    (calls : Scope.Opaque b host) (quiet : Quiet host (sites b required i)) :
    Silent b host indices required (start i y s) := by
  intro j pc r t log seen mem
  obtain ⟨n,real,hit⟩ := seen.actual_state
  have route : Scope.Targets b host (start i y s) (Scope.scope b i) := by
    intro k _ _ _ _ _ _ _ other
    simp [calls k] at other
  simp only [scopeOK,Bool.and_eq_true,List.contains_iff_mem] at closed
  have visit : At b host (start i y s) j pc t := ⟨n,r,real,hit⟩
  have inside := Scope.within init closed.1 closed.2 route visit
  have full := quiet (j,pc)
    (List.mem_flatMap.mpr ⟨j,inside,List.mem_map.mpr ⟨pc,List.contains_iff_mem.mp mem,rfl⟩⟩)
  exact ⟨fun _ _ _ _ => full _,fun _ => full _⟩

def Permits (a : Image) (host : Host H) (mask required : Masks) (i x : Nat) (s : State H) :=
  Quiet host (sites a required i) ∨ Silent a host mask required (start i x s)

def audit (f : Scheme α) (m : Nat) (args : List String) (left right : IBF.Input) :
    Except String (Option (Context.Rows α)) := do
  let some (a,b) ← readPair args left right | return none
  if accept m args a b && ((List.range a.bodies.size).all (scopeOK a) && (List.range b.bodies.size).all (scopeOK b)) then
    return f.inventory args a (maps m args a b)
  return none

variable {left right : IBF.Input} {reports : Context.Rows α} {f : Scheme α}

private theorem report (ok : audit f m args left right = .ok (some reports)) :
    ∃ a b n, readPair args left right = .ok (some (a,b)) ∧
      verify m args left right = .ok (some n) ∧
      ((∀ i, i < a.bodies.size → scopeOK a i) ∧ (∀ i, i < b.bodies.size → scopeOK b i)) ∧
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
        Permits a host (leftMask m args a b) (leftDue m args a b) i x s →
        Permits b host (rightMask m args a b) (rightDue m args a b) i y s →
        VisibleAgreement a b host (leftMask m args a b) (rightMask m args a b)
          (start i x s) (start i y s) := by
  obtain ⟨a,b,n,l,prod,bounds,inv⟩ := report ok
  obtain ⟨a',b',l',pass,proof⟩ := binary prod
  rw [l] at l'
  cases l'
  have h := (accepted pass).2.1
  obtain ⟨size,cert⟩ := f.indexed inv
  refine ⟨a,b,n,l,prod,size,size.trans h.size,?_⟩
  intro i hi
  have row := List.getElem?_eq_getElem (l := reports) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H host x y s ent calls facts leftOK rightOK
  have calls' : Scope.Opaque b host := by unfold Scope.Opaque; rw [← h.pool]; exact calls
  have beginA : Started a (start i x s) := by
    refine ⟨i,x,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  have beginB : Started b (start i y s) := by
    refine ⟨i,y,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).2))
  apply proof host i x y s ent
  · exact f.visit ((cert i hi).trans row) beginA calls facts
  · intro j l _
    rw [calls j]
  · intro j l _
    rw [calls' j]
  · exact leftOK.elim (sufficient beginA (bounds.1 i hi) calls) id
  · exact rightOK.elim (sufficient beginB (bounds.2 i (h.size ▸ hi)) calls') id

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
        Permits a host (leftMask m args a b) (leftDue m args a b) i x s →
        Permits b host (rightMask m args a b) (rightDue m args a b) i y s →
        VisibleAgreement a b host (leftMask m args a b) (rightMask m args a b)
          (start i x s) (start i y s) := by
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

end Site.Exec.Elision
