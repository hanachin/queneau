import BodyDependencies
import BodyInitial
import BodyFile

/-! Turn local dependencies into a contract on a method's arguments.
    If a required local has no guaranteed argument position, report
    that fact and keep the obligation instead of dropping the slot. -/
namespace Site.Exec.Stack.Context.Dependencies
open Flow Flow.Machine

variable {H α : Type} {f : Scheme α} {args : List String} {a : Image} {host : Host H}
  {s t : State H} {cs : List (Claim α)} {i : Nat}

private theorem listed {xs ys : List Nat} {g : Nat → Option Nat} (ok : xs.mapM g = some ys)
    {n : Nat} (mem : n ∈ xs) : ∃ j ∈ ys, g n = some j := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨j,head,rest,tail,rfl⟩ := ok
    rcases List.mem_cons.mp mem with eq | h
    · subst n; exact ⟨j,List.mem_cons_self,head⟩
    · obtain ⟨k,inList,r⟩ := ih tail h
      exact ⟨k,List.mem_cons_of_mem _ inList,r⟩

def Bound (d : Router H) (b : Body) (xs : List Value) (s : State H) :=
  ∃ w pos, bindMethod d (signature b) xs w = some (pos,s.locals,s.world)

def fixed (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  (p.inputs claims).filter (Local.initialized (signature b))

def supplied (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  (p.inputs claims).filter fun n => !Local.initialized (signature b) n

def required (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  (p.supplied b claims).mapM (Local.ordinal (signature b))

def inputAt (b : Body) (xs : List Value) (n : Nat) :=
  if Local.initialized (signature b) n then some Value.nil
  else (Local.ordinal (signature b) n).bind (xs[·]?)

-- A finite list of slots suffices even in a block (after argument
-- destructuring) or when the client provides a state without a binder.
def Admissible (p : Dependencies f) (args : List String) (a : Image) (host : Host H)
    (cs : List (Claim α)) (read : Nat → Option Value) :=
  ∃ sample, f.Holds args a host sample cs ∧ ∀ n ∈ p.inputs cs, sample.locals[n]? = read n

theorem admissible_iff (p : Dependencies f) (s : State H) :
    p.Admissible args a host cs (fun n => s.locals[n]?) ↔ f.Holds args a host s cs := by
  constructor
  · rintro ⟨sample,facts,same⟩; exact p.transfers same facts
  · exact fun facts => ⟨s,facts,fun _ _ => rfl⟩

theorem readBound (p : Dependencies f) {b : Body} {xs : List Value} {d : Router H}
    (ok : (p.required b cs).isSome) (bound : Bound d b xs s) :
    ∀ n ∈ p.inputs cs, s.locals[n]? = inputAt b xs n := by
  obtain ⟨cols,sel⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨w,ord,made⟩ := bound
  intro n mem
  unfold inputAt
  split
  · exact Local.method_nil (by assumption) made
  · rename_i other
    have h : n ∈ p.supplied b cs := List.mem_filter.mpr ⟨mem,by simp [other]⟩
    obtain ⟨j,_,here⟩ := listed sel h
    rw [Local.method_slot here made,here]; rfl

theorem accepts_iff (p : Dependencies f) {xs : List Value} {d : Router H}
    (ok : (p.required (atIndex a i) cs).isSome) (bound : Bound d (atIndex a i) xs s) :
    p.Admissible args a host cs (inputAt (atIndex a i) xs) ↔ f.Holds args a host s cs := by
  have read := p.readBound ok bound
  constructor
  · rintro ⟨sample,facts,same⟩
    exact p.transfers (fun n mem => (same n mem).trans (read n mem).symm) facts
  · exact fun facts => ⟨s,facts,read⟩

theorem arguments (p : Dependencies f) {b : Body} {selected : List Nat}
    (cols : p.required b cs = some selected) {d e : Router H} {xs ys : List Value}
    (left : Bound d b xs s) (right : Bound e b ys t)
    (agree : ∀ j ∈ selected, xs[j]? = ys[j]?) :
    Same (p.inputs cs) s t := by
  have ok := Option.isSome_iff_exists.mpr ⟨_,cols⟩
  intro n mem
  rw [p.readBound ok left n mem,p.readBound ok right n mem]
  unfold inputAt
  split
  · rfl
  · rename_i other
    have h : n ∈ p.supplied b cs := List.mem_filter.mpr ⟨mem,by simp [other]⟩
    obtain ⟨j,inList,here⟩ := listed cols h
    rw [here]
    exact agree j inList

theorem arbitrary (p : Dependencies f) (none : p.inputs cs = [])
    (one : ∃ s, f.Holds args a host s cs) (t : State H) : f.Holds args a host t cs := by
  obtain ⟨s,h⟩ := one
  exact p.transfers (fun _ mem => by simp [none] at mem) h

-- The input to this theorem is the audit of the actual pair of IBFs.
-- Reuse one contract at every matching entry, even if optional or
-- rest arguments, receiver, world and stack differ from the witness.
theorem file (p : Dependencies f) {m : Nat} {x y : IBF.Input} {rows : Rows α}
    (ok : f.audit m args x y = .ok (some rows)) :
    ∃ a b count, Site.readFor args x = .ok (some a) ∧ Site.readFor args y = .ok (some b) ∧
      verify m args x y = .ok (some count) ∧
      rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
      ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
        ∀ {H : Type} (host : Host H) (pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host →
        (p.Admissible args a host cs (fun n => s.locals[n]?) ∨
          ∃ xs, (p.required (atIndex a i) cs).isSome ∧
            Bound host.router (atIndex a i) xs s ∧ p.Admissible args a host cs (inputAt (atIndex a i) xs)) →
        Agreement a b host (start i pc s) (start i pc' s) := by
  obtain ⟨a,b,n,l,r,prod,sz,sz',cert⟩ := f.file ok
  refine ⟨a,b,n,l,r,prod,sz,sz',?_⟩
  intro i hi
  obtain ⟨cs,row,proof⟩ := cert i hi
  refine ⟨cs,row,?_⟩
  intro H host pc pc' s entry calls h
  apply proof host pc pc' s entry calls
  rcases h with direct | ⟨xs,selected,bound,admitted⟩
  · exact (p.admissible_iff s).mp direct
  · exact (p.accepts_iff selected bound).mp admitted

end Site.Exec.Stack.Context.Dependencies
