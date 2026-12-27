import BodyDependencies
import BodyInitial
import BodyFile

/-! Turn local dependencies into a contract on a method's arguments.
    If a required local has no guaranteed argument position, report
    that fact and keep the obligation instead of dropping the slot. -/
namespace Site.Exec.Stack.Context.Dependencies
open Flow Flow.Machine

variable {H α : Type} {f : Scheme α} {args : List String} {a : Image} {host : Host H}
  {pc : Nat} {s t : State H} {cs : List (Claim α)} {i : Nat}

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

def Enters (d : Router H) (b : Body) (xs : List Value) (pc : Nat) (s : State H) :=
  ∃ w pos, bindMethod d (signature b) xs w = some (pos,s.locals,s.world) ∧ (entries b)[pos]? = some pc

theorem Enters.bound {d : Router H} {b : Body} {xs : List Value} (ok : Enters d b xs pc s) :
    Bound d b xs s := by
  obtain ⟨w,pos,made,_⟩ := ok
  exact ⟨w,pos,made⟩

def fixed (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  (p.inputs claims).filter (Local.initialized (signature b))

def supplied (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  (p.inputs claims).filter fun n => !Local.initialized (signature b) n

def required (p : Dependencies f) (b : Body) (claims : List (Claim α)) :=
  if p.contextual claims then none else
    (p.supplied b claims).mapM (Local.position (signature b))

theorem simple (p : Dependencies f) {b : Body} {selected : List Nat}
    (ok : p.required b cs = some selected) :
    Key.initial ∉ p.keys cs ∧ (p.supplied b cs).mapM (Local.position (signature b)) = some selected := by
  simp only [required,contextual] at ok
  split at ok
  · contradiction
  · exact ⟨fun h => by rename_i e; exact e (List.contains_iff_mem.mpr h),ok⟩

def inputAt (b : Body) (xs : List Value) (n : Nat) :=
  if Local.initialized (signature b) n then some Value.nil
  else (Local.position (signature b) n).map (fun j => xs[j]?.getD .nil)

-- Keep the full initial state when any field depends on a reachable
-- array. Simple certificates do not inspect the additional parameter.
def Admissible (p : Dependencies f) (args : List String) (a : Image) (host : Host H)
    (pc : Nat) (cs : List (Claim α)) (full : Option (State H)) (read : Nat → Option Value) :=
  ∃ sample, f.Holds args a host sample pc cs ∧ (∀ n ∈ p.inputs cs, sample.locals[n]? = read n) ∧
    (Key.initial ∈ p.keys cs → full = some sample)

def context (p : Dependencies f) (cs : List (Claim α)) (s : State H) :=
  if p.contextual cs then some s else none

theorem admissible_iff (p : Dependencies f) (s : State H) :
    p.Admissible args a host pc cs (p.context cs s) (fun n => s.locals[n]?) ↔ f.Holds args a host s pc cs := by
  constructor
  · rintro ⟨sample,facts,same,full⟩
    apply p.transfers _ facts
    intro k e
    cases k with
    | slot n => exact same n (p.slot_mem.mpr e)
    | initial =>
      have eq := full e
      simp [context,contextual,e] at eq
      exact eq.symm
  · exact fun facts => ⟨s,facts,fun _ _ => rfl,fun h => by simp [context,contextual,h]⟩

theorem readBound (p : Dependencies f) {b : Body} {xs : List Value} {d : Router H}
    (ok : (p.required b cs).isSome) (bound : Bound d b xs s) :
    ∀ n ∈ p.inputs cs, s.locals[n]? = inputAt b xs n := by
  obtain ⟨cols,eq⟩ := Option.isSome_iff_exists.mp ok
  have sel := (p.simple eq).2
  obtain ⟨w,ord,made⟩ := bound
  intro n mem
  unfold inputAt
  split
  · exact Local.method_nil (by assumption) made
  · rename_i other
    have h : n ∈ p.supplied b cs := List.mem_filter.mpr ⟨mem,by simp [other]⟩
    obtain ⟨j,_,here⟩ := listed sel h
    rw [Local.method_value here made,here]; rfl

theorem accepts_iff (p : Dependencies f) {xs : List Value} {d : Router H}
    (ok : (p.required (atIndex a i) cs).isSome) (bound : Bound d (atIndex a i) xs s) :
    p.Admissible args a host pc cs none (inputAt (atIndex a i) xs) ↔ f.Holds args a host s pc cs := by
  have read := p.readBound ok bound
  obtain ⟨_,cols⟩ := Option.isSome_iff_exists.mp ok
  have empty := (p.simple cols).1
  constructor
  · rintro ⟨sample,facts,same,_⟩
    apply p.transfers _ facts
    intro k h
    cases k with
    | initial => contradiction
    | slot n =>
      have mem := p.slot_mem.mpr h
      exact (same n mem).trans (read n mem).symm
  · exact fun facts => ⟨s,facts,read,fun h => False.elim (empty h)⟩

theorem arguments (p : Dependencies f) {b : Body} {selected : List Nat}
    (cols : p.required b cs = some selected) {d e : Router H} {xs ys : List Value}
    (left : Bound d b xs s) (right : Bound e b ys t)
    (agree : ∀ j ∈ selected, xs[j]? = ys[j]?) :
    Same (p.keys cs) s t := by
  have ok := Option.isSome_iff_exists.mpr ⟨_,cols⟩
  obtain ⟨empty,sel⟩ := p.simple cols
  intro key h
  cases key with
  | initial => contradiction
  | slot n =>
    have mem := p.slot_mem.mpr h
    change s.locals[n]? = t.locals[n]?
    rw [p.readBound ok left n mem,p.readBound ok right n mem]
    unfold inputAt
    split
    · rfl
    · rename_i other
      have item : n ∈ p.supplied b cs := List.mem_filter.mpr ⟨mem,by simp [other]⟩
      obtain ⟨j,inList,here⟩ := listed sel item
      rw [here]
      simp [agree j inList]

theorem arbitrary (p : Dependencies f) (none : p.keys cs = [])
    (one : ∃ s, f.Holds args a host s pc cs) (t : State H) : f.Holds args a host t pc cs := by
  obtain ⟨s,h⟩ := one
  exact p.transfers (fun _ mem => by simp [none] at mem) h

-- The input to this theorem is the audit of the actual pair of IBFs.
-- Slot-only claims can use a distinct witness with different world,
-- receiver or stack. Contextual claims require the original state.
theorem file (p : Dependencies f) {m : Nat} {x y : IBF.Input} {rows : Rows α}
    (ok : f.audit m args x y = .ok (some rows)) :
    ∃ a b count, Site.readPair args x y = .ok (some (a,b)) ∧
      verify m args x y = .ok (some count) ∧
      rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
      ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
        ∀ {H : Type} (host : Host H) (pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host →
        (p.Admissible args a host pc cs (p.context cs s) (fun n => s.locals[n]?) ∨
          ∃ xs, (p.required (atIndex a i) cs).isSome ∧
            Enters host.router (atIndex a i) xs pc s ∧ p.Admissible args a host pc cs none (inputAt (atIndex a i) xs)) →
        Agreement a b host (start i pc s) (start i pc' s) := by
  obtain ⟨a,b,n,l,prod,sz,sz',cert⟩ := f.file ok
  refine ⟨a,b,n,l,prod,sz,sz',?_⟩
  intro i hi
  obtain ⟨cs,row,proof⟩ := cert i hi
  refine ⟨cs,row,?_⟩
  intro H host pc pc' s entry calls h
  apply proof host pc pc' s entry calls
  rcases h with direct | ⟨xs,selected,bound,admitted⟩
  · exact (p.admissible_iff s).mp direct
  · exact (p.accepts_iff selected bound.bound).mp admitted

end Site.Exec.Stack.Context.Dependencies
