import BodyLaws
import BodyBranches

/-! Replay of a read and a chain of zero-argument sends. Calls may
    fail. On success each must leave the state untouched apart from
    replacing the receiver by its result. An external read also has
    to select the same value at both concrete instructions. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H}
  {log hist : History} {q : Change} {l : Label}

def Loaded (p : Pool) (vm : Runtime H) (l : Label) (f : State H → Option Value) :=
  ∀ s log t hist, scalar p vm l (.live s log) = .live t hist ↔
    ∃ v, f s = some v ∧ t = put s v ∧ hist = log

def Stable (p : Pool) (vm : Runtime H) : Input → Prop
  | .self _ | .local .. => True
  | .external a b => ∃ f, Loaded p vm a f ∧ Loaded p vm b f

def Pure (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s v log t hist, scalar p vm l (.live (put s v) log) = .live t hist →
    ∃ w, t = put s w ∧ hist = log

def Accept (need : Contracts.Return) (v : Value) := need.info.ok v

def Post (p : Pool) (vm : Runtime H) (l : Label) (need : Contracts.Return) :=
  ∀ s log t hist v rest, scalar p vm l (.live s log) = .live t hist →
    t.stack = v :: rest → Accept need v

def slot (q : Change) : Option Nat :=
  match q.base,q.calls with
  | .local n _,[] => some n
  | _,_ => none

def last (q : Change) := q.calls.getLast?.getD q.base.first

-- Only the final result needs to satisfy the chosen return condition. For a local
-- variable this fact is needed only at entry to this particular site.
structure PurePath (p : Pool) (vm : Runtime H) (q : Change) : Prop where
  stable : Stable p vm q.base
  calls : ∀ l ∈ q.calls, Pure p vm l
  final : slot q = none → Post p vm (last q) q.post

-- A successful miss may update the state. The second call is only
-- required to hit if the first result goes down the truthy arm.
def Cached (p : Pool) (vm : Runtime H) (l : Label) (need : Contracts.Return) :=
  ∀ s log t hist, scalar p vm l (.live (put s s.self) log) = .live t hist →
    ∃ (u : State H) (v : Value), Accept need v ∧ t = put u v ∧ hist = log ∧
      (v ≠ .nil → scalar p vm l (.live (put u u.self) log) = .live t hist)

def Protected (p : Pool) (vm : Runtime H) (base : Input) (g : Gate) : Prop :=
  PurePath p vm (g.read base) ∧
    ∀ after, Fallthrough.passes (g.read base).onFallthrough [g.jump after]

def Rules (p : Pool) (vm : Runtime H) (q : Change) :=
  Pred.Rules p vm q.filters ∧
    (PurePath p vm q ∨ ∃ e l, q.base = .self e ∧ q.calls = [l] ∧ Cached p vm l q.post) ∧
    ∀ g ∈ q.gates, Protected p vm q.base g

def InputOK (q : Change) (s : State H) :=
  ∀ n, slot q = some n → ∀ v, s.locals[n]? = some v → Accept q.post v

-- Checkpoints can test the base local before the first send. In
-- that case the condition on the last call is a separate obligation.
def requests (q : Change) : List Contracts.Return :=
  (if q.calls.isEmpty then [q.post] else []) ++
    q.gates.filterMap fun g => if g.calls.isEmpty then some g.post else none

def contextSlot (q : Change) : Option Nat :=
  match q.base with
  | .local n _ => if (requests q).isEmpty then none else some n
  | _ => none

def contextPost (q : Change) : Contracts.Return :=
  if (requests q).all (Contracts.Return.nonFalse.covers ·) then .nonFalse
  else if (requests q).all (Contracts.Return.nonNil.covers ·) then .nonNil
  else .truthy

def Ready (p : Pool) (vm : Runtime H) (q : Change) (s : State H) :=
  Rules p vm q ∧ ∀ n, contextSlot q = some n → ∀ v, s.locals[n]? = some v → Accept (contextPost q) v

private theorem at_slot {x : Change} {n : Nat} (ok : slot x = some n) :
    x.calls = [] ∧ ∃ e, x.base = .local n e := by
  unfold slot at ok
  split at ok
  · rename_i e h k
    cases ok
    exact ⟨k,e,h⟩
  · contradiction

private theorem fromContext (ready : Ready p vm q s) {n e : Nat} {v : Value} {need : Contracts.Return}
    (base : q.base = .local n e) (read : s.locals[n]? = some v) (mem : need ∈ requests q) :
    Accept need v := by
  have someSlot : contextSlot q = some n := by
    simp [contextSlot,base,List.ne_nil_of_mem mem]
  have covered : (contextPost q).covers need := by
    unfold contextPost
    split
    · exact List.all_eq_true.mp (by assumption) need mem
    split
    · exact List.all_eq_true.mp (by assumption) need mem
    · simp [Contracts.Return.covers]
  exact (Contracts.covers_iff _ _).mp covered v (ready.2 n someSlot v read)

private theorem resultOK (ready : Ready p vm q s) : InputOK q s := by
  intro n eq v read
  obtain ⟨nil,e,base⟩ := at_slot eq
  exact fromContext ready base read (by simp [requests,nil])

theorem prefixOK (ready : Ready p vm q s) {g : Gate} (mem : g ∈ q.gates) : InputOK (g.read q.base) s := by
  intro n eq v read
  obtain ⟨nil,e,base⟩ := at_slot eq
  change g.calls = [] at nil
  change q.base = .local n e at base
  rw [Gate.read_post]
  apply fromContext ready base read
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨g,mem,by simp [nil]⟩)

private theorem local_load {n e : Nat} :
    Loaded p vm (word "getlocal_WC_0" (n+3) e) (fun s => s.locals[n]?) := by
  intro s log t hist
  cases found : s.locals[n]? <;>
    simp [scalar,step,advance,localSlot,word,found,record,put,show ¬ n+3 < 3 by omega]
  all_goals constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem loaded {base : Input} (ok : Stable p vm base) :
    ∃ f, Loaded p vm base.first f ∧ Loaded p vm base.next f := by
  cases base with
  | external => exact ok
  | «local» n e => exact ⟨_,local_load,local_load⟩
  | self e =>
    refine ⟨fun s => some s.self,?_,?_⟩ <;> intro s log t hist <;>
      simp [Input.first,Input.next,scalar,step,advance,record,plain,put,eq_comm]

private theorem pure_tail {ls : List Label} {v : Value}
    (clean : ∀ l ∈ ls, Pure p vm l)
    (ok : along p vm ls (.live (put s v) log) = .live t hist) :
    ∃ w, t = put s w ∧ hist = log := by
  induction ls generalizing v with
  | nil => cases ok; exact ⟨_,rfl,rfl⟩
  | cons l ls ih =>
    change along _ _ ls (scalar p vm l (.live (put s v) log)) = _ at ok
    cases go : scalar p vm l (.live (put s v) log) with
    | stop => rw [go,stopped] at ok; contradiction
    | live u h =>
      obtain ⟨w,rfl,rfl⟩ := clean l (by simp) s v log u h go
      rw [go] at ok
      exact ih (fun l m => clean l (List.mem_cons_of_mem _ m)) ok

private theorem end_value (laws : PurePath p vm q)
    (ok : along p vm q.initial (.live s log) = .live t hist)
    {v : Value} (stk : t.stack = v :: s.stack) (input : InputOK q s) :
    Accept q.post v := by
  cases h : slot q with
  | none =>
    have final := laws.final h
    have endOp : q.initial.getLast? = some (last q) := by
      cases xs : q.calls with
      | nil => simp [Change.initial,last,xs]
      | cons l ls =>
        simp [Change.initial,last,xs]
        cases h : (l :: ls).getLast? with
        | some => rfl
        | none => simp at h
    obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp endOp
    rw [eq] at ok
    simp only [along,List.foldl_append,List.foldl_cons,List.foldl_nil] at ok
    cases go : along p vm pre (.live s log) with
    | stop =>
      unfold along at go
      rw [go] at ok
      contradiction
    | live u h =>
      unfold along at go
      rw [go] at ok
      exact final u h t hist v _ ok stk
  | some n =>
    have no := input n h
    rcases q with ⟨base,ls,trail,consume,excludeNil,filters,allowFalse,gates⟩
    cases base <;> cases ls <;> simp [slot] at h
    rename_i i e
    subst n
    obtain ⟨w,found,rfl,_⟩ := (local_load (n := i) (e := e) (p := p) (vm := vm) s log t hist).mp ok
    simp [put] at stk
    dsimp only at found
    exact no v (by rw [found,stk])

theorem unchanged (ready : PurePath p vm q ∧ InputOK q s)
    (ok : along p vm q.initial (.live s log) = .live t hist) :
    ∃ v, Accept q.post v ∧ t = put s v ∧ hist = log ∧
      along p vm q.again (.live s log) = .live t hist := by
  obtain ⟨f,first,next⟩ := loaded ready.1.stable
  have path := ok
  change along _ _ q.calls (scalar p vm q.base.first _) = _ at ok
  cases go : scalar p vm q.base.first (.live s log) with
  | stop => rw [go,stopped] at ok; contradiction
  | live u h =>
    obtain ⟨w,found,baseEq,history⟩ := (first s log u h).mp go
    subst u h
    rw [go] at ok
    obtain ⟨v,eq,logEq⟩ := pure_tail ready.1.calls ok
    refine ⟨v,end_value ready.1 path (by rw [eq];rfl) ready.2,eq,logEq,?_⟩
    change along _ _ q.calls (scalar p vm q.base.next _) = _
    rw [(next s log (put s w) log).mpr ⟨w,found,rfl,rfl⟩]
    exact ok

theorem replay (ready : Ready p vm q s)
    (ok : along p vm q.initial (.live s log) = .live t hist) :
    ∃ (u : State H) (v : Value), Accept q.post v ∧ t = put u v ∧ hist = log ∧
      (v ≠ .nil → along p vm q.again (.live u log) = .live t hist) := by
  rcases ready.1.2.1 with path|⟨e,l,base,calls,repeatable⟩
  · obtain ⟨v,nf,eq,recorded,again⟩ := unchanged ⟨path,resultOK ready⟩ ok
    exact ⟨s,v,nf,eq,recorded,fun _ => again⟩
  · simp only [Change.initial,base,calls,Input.first] at ok
    simp only [Change.again,base,calls,Input.next]
    exact repeatable s log t hist ok

end Site.Exec.Replay
