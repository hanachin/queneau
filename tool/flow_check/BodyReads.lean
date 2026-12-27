import BodyLaws
import BodyBranches

/-! Replay of a read with a postfix evaluation of positional arguments.
    Calls can fail. A normal return preserves the rest of the stack, the
    world, locals and history. The second load uses its own label. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H}
  {log hist : History} {q : Change} {l : Label}

def Loaded (p : Pool) (vm : Runtime H) (l : Label) (f : State H → Option Value) :=
  ∀ s log t hist, scalar p vm l (.live s log) = .live t hist ↔
    ∃ v, f s = some v ∧ t = put s v ∧ hist = log

def Stable (p : Pool) (vm : Runtime H) : Input → Prop
  | .self _ | .local .. => True
  | .external a b | .captured a b => ∃ f, Loaded p vm a f ∧ Loaded p vm b f

-- A read may consume a receiver and any number of arguments. Its
-- successful execution replaces just those operands with one result.
def consumed (s : State H) (n : Nat) : State H := {s with stack := s.stack.drop (n+1)}

def Pure (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s log t hist, scalar p vm l (.live s log) = .live t hist →
    ∃ w, t = put (consumed s (arity l)) w ∧ hist = log

def Arg (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s log t hist, scalar p vm l (.live s log) = .live t hist →
    ∃ v, t = put s v ∧ hist = log

inductive Clean (p : Pool) (vm : Runtime H) : Nat → List Label → Prop
  | done : Clean p vm 0 []
  | arg {n l rest} : Arg p vm l → Clean p vm (n+1) rest → Clean p vm n (l :: rest)
  | call {n l rest} : arity l ≤ n → Pure p vm l → Clean p vm (n-arity l) rest →
      Clean p vm n (l :: rest)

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
  calls : Clean p vm 0 q.calls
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

theorem local_load {n e : Nat} :
    Loaded p vm (word "getlocal_WC_0" (n+3) e) (fun s => s.locals[n]?) := by
  intro s log t hist
  cases found : s.locals[n]? <;>
    simp [scalar,step,advance,localSlot,word,found,record,put,show ¬ n+3 < 3 by omega]
  all_goals constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem loaded {base : Input} (ok : Stable p vm base) :
    ∃ f, Loaded p vm base.first f ∧ Loaded p vm base.next f := by
  cases base with
  | external | captured => exact ok
  | «local» n e => exact ⟨_,local_load,local_load⟩
  | self e =>
    refine ⟨fun s => some s.self,?_,?_⟩ <;> intro s log t hist <;>
      simp [Input.first,Input.next,scalar,step,advance,record,plain,put,eq_comm]

theorem inert {v : Value} (found : Methods.constant p l = some v) :
    scalar p vm l (.live s log) = .live (put s v) log := by
  cases l
  simp only [Methods.constant] at found
  split at found <;> first | contradiction | cases Option.some.inj found; rfl |
    simp [scalar,step,Flow.Machine.advance,found,record,put]

theorem basic_arg (ok : simpleArg p l) : Arg p vm l := by
  intro s log t hist success
  unfold simpleArg at ok
  split at ok
  · cases success
    exact ⟨_,rfl,rfl⟩
  · rename_i e n
    obtain ⟨v,_,res,h⟩ := (local_load (n := n) (e := e) _ _ _ _).mp success
    exact ⟨v,res,h⟩
  · obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp ok
    rw [inert found] at success
    cases success
    exact ⟨_,rfl,rfl⟩

private theorem pop_push (s : State H) (v : Value) {n k : Nat} (bound : k ≤ n) :
    consumed (put (consumed s k) v) (n-k) = consumed s n := by
  simp [consumed,put,List.drop_drop,show k+1+(n-k) = n+1 by omega]

-- Induct over postfix evaluation, including calls nested in arguments.
-- Every prefix must preserve the entire stack below its live operands.
theorem balanced {n : Nat} {ls : List Label} (clean : Clean p vm n ls) (live : n < s.stack.length)
    (ok : along p vm ls (.live s log) = .live t hist) :
    ∃ w, t = put (consumed s n) w ∧ hist = log := by
  induction clean generalizing s log with
  | done =>
    cases ok
    cases st : t.stack with
    | nil => simp [st] at live
    | cons v tail => exact ⟨v,by simp [consumed,put,st]; rw [← st],rfl⟩
  | @arg n l rest h _ ih =>
    change along _ _ rest (scalar p vm l (.live s log)) = _ at ok
    cases go : scalar p vm l (.live s log) with
    | stop => rw [go,stopped] at ok; contradiction
    | live u h' =>
      obtain ⟨w,rfl,rfl⟩ := h _ _ _ _ go
      rw [go] at ok
      simpa [consumed,put] using ih (s := put s w) (by simp [put,live]) ok
  | @call n l rest bound h _ ih =>
    change along _ _ rest (scalar p vm l (.live s log)) = _ at ok
    cases go : scalar p vm l (.live s log) with
    | stop => rw [go,stopped] at ok; contradiction
    | live u h' =>
      obtain ⟨w,rfl,rfl⟩ := h _ _ _ _ go
      rw [go] at ok
      have next : n-arity l < (put (consumed s (arity l)) w).stack.length := by
        simp [put,consumed]; omega
      simpa only [pop_push s w bound] using ih next ok

private theorem pure_tail {ls : List Label} {v : Value}
    (clean : Clean p vm 0 ls)
    (ok : along p vm ls (.live (put s v) log) = .live t hist) :
    ∃ w, t = put s w ∧ hist = log := by
  simpa [consumed,put] using balanced clean (by simp [put]) ok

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

-- The frame and the replay do not depend on the truth value.
-- Separate this fact from any additional restriction on the result.
theorem same_read {base : Input} {calls : List Label}
    (stable : Stable p vm base) (clean : Clean p vm 0 calls)
    (ok : along p vm (base.first :: calls) (.live s log) = .live t hist) :
    ∃ v, t = put s v ∧ hist = log ∧
      along p vm (base.next :: calls) (.live s log) = .live t hist := by
  obtain ⟨f,first,next⟩ := loaded stable
  change along _ _ calls (scalar p vm base.first _) = _ at ok
  cases go : scalar p vm base.first (.live s log) with
  | stop => rw [go,stopped] at ok; contradiction
  | live u h =>
    obtain ⟨w,found,baseEq,history⟩ := (first s log u h).mp go
    subst u h
    rw [go] at ok
    obtain ⟨v,eq,logEq⟩ := pure_tail clean ok
    refine ⟨v,eq,logEq,?_⟩
    change along _ _ calls (scalar p vm base.next _) = _
    rw [(next s log (put s w) log).mpr ⟨w,found,rfl,rfl⟩]
    exact ok

theorem unchanged (ready : PurePath p vm q ∧ InputOK q s)
    (ok : along p vm q.initial (.live s log) = .live t hist) :
    ∃ v, Accept q.post v ∧ t = put s v ∧ hist = log ∧
      along p vm q.again (.live s log) = .live t hist := by
  obtain ⟨v,eq,logEq,back⟩ := same_read ready.1.stable ready.1.calls ok
  exact ⟨v,end_value ready.1 ok (by rw [eq];rfl) ready.2,eq,logEq,back⟩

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
