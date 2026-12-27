import BodyLocals

/-! Lift a type declared on an actual argument to all reads of the
    corresponding private, unassigned formal in all invocations.
    A resumed caller is not a new invocation. Check every parked frame. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

variable {H : Type}

def directOnly (a : Image) (i : Nat) :=
  a.bodies.toList.all fun b => (rows b).all (·.child != i+1)

def parameter (a : Image) (i n : Nat) : Option Nat := do
  let b := atIndex a i
  let k ← ordinal (signature b) n
  guard (b.code.toList.all (unwritten n ·.label) && directOnly a i)
  return k

def values (l : Label) (s : State H) : List Value :=
  match l.operands with
  | .call _ _ argc _ :: _ => (s.stack.take argc).reverse
  | _ => []

-- Only actual invocations supply an argument. The caller never supplies
-- a fact about the slot after running a callee or executing a handler.
def Passed (a : Image) (host : Host H) (initial : Process H) (i arg : Nat)
    (domain : Nat → Prop) :=
  ∀ j pc s op q, At a host initial j pc s →
    fetch (atIndex a j) pc = some op → ¬host.router.allow a.pool j op.label →
    prepare host.router a.pool (signatures a) j op.label s = some q → q.target = i →
    ∃ v, (values op.label s)[arg]? = some v ∧ IsNumber domain v

structure Supplied (a : Image) (host : Host H) (initial : Process H) (i n arg : Nat)
    (domain : Nat → Prop) : Prop where
  privacy : Private a host i n
  initialSlot : ∀ pc s, initial = start i pc s → Slot domain s n
  passed : Passed a host initial i arg domain

variable {a : Image} {host : Host H} {initial : Process H}
  {i n arg j : Nat} {s : State H} {domain : Nat → Prop}

theorem no_handler (cert : directOnly a i) {h : Handler} (present : h ∈ rows (atIndex a j))
    (positive : h.child ≠ 0) : h.child-1 ≠ i := by
  cases hb : a.bodies[j]? with
  | none =>
    simp [atIndex,hb,rows,missing,table] at present
  | some b =>
    simp only [atIndex,hb,Option.getD_some] at present
    have all := List.all_eq_true.mp cert b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))
    have ok := List.all_eq_true.mp all h present
    simp at ok
    omega

theorem supplied_args {l : Label} {q : Request H}
    (made : prepare host.router a.pool (signatures a) j l s = some q) :
    q.caller.locals = s.locals ∧
      bindMethod host.router (signature (atIndex a q.target)) (values l s) s.world =
        some (q.ordinal,q.callee.locals,q.callee.world) := by
  unfold prepare at made
  split at made
  · simp [Option.bind_eq_some_iff,guard] at made
    obtain ⟨_,w⟩ := made
    split at w
    · simp [Option.bind_eq_some_iff] at w
      obtain ⟨target,_,pos,locals,world,ok,out⟩ := w
      cases out
      exact ⟨rfl,ok⟩
    · contradiction
  · contradiction

private def Held (domain : Nat → Prop) (i n j : Nat) (s : State H) :=
  j = i → Slot domain s n

private def TopOK (a : Image) (domain : Nat → Prop) (i n j : Nat) : Place H → Prop
  | .pc _ s => Held domain i n j s
  | .trap hs _ s => Held domain i n j s ∧ ∀ h ∈ hs, h ∈ rows (atIndex a j)
  | .done _ => True

private def Safe (a : Image) (domain : Nat → Prop) (i n : Nat) (x : Process H) :=
  TopOK a domain i n x.index x.top.place ∧
    ∀ f ∈ x.rest, Held domain i n f.index f.state

private theorem carry {t : State H} (old : Held domain i n j s)
    (same : j = i → t.locals[n]? = s.locals[n]?) : Held domain i n j t := by
  intro eq
  obtain ⟨v,read,ok⟩ := old eq
  exact ⟨v,(same eq).trans read,ok⟩

private theorem ordinary (privacy : Private a host i n) {op : Op} {pc : Nat}
    (held : Held domain i n j s)
    (here : fetch (atIndex a j) pc = some op) (safe : j = i → unwritten n op.label)
    (log : History) : TopOK a domain i n j
      (tick a.pool (service host j) (atIndex a j) ⟨.pc pc s,log⟩).place := by
  have kept : j = i → Keeps n s (step a.pool (host.vm j) op.label s).2 := by
    rintro rfl
    exact step_keeps privacy _ _ (safe rfl)
  simp only [tick,here,service]
  cases h : (step a.pool (host.vm j) op.label s).2 with
  | take k t =>
    rw [h] at kept
    exact carry held kept
  | stop r =>
    rw [h] at kept
    cases r with
    | raised => exact ⟨carry held kept,active_rows _ _⟩
    | _ => trivial

private theorem restored {f : Saved H} {r : Result H} {log : History}
    (priv : Private a host i n) (held : Held domain i n f.index f.state) :
    TopOK a domain i n f.index (back a host j f r log).place := by
  have same (t : State H) : Held domain i n f.index
      (match f.token with
       | none => {f.state with world := t.world}
       | some v =>
         let (ls,w) := host.restore f.index j v f.state t
         {f.state with locals := ls,world := w}) := by
    apply carry held
    intro eq
    subst i
    cases tag : f.token with
    | none => rfl
    | some v => exact priv.restore j v _ _
  cases r with
  | returned v t =>
    simp only [back]
    split
    · trivial
    · exact same t
  | raised v t => exact ⟨same t,active_rows _ _⟩
  | invalid => trivial

private theorem handler {rest : List (Saved H)} {h : Handler} (only : directOnly a i)
    (mem : h ∈ rows (atIndex a j)) (held : Held domain i n j s)
    (parked : ∀ f ∈ rest, Held domain i n f.index f.state) (v : Value) (log : History) :
    Safe a domain i n (enter a host j rest h v s log) := by
  unfold enter
  split
  · split
    · exact ⟨trivial,parked⟩
    · rename_i good
      have no : h.child-1 ≠ i := no_handler only mem (by
        simp only [Bool.or_eq_true,beq_iff_eq,not_or] at good
        exact good.2)
      refine ⟨fun eq => (no eq).elim,?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | tail
      · exact held
      · exact parked _ tail
  · rename_i other
    simp only [handle,if_neg other]
    split
    · exact ⟨trivial,parked⟩
    · exact ⟨held,parked⟩

private theorem call {rest : List (Saved H)} {pc : Nat} {op : Op}
    (supplied : Supplied a host initial i n arg domain)
    (form : ordinal (signature (atIndex a i)) n = some arg)
    (held : Held domain i n j s) (parked : ∀ f ∈ rest, Held domain i n f.index f.state)
    (seen : At a host initial j pc s) (here : fetch (atIndex a j) pc = some op)
    (route : ¬host.router.allow a.pool j op.label) (log : History) :
    Safe a domain i n (invoke a host j rest op s log) := by
  simp only [invoke]
  split
  · exact ⟨trivial,parked⟩
  rename_i q made
  obtain ⟨preserved,bound⟩ := supplied_args made
  split
  · exact ⟨trivial,parked⟩
  refine ⟨?_,?_⟩
  · intro eq
    obtain ⟨v,source,known⟩ := supplied.passed j pc s op q seen here route made eq
    change q.target = i at eq
    rw [eq] at bound
    exact ⟨v,(method_slot form bound).trans source,known⟩
  · intro f member
    rcases List.mem_cons.mp member with rfl | tail
    · exact carry held (fun _ => congrArg (·[n]?) preserved)
    · exact parked _ tail

private theorem preserved (cert : parameter a i n = some arg)
    (assume : Supplied a host initial i n arg domain) (x : Process H)
    (reach : ∃ k, Stack.run a host k initial = x) (ok : Safe a domain i n x) :
    Safe a domain i n (Stack.advance a host x) := by
  simp [parameter,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨j,rest,⟨place,log⟩⟩ := x
  obtain ⟨k,here⟩ := reach
  obtain ⟨top,parked⟩ := ok
  cases place with
  | pc pc s =>
    simp only [Stack.advance]
    split
    · exact ⟨trivial,parked⟩
    rename_i op found
    split
    · refine ⟨ordinary assume.privacy top found ?_ _,parked⟩
      intro eq
      change j = i at eq
      subst j
      obtain ⟨idx,bound,h⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
      rw [← h]
      exact cert.2.1 idx bound
    · exact call assume cert.1 top parked ⟨k,rest,log,here⟩ found (by assumption) _
  | trap list v s =>
    simp only [Stack.advance]
    split
    · split
      · exact ⟨trivial,parked⟩
      · rename_i w t result
        refine ⟨⟨carry top.1 ?_,top.2⟩,parked⟩
        intro eq
        change j = i at eq
        subst j
        exact assume.privacy.pop v s w t result
    · rename_i h chosen
      exact handler cert.2.2 (top.2 h (List.mem_of_find?_eq_some chosen)) top.1 parked _ _
  | done r =>
    cases rest with
    | nil => exact ⟨trivial,parked⟩
    | cons f tail =>
      exact ⟨restored assume.privacy (parked f (by simp)),fun g mem => parked g (List.mem_cons_of_mem _ mem)⟩

theorem slot {pc : Nat} (cert : parameter a i n = some arg)
    (init : Started a initial) (given : Supplied a host initial i n arg domain)
    (seen : At a host initial i pc s) : Slot domain s n := by
  have all (k : Nat) : Safe a domain i n (Stack.run a host k initial) := by
    induction k with
    | zero =>
      obtain ⟨j,x,t,h,_⟩ := init
      rw [h]
      refine ⟨?_,by simp [Stack.run,walk,start]⟩
      intro eq
      change j = i at eq
      subst j
      exact given.initialSlot _ _ h
    | succ k ih =>
      change Safe a domain i n (walk _ (k+1) initial)
      rw [walk_add]
      exact preserved cert given _ ⟨k,rfl⟩ ih
  obtain ⟨k,rest,log,reached⟩ := seen
  have ok := all k
  rw [reached] at ok
  exact ok.1 rfl

-- Without a proved private formal, retain an obligation at every read.
def Input (a : Image) (host : Host H) (initial : Process H) (i n pc : Nat) (domain : Nat → Prop) :=
  match parameter a i n with
  | some arg => Supplied a host initial i n arg domain
  | none => ∀ s, At a host initial i pc s → Slot domain s n

theorem read_slot {pc : Nat} (init : Started a initial)
    (given : Input a host initial i n pc domain) :
    ∀ s, At a host initial i pc s → Slot domain s n := by
  unfold Input at given
  split at given
  · exact fun _ seen => slot (by assumption) init given seen
  · exact given

def Premise (args : List String) (a : Image) (host : Host H) (initial : Process H)
    (i pc : Nat) (part : Part) (domain : Nat → Prop) : Requirement → Prop
  | .number x ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ t =>
    Input a host initial i n x domain ∧ Standard a.pool (host.vm i) domain false t
  | .reversed n t =>
    Input a host initial i n pc domain ∧ Standard a.pool (host.vm i) domain true t
  | other => Requires args a host initial i pc part domain other

variable {args : List String} {maps : Maps}

theorem implies {pc : Nat} {part : Part} {r : Requirement} (init : Started a initial)
    (given : Premise args a host initial i pc part domain r) :
    Requires args a host initial i pc part domain r := by
  unfold Premise at given
  split at given
  · exact ⟨read_slot init given.1,given.2⟩
  · exact ⟨read_slot init given.1,given.2⟩
  · exact given

def Inputs (args : List String) (a : Image) (maps : Maps) (host : Host H)
    (initial : Process H) (domain : Nat → Prop) :=
  ∀ i, ∀ point ∈ maps i,
    let allow := host.router.allow a.pool i
    localOnly allow point.part ∧ Premise args a host initial i point.x point.part domain
      (infer (atIndex a i) allow point.x point.part)

theorem sources (init : Started a initial) (given : Inputs args a maps host initial domain) :
    Source.Inputs args a maps host initial domain := by
  intro i p h
  exact ⟨(given i p h).1,implies init (given i p h).2⟩

theorem binary {left right : IBF.Input} {m count : Nat}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.read left = .ok (some a) ∧ Site.read right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H) (domain : Nat → Prop),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a (plans m args a b) host (start i x s) domain →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,proof⟩ := Source.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host i x y s dom entry facts
  apply proof host i x y s dom entry
  apply sources _ facts
  refine ⟨i,x,s,rfl,?_⟩
  rcases entry with ⟨rfl,rfl⟩ | mem
  · simp [Origin.entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Local
