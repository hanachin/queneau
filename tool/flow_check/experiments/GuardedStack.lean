import GuardedCalls

/-! Route calls to a single changed method through the real frame stack.
    Keep the proof for repeated invocations, exceptions, retries and
    returning polls in the caller. Each result is checked afresh. -/
namespace GuardedNumbers.Forward
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

variable {H : Type} {a b : Image} {host : Host H} {initial : Process H}
  {i j pc : Nat} {s t : State H} {source target method : String} {op : Op}
  {args : List String} {rows : Rows} {r : Claim} {hits : List (Edge × Claim)}
  {property : H → Value → Prop}

theorem listed (found : fetch (atIndex a i) pc = some op)
    (named : called a.pool op.label = some target) :
    (i,pc) ∈ sends a target := by
  have body : a.bodies[i]? = some (atIndex a i) := by
    cases get : a.bodies[i]? with
    | some x => simp [atIndex,get]
    | none => simp [atIndex,get,missing,fetch] at found
  have pos : op.pc = pc := by simpa using Array.find?_some found
  refine List.mem_flatMap.mpr ⟨(atIndex a i,i),?_,?_⟩
  · apply List.mk_mem_zipIdx_iff_getElem?.mpr
    simpa using body
  · refine List.mem_filterMap.mpr ⟨op,Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found),?_⟩
    unfold called at named
    split at named
    · rename_i ev n eq
      simp [eq,pos,named,guard]
    · contradiction

theorem coverage (ok : scan a b rows source target method = some hits)
    (found : fetch (atIndex a i) pc = some op)
    (named : called a.pool op.label = some target) :
    ∃ e c, (e,c) ∈ hits ∧ e.index = i ∧ e.pc = pc := by
  have inside := listed found named
  simp [scan,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨idx,_,_,mapped⟩ := ok
  generalize sends a target = places at inside mapped
  induction places generalizing hits with
  | nil => contradiction
  | cons p ps ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨edge,claim,first,tail,rest,rfl⟩ := mapped
    rcases List.mem_cons.mp inside with same | later
    · subst p
      simp [connect,Option.bind_eq_some_iff] at first
      obtain ⟨a,b,_⟩ := inspected first.1
      exact ⟨edge,claim,List.mem_cons_self,a,b⟩
    · obtain ⟨e,c,mem,x,y⟩ := ih later rest
      exact ⟨e,c,List.mem_cons_of_mem _ mem,x,y⟩

#print axioms listed
#print axioms coverage

-- A selected send starts a frame. Lookup of its dynamic destination
-- is still external. The producer and the callee's own sends remain
-- external operations in this particular model.
def routing (a : Image) (j : Nat) (target : String) (host : Host H) : Prop :=
  ∀ i l, host.router.allow a.pool i l = (i == j || called a.pool l != some target)

theorem inside (routes : routing a j target host) :
    host.router.allow a.pool j = (fun _ => true) := by
  funext l
  simp [routes j l]

theorem producer (routes : routing a j target host) {e : Edge}
    (valid : e.Valid a source target) : host.router.allow a.pool e.index e.last := by
  obtain ⟨_,_,_,_,last,_⟩ := valid
  rw [routes]
  unfold Argument.subject at last
  split at last
  · rename_i _ _ eq
    simp [eq,called]
  · contradiction

def Input (property : H → Value → Prop) (c : Argument.Call) (s : State H) : Prop :=
  s.stack = [] ∧ ∃ z, s.locals[c.slot]? = some z ∧ property s.world z

def Covered (hits : List (Edge × Claim)) (r : Claim) : Prop :=
  hits ≠ [] ∧ ∀ pair ∈ hits, pair.2 = r ∧ pair.1.target = r.index

-- Extract the nonempty plan for this one callee. Other ISeq bodies
-- in the image must agree exactly, including handlers.
def point (a b : Image) (r : Claim) (p : Point) :=
  match p.part with
  | .same | .endPC | .terminal _ => true
  | part => decide (GuardedNumbers.inspect b a r.index r.index p.x part = some r.demand.1)

def clean (args : List String) (a b : Image) (r : Claim) :=
  (List.range a.bodies.size).all (fun i => i == r.index || decide (atIndex a i = atIndex b i)) &&
    (plans 128 args a b r.index).all (point a b r)

def select (args : List String) (a b : Image) (hits : List (Edge × Claim)) : Option Claim := do
  let (_,r) :: _ := hits | none
  guard (hits.all (fun p => decide (p.2 = r ∧ p.1.target = r.index)) && clean args a b r)
  return r

theorem selected (ok : select args a b hits = some r) : Covered hits r ∧ clean args a b r := by
  cases hits with
  | nil => contradiction
  | cons p ps =>
    simp [select,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨head,tail,check⟩,rfl⟩ := ok
    exact ⟨⟨by simp,by simpa using And.intro head tail⟩,check⟩

theorem focused {p : Point} (ok : clean args a b r) (size : a.bodies.size = b.bodies.size)
    (mem : p ∈ plans 128 args a b i) :
    i = r.index ∧ point a b r p := by
  obtain ⟨all,check⟩ := Bool.and_eq_true_iff.mp ok
  by_cases eq : i = r.index
  · subst i
    exact ⟨rfl,List.all_eq_true.mp check p mem⟩
  have same : atIndex a i = atIndex b i := by
    by_cases lt : i < a.bodies.size
    · simpa [eq] using List.all_eq_true.mp all i (List.mem_range.mpr lt)
    · have lt' : ¬i < b.bodies.size := size ▸ lt
      simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt lt),
        Array.getElem?_eq_none (Nat.le_of_not_lt lt')]
  simp [plans,Site.Exec.selected,same] at mem

#print axioms inside
#print axioms producer
#print axioms selected
#print axioms focused

def Sources (a : Image) (host : Host H) (initial : Process H)
    (property : H → Value → Prop) (hits : List (Edge × Claim)) :=
  ∀ e c, (e,c) ∈ hits → Used a host initial e property

theorem formal (ok : scan a b rows source target method = some hits)
    (all : Covered hits r) :
    Argument.inspect a b r.index r.demand.1 method = some r.demand.2 := by
  cases hits with
  | nil => exact (all.1 rfl).elim
  | cons p ps =>
    obtain ⟨e,c⟩ := p
    obtain ⟨rfl,_⟩ := all.2 (e,c) List.mem_cons_self
    obtain ⟨_,_,_,call,_⟩ := verified (certificates ok (e := e) (r := c) List.mem_cons_self).2
    exact call

def First (initial : Process H) (r : Claim) (property : H → Value → Prop) :=
  ∀ s, initial = start r.index 0 s → Input property r.demand.2 s

-- Reachability covers calls in loops and in the dynamic extent of
-- handlers. Neither an old successful call nor its result is reused.
theorem at_entry (ok : scan a b rows source target method = some hits)
    (all : Covered hits r) (init : Started a initial)
    (routes : routing a r.index target host) (root : First initial r property)
    (out : Sources a host initial property hits) (seen : At a host initial r.index 0 s) :
    Input property r.demand.2 s := by
  have valid := (Argument.checked (formal ok all)).1
  obtain ⟨_,only,no,edges,_⟩ := valid
  rw [← inside routes] at no
  refine invariant (P := fun j pc t => j = r.index → pc = 0 → Input property r.demand.2 t)
    init ?_ seen rfl rfl
  constructor
  · rintro j pc u eq _ rfl rfl
    exact root _ eq
  · rintro j pc u _ back rfl rfl
    exact (no back).elim
  · intro j h _ mem pos enters u same _
    exact (Local.no_handler only mem pos enters same).elim
  · intro j x u op req y _ visit fetchOp denied made _ atTarget _
    have named : called a.pool op.label = some target := by
      simp [routes j op.label] at denied
      exact denied.2
    obtain ⟨e,c,mem,idx,pos⟩ := coverage ok fetchOp named
    obtain ⟨edge,link⟩ := certificates ok mem
    obtain ⟨_,_,_,here,_⟩ := inspected edge
    obtain ⟨same,dest⟩ := all.2 _ mem
    change c = r at same
    subst c j x
    have ⟨_,_,_,label,_⟩ := here
    rw [fetchOp] at label
    have eq := Option.some.inj label
    rw [eq] at made
    have entered := on_entry here link init (producer routes here) visit made
      (atTarget.trans dest.symm) (out e r mem) unchanged
    obtain ⟨empty,z,_,fact⟩ := entered
    exact ⟨empty,z,fact⟩
  · intro j x u op k v _ found _ _ _ same hit
    subst j
    have impossible := List.all_eq_true.mp edges op
      (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
    have edge : reaches op 0 := by
      by_cases zero : k = 0 <;> cases dest : op.dest <;> simp [nextPC,dest,zero] at hit
      simp [reaches,dest,hit]
    simp [edge] at impossible

#print axioms formal
#print axioms at_entry

-- Contract asked for an optional integer in every world satisfying
-- the receiver property. Only an actual entry followed by a successful
-- query matters, and both nil and false skip the comparison.
def Answer (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (slot : Nat) (q : Demand) (property : H → Value → Prop) (domain : Nat → Prop) :=
  ∀ base, At a host initial i 0 base → ∀ z, base.locals[slot]? = some z →
    base.stack = [] → property base.world z →
    ∀ k v, (step a.pool (host.vm i) q.store.source {base with stack := [z]}).2 = .take k v →
    q.feeds a host i v →
    ∃ w tail, v.stack = w :: tail ∧ Accepts domain w

theorem optional {q : Demand} {slot : Nat} {domain : Nat → Prop}
    (all : Contract a host i q.store.source property) : Answer a host initial i slot q property domain := by
  intro base _ z _ empty good k v step _
  obtain ⟨w,tail,top,num⟩ := all base z empty good k v step
  refine ⟨w,tail,top,?_⟩
  rcases num with rfl | ⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr (.inr trivial)

#print axioms optional

theorem offered {domain : Nat → Prop}
    (ok : scan a b rows source target method = some hits)
    (all : Covered hits r) (init : Started a initial)
    (routes : routing a r.index target host) (root : First initial r property)
    (out : Sources a host initial property hits)
    (typed : Answer a host initial r.index r.demand.2.slot r.demand.1 property domain) :
    r.demand.1.provides a host initial r.index domain := by
  let d := r.demand.2
  have valid := (Argument.checked (formal ok all)).1
  obtain ⟨_,_,_,_,pos,path,_⟩ := valid
  have pc : previous r.demand.1.store.fromPC d.load = 0 := by rw [pos]; rfl
  rw [← inside routes] at path
  intro u visit k v sent
  cases past init visit path with
  | @step _ base _ _ _ _ _ seen read _ =>
    rw [pc] at seen
    obtain ⟨empty,z,slot,prop⟩ := at_entry ok all init routes root out seen
    have saved := slot
    change localSlot true (d.slot+3) base = _ at read
    simp [localSlot,show ¬ d.slot+3 < 3 by omega,show base.locals[d.slot]? = some z from slot] at read
    change (step a.pool (host.vm r.index) r.demand.1.store.source u).2 = _ at sent
    rw [← read.2,empty] at sent
    exact typed base seen z saved empty prop k v sent

private theorem need {p : Point} {domain : Nat → Prop}
    (ok : point a b r p) (init : Started a initial)
    (visit : At a host initial r.index p.x s)
    (calls : host.router.allow a.pool r.index = (fun _ => true))
    (stable : Slots.Stable a host initial r.index r.demand.1.slot r.demand.1.read domain)
    (ops : Source.Standard a.pool (host.vm r.index) domain false r.demand.1.test)
    (values : r.demand.1.provides a host initial r.index domain)
    (log : History) :
    Need args a.pool (host.vm r.index) s log p.part := by
  unfold point at ok
  split at ok
  · rename_i eq
    simp [eq,Need]
  · rename_i eq
    simp [eq,Need]
  · rename_i _ eq
    simp [eq,Need]
  · exact during (of_decide_eq_true ok) init visit calls stable ops values log

#print axioms offered

-- No bound on the number of calls or on the number of visits to a
-- source. 'First' is vacuous for a caller, and applies only on an
-- independent direct start at the changed method.
theorem whole {left right : IBF.Input} {x y : Nat} {domain : Nat → Prop}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (audit : (Argument.scheme b method 0).audit 128 args left right = .ok (some rows))
    (ok : scan a b rows source target method = some hits)
    (one : select args a b hits = some r)
    (ent : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (routes : routing a r.index target host)
    (root : First (start i x s) r property)
    (out : Sources a host (start i x s) property hits)
    (typed : Answer a host (start i x s) r.index r.demand.2.slot r.demand.1 property domain)
    (stable : Slots.Stable a host (start i x s) r.index r.demand.1.slot r.demand.1.read domain)
    (ops : Source.Standard a.pool (host.vm r.index) domain false r.demand.1.test) :
    Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨⟨n,v⟩,leftSize,rightSize,_⟩ := Argument.file pair audit
  obtain ⟨_,_,same,_,proof⟩ := Stack.binary v
  rw [pair] at same
  cases same
  obtain ⟨all,only⟩ := selected one
  have init : Started a (start i x s) := by
    refine ⟨i,x,s,rfl,?_⟩
    rcases ent with ⟨rfl,rfl⟩ | mem
    · simp [entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  apply proof host i x y s ent
  intro k j rest pc t log run p member eq
  subst pc
  obtain ⟨idx,pt⟩ := focused only (leftSize.symm.trans rightSize) member
  subst j
  rw [inside routes]
  exact ⟨need pt init ⟨k,rest,log,run⟩ (inside routes) stable ops
    (offered ok all init routes root out typed) log,unrestricted _⟩

theorem outside (different : i ≠ r.index) : First (start i pc s) r property := by
  intro t h
  simp [start,different] at h

#print axioms whole
#print axioms outside
end GuardedNumbers.Forward
