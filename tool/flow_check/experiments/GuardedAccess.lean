import GuardedNumbers

/-! The producer of a hash may guarantee a key only in its result
    world. Check the path through the local, including each returning
    branch poll and any exit that must not return into the lookup. -/
namespace GuardedNumbers.Access
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

variable {H : Type} {a : Image} {host : Host H} {initial : Process H} {i pc dst : Nat}
  {s t : State H} {q : Demand} {r : Receiver} {id : Nat} {name : String}
  {table : H → Value → Prop} {op : Op}

def save (r : Receiver) := word "setlocal_WC_0" (r.slot+3) r.store.event

def adjacent (b : Body) (r : Receiver) (pc : Nat) :=
  previous pc (save r) == r.store.pc &&
    previous r.store.pc r.store.source == r.store.fromPC &&
    preceding b (fun _ => true) [save r,r.store.source] pc

-- A result is needed only for normal returns at this producer. A
-- falsey result need not be usable when only a truthy edge continues.
def Produced (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (r : Receiver) (table : H → Value → Prop) :=
  ∀ u, At a host initial i r.store.fromPC u → ∀ k v,
    (step a.pool (host.vm i) r.store.source u).2 = .take k v →
    ∃ z tail, v.stack = z :: tail ∧ table v.world z

def Present (r : Receiver) (table : H → Value → Prop) (s : State H) :=
  ∃ z, s.locals[r.slot]? = some z ∧ table s.world z

theorem at_store (init : Started a initial) (calls : Scope.Opaque a host)
    (ok : adjacent (atIndex a i) r pc) (out : Produced a host initial i r table)
    (visit : At a host initial i pc t) : Present r table t := by
  simp only [adjacent,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨addr,src⟩,path⟩ := ok
  rw [← calls i] at path
  cases past init visit path with
  | step _ _ write prev =>
    cases prev with
    | step _ atCall sent _ =>
      rw [addr,src] at atCall
      obtain ⟨z,tail,stack,good⟩ := out _ atCall _ _ sent
      refine ⟨z,(Local.stored stack write).2,?_⟩
      simp [step,Flow.Machine.advance,save,word,localSlot,stack] at write
      split at write
      · contradiction
      split at write
      · contradiction
      obtain ⟨rfl,rfl⟩ := write
      exact good

def load (b : Body) (r : Receiver) (op : Op) :=
  word "getlocal_WC_0" (r.slot+3) (((Local.before b op.pc).map (·.label.event)).getD 0)

def guarded (b : Body) (r : Receiver) (dst : Nat) (op : Op) :=
  op.label.operands.isEmpty &&
  ((op.label.opcode == "branchif" && op.dest == some dst && nextPC op != dst) ||
   (op.label.opcode == "branchunless" && nextPC op == dst && op.dest.getD (nextPC op) != dst)) &&
  preceding b (fun _ => true) [load b r op] op.pc &&
  adjacent b r (previous op.pc (load b r op))

-- A discarded call result can reach the same PC. Its label alone
-- does not justify treating the call as an exit.
def discarded (b : Body) (op : Op) : Option Label := do
  guard (op.label.opcode == "pop" && op.label.operands.isEmpty)
  let src ← Local.before b op.pc
  guard (src.label.opcode == "send" && preceding b (fun _ => true) [src.label] op.pc)
  return src.label

def through (b : Body) (r : Receiver) (dst : Nat) :=
  !entry b dst && !resumeAt b (fun _ => true) dst &&
  b.code.toList.any (guarded b r dst) &&
  b.code.toList.all fun op => !reaches op dst || guarded b r dst op ||
    (op.label.opcode == "leave" && op.label.operands.isEmpty) || (discarded b op).isSome

def check (b : Body) (r : Receiver) (dst : Nat) :=
  adjacent b r dst || through b r dst

-- Record the obligations of the actual incoming edges. A poll that
-- raises does not supply a state to the read. A normal return from a
-- discarded call is excluded only under the explicit contract at its PC.
inductive Effect where
  | poll (pc : Nat)
  | exit (pc : Nat) (source : Label)
  deriving DecidableEq

def effects (b : Body) (r : Receiver) (dst : Nat) : List Effect :=
  b.code.toList.flatMap fun op =>
    (if guarded b r dst op && op.label.opcode == "branchif" then [.poll op.pc] else []) ++
    (if reaches op dst then
      ((discarded b op).map fun l => Effect.exit (previous op.pc l) l).toList
     else [])

inductive Route where
  | immediate
  | tested (effects : List Effect)
  deriving DecidableEq

def route (b : Body) (r : Receiver) (dst : Nat) : Route :=
  if adjacent b r dst then .immediate else .tested (effects b r dst)

def Answer (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (r : Receiver) (table : H → Value → Prop) : Effect → Prop
  | .poll pos =>
    ∀ u, At a host initial i pos u → ∀ z tail, u.stack = z :: tail → z.truth →
      u.locals[r.slot]? = some z → table u.world z →
      ∀ v, (host.vm i).interrupt {u with stack := tail} = .ok v →
        v.locals[r.slot]? = some z ∧ table v.world z
  | .exit pos l =>
    ∀ u, At a host initial i pos u → ∀ k v,
      (step a.pool (host.vm i) l u).2 ≠ .take k v

def Required (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (r : Receiver) (table : H → Value → Prop) : Route → Prop
  | .immediate => Produced a host initial i r table
  | .tested es =>
    Produced a host initial i r (fun world z => z.truth → table world z) ∧
      ∀ e ∈ es, Answer a host initial i r table e

def Claims (a : Image) (host : Host H) (initial : Process H) (i dst : Nat)
    (r : Receiver) (table : H → Value → Prop) :=
  Required a host initial i r table (route (atIndex a i) r dst)

private theorem records_poll {b : Body} (mem : op ∈ b.code) (ok : guarded b r dst op)
    (jump : op.label.opcode = "branchif") : Effect.poll op.pc ∈ effects b r dst := by
  exact List.mem_flatMap.mpr ⟨op,Array.mem_toList_iff.mpr mem,by simp [ok,jump]⟩

private theorem records_exit {b : Body} {l : Label} (mem : op ∈ b.code) (edge : reaches op dst)
    (cut : discarded b op = some l) :
    Effect.exit (previous op.pc l) l ∈ effects b r dst := by
  exact List.mem_flatMap.mpr ⟨op,Array.mem_toList_iff.mpr mem,by simp [edge,cut]⟩

private theorem loaded {z : Value} {l k : Nat} (read : s.locals[r.slot]? = some z)
    (run : (step a.pool (host.vm i) (word "getlocal_WC_0" (r.slot+3) l) s).2 = .take k t) :
    t = {s with stack := z :: s.stack} := by
  change localSlot true (r.slot+3) _ = _ at run
  simp [localSlot,read,show ¬ r.slot+3 < 3 by omega] at run
  exact run.2.symm

private theorem at_guard (init : Started a initial) (calls : Scope.Opaque a host)
    (out : Produced a host initial i r (fun w z => z.truth → table w z))
    (valid : guarded (atIndex a i) r dst op) (seen : At a host initial i op.pc s) :
    ∃ (u : State H) (z : Value), s = {u with stack := z :: u.stack} ∧ u.locals[r.slot]? = some z ∧
      (z.truth → table u.world z) := by
  obtain ⟨cont,pair⟩ := Bool.and_eq_true_iff.mp valid
  have path := (Bool.and_eq_true_iff.mp cont).2
  rw [← calls i] at path
  cases past init seen path with
  | @step _ u _ _ _ _ _ whereRead read _ =>
    obtain ⟨z,slot,prop⟩ := at_store init calls pair out whereRead
    exact ⟨u,z,loaded slot read,slot,prop⟩

-- Two independent ways to refute a proposed answer. Even if the
-- receiver has the same identity, the resumed world must still
-- satisfy the selected property. Neither claim applies on a trap.
theorem on_resume {z : Value} {tail : List Value} {es : List Effect}
    (init : Started a initial) (calls : Scope.Opaque a host)
    (valid : guarded (atIndex a i) r dst op)
    (asked : Effect.poll op.pc ∈ es) (seen : At a host initial i op.pc s)
    (stack : s.stack = z :: tail) (yes : z.truth)
    (back : (host.vm i).interrupt {s with stack := tail} = .ok t)
    (given : Required a host initial i r table (.tested es)) :
    t.locals[r.slot]? = some z ∧ table t.world z := by
  obtain ⟨u,v,rfl,slot,value⟩ := at_guard init calls given.1 valid seen
  obtain ⟨rfl,rfl⟩ := List.cons.inj stack
  exact given.2 _ asked _ seen _ _ rfl yes slot (value yes) _ back

private theorem keep {k : Nat} (init : Started a initial) (calls : Scope.Opaque a host)
    (out : Produced a host initial i r (fun w z => z.truth → table w z))
    (safe : ∀ e ∈ effects (atIndex a i) r dst, Answer a host initial i r table e)
    (member : op ∈ (atIndex a i).code)
    (valid : guarded (atIndex a i) r dst op)
    (seen : At a host initial i op.pc s)
    (go : (step a.pool (host.vm i) op.label s).2 = .take k t)
    (hit : (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = dst) :
    Present r table t := by
  have ok := valid
  simp only [guarded,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq,
    bne_iff_ne] at ok
  obtain ⟨⟨⟨plain,branching⟩,_⟩,_⟩ := ok
  obtain ⟨u,z,rfl,slot,prop⟩ := at_guard init calls out valid seen
  rcases branching with ⟨⟨kind,_⟩,other⟩ | ⟨⟨kind,_⟩,other⟩
  · by_cases h : z.truth
    · simp [step,Flow.Machine.advance,kind,plain,branch,h,applyEffect] at go
      split at go
      · rename_i v poll
        simp only [Action.take.injEq] at go
        obtain ⟨_,rfl⟩ := go
        exact ⟨z,safe _ (records_poll member valid kind) _ seen z u.stack rfl h slot (prop h) v poll⟩
      · contradiction
    · simp [step,Flow.Machine.advance,kind,plain,branch,h] at go
      simp [← go.1,other] at hit
  · by_cases h : z.truth
    · simp [step,Flow.Machine.advance,kind,plain,branch,h] at go
      rw [← go.2]
      exact ⟨z,slot,prop h⟩
    · simp [step,Flow.Machine.advance,kind,plain,branch,h,applyEffect] at go
      split at go
      · simp only [Action.take.injEq] at go
        simp [← go.1,other] at hit
      · contradiction
private theorem blocked (init : Started a initial) (calls : Scope.Opaque a host)
    (no : ∀ e ∈ effects (atIndex a i) r dst, Answer a host initial i r table e) (member : op ∈ (atIndex a i).code)
    (edge : reaches op dst) (seen : At a host initial i op.pc s)
    (cut : (discarded (atIndex a i) op).isSome) : False := by
  obtain ⟨l,cert⟩ := Option.isSome_iff_exists.mp cut
  have data := cert
  simp [discarded,guard,Option.bind_eq_some_iff] at data
  obtain ⟨_,f,_,⟨_,path⟩,rfl⟩ := data
  rw [← calls i] at path
  cases past init seen path with
  | step _ before sent _ => exact no _ (records_exit member edge cert) _ before _ _ sent

theorem present (init : Started a initial) (calls : Scope.Opaque a host)
    (ok : check (atIndex a i) r dst)
    (given : Claims a host initial i dst r table)
    (visit : At a host initial i dst t) : Present r table t := by
  unfold Claims route at given
  split at given
  · exact at_store init calls (by assumption) given visit
  rename_i indirect
  have valid := (Bool.or_eq_true_iff.mp ok).resolve_left indirect
  obtain ⟨out,safe⟩ := given
  simp only [through,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at valid
  obtain ⟨⟨⟨first,resume⟩,_⟩,all⟩ := valid
  rw [← calls i] at resume
  refine invariant (P := fun j pc s => j = i → pc = dst → Present r table s)
    init ?_ visit rfl rfl
  constructor
  · rintro j pc u _ enters rfl rfl
    simp [first] at enters
  · rintro j pc u _ enters rfl rfl
    simp [resume] at enters
  · rintro j h _ _ _ _ u rfl rfl
    simp [entry] at first
  · intro j pc u f callee x _ _ _ denied
    simp [calls j] at denied
  · intro j pc u f k v seen found _ _ step same hit
    subst j
    have pos : f.pc = pc := by simpa using Array.find?_some found
    subst pc
    have mem := Array.mem_of_find?_eq_some found
    have edges : reaches f dst := by
      rw [← hit]
      by_cases zero : k = 0 <;> cases hd : f.dest <;> simp [reaches,hd,zero]
    have possible := all f (Array.mem_toList_iff.mpr mem)
    simp only [edges,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,List.isEmpty_iff] at possible
    rcases possible with (gate | ⟨leave,empty⟩) | cut
    · exact keep init calls out safe mem gate seen step hit
    · simp [Flow.Machine.step,Flow.Machine.advance,leave,empty] at step
      split at step <;> contradiction
    · exact (blocked init calls safe mem edges seen cut).elim

theorem receiver (sel : key a i q name = some id)
    (recv : GuardedNumbers.receiver a i q id = some r)
    (clear : check (atIndex a i) r (r.read q id))
    (init : Started a initial) (calls : Scope.Opaque a host)
    (given : Claims a host initial i (r.read q id) r table)
    (visit : At a host initial i q.store.fromPC t) :
    ∃ v rest, t.stack = .ref id :: v :: rest ∧ table t.world v := by
  obtain ⟨_,prior,_⟩ := receiver_checked recv
  rw [← calls i] at prior
  cases past init visit prior with
  | step _ _ push prev =>
    have value : Binding.constant a.pool (word "putobject" id r.keyEvent) = some (.ref id) :=
      (key_checked sel).2.2.1
    rw [Binding.constant_step value] at push
    cases push
    cases prev with
    | step _ seen get _ =>
      obtain ⟨v,slot,prop⟩ := present init calls clear given seen
      rw [loaded slot get]
      exact ⟨v,_,rfl,prop⟩

theorem projected {domain : Nat → Prop} {x : Nat}
    (sel : key a i q name = some id) (recv : GuardedNumbers.receiver a i q id = some r)
    (clear : check (atIndex a i) r (r.read q id))
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (given : Claims a host (start q.root x s) i (r.read q id) r table)
    (lookup : ∀ u, At a host (start q.root x s) i q.store.fromPC u →
      ∀ z rest, u.stack = .ref id :: z :: rest → table u.world z → ∀ k v,
      (step a.pool (host.vm i) (send "[]" 1) u).2 = .take k v → q.feeds a host i v →
      ∃ w tail, v.stack = w :: tail ∧ Accepts domain w) :
    q.provides a host (start q.root x s) i domain := by
  intro u visit k v sent
  obtain ⟨z,rest,top,h⟩ := receiver sel recv clear init calls given visit
  change (step a.pool (host.vm i) q.store.source u).2 = _ at sent
  rw [(key_checked sel).1] at sent
  exact lookup u visit z rest top h k v sent

#print axioms at_store
#print axioms on_resume
#print axioms present
#print axioms receiver
#print axioms projected

-- Names select a candidate. Only the host assumptions below supply
-- information about the result of the actual call and the lookup.
structure Request where
  number : Demand
  symbol : Nat
  owner : Receiver
  path : Route
  deriving DecidableEq

def Request.Valid (p : Request) (a : Image) (i : Nat) (method field : String) : Prop :=
  key a i p.number field = some p.symbol ∧
  GuardedNumbers.receiver a i p.number p.symbol = some p.owner ∧
  producer a.pool (atIndex a i) p.owner.store.source = some method ∧
  check (atIndex a i) p.owner (p.owner.read p.number p.symbol) ∧
  p.path = route (atIndex a i) p.owner (p.owner.read p.number p.symbol)

instance (p : Request) (a : Image) (i : Nat) (method field : String) :
    Decidable (p.Valid a i method field) := by unfold Request.Valid; infer_instance

def inspect (b : Image) (method field : String) (a : Image)
    (root i pc : Nat) (part : Part) : Option Request := do
  let q ← GuardedNumbers.inspect b a root i pc part
  let id ← key a i q field
  let r ← GuardedNumbers.receiver a i q id
  let p : Request := ⟨q,id,r,route (atIndex a i) r (r.read q id)⟩
  guard (p.Valid a i method field ∧ p.Valid b i method field)
  return p

variable {b : Image} {x root : Nat} {p : Request} {args : List String} {method field : String} {part : Part}

theorem checked (ok : inspect b method field a root i pc part = some p) :
    GuardedNumbers.inspect b a root i pc part = some p.number ∧
    p.Valid a i method field ∧ p.Valid b i method field := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,cert,_,_,_,_,valid,rfl⟩ := ok
  exact ⟨cert,valid⟩

def requires (a : Image) (host : Host H) (s : State H) (x i : Nat) (p : Request) :=
  ∃ domain table, Slots.Stable a host (start p.number.root x s) i p.number.slot p.number.read domain ∧
    Source.Standard a.pool (host.vm i) domain false p.number.test ∧
    Required a host (start p.number.root x s) i p.owner table p.path ∧
    ∀ u, At a host (start p.number.root x s) i p.number.store.fromPC u →
      ∀ z rest, u.stack = .ref p.symbol :: z :: rest → table u.world z → ∀ k v,
      (step a.pool (host.vm i) (send "[]" 1) u).2 = .take k v → p.number.feeds a host i v →
      ∃ w tail, v.stack = w :: tail ∧ Accepts domain w

-- No table or numeric interpretation can justify this particular
-- certificate if a call marked as an exit actually returns here.
theorem returned {es : List Effect} {l : Label} {k : Nat} {u v : State H}
    (kind : p.path = .tested es) (asked : Effect.exit pc l ∈ es)
    (seen : At a host (start p.number.root x s) i pc u)
    (normal : (step a.pool (host.vm i) l u).2 = .take k v) :
    ¬requires a host s x i p := by
  rintro ⟨_,_,_,_,given,_⟩
  rw [kind] at given
  exact given.2 _ asked _ seen k v normal

theorem sound (ok : inspect b method field a root i pc part = some p)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (given : requires a host s x i p) (log : History) :
    Need args a.pool (host.vm i) t log part := by
  obtain ⟨valid,⟨sym,owner,_,okRoute,shape⟩,_⟩ := checked ok
  obtain ⟨_,_,stable,ops,claims,lookup⟩ := given
  rw [shape] at claims
  rw [← (GuardedNumbers.checked valid).1] at init seen
  exact GuardedNumbers.during valid init seen (calls i) stable ops
    (projected sym owner okRoute init calls claims lookup) log

def scheme (b : Image) (method field : String) : Context.Scheme Request where
  inspect _ := inspect b method field
  requires _ := requires
  sound := sound

theorem file {left right : IBF.Input} {rows : Context.Rows Request}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b method field).audit 128 args left right = .ok (some rows)) :
    (∃ count, Site.Exec.verify 128 args left right = .ok (some count)) ∧
    rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
    ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
      ∀ {W : Type} (host : Host W) (x y : Nat) (s : State W),
      ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
      Scope.Opaque a host → (∀ c ∈ cs, requires a host s x c.index c.demand) →
      Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨_,_,n,eq,cert,ls,rs,all⟩ := (scheme b method field).file ok
  rw [pair] at eq
  cases eq
  exact ⟨⟨n,cert⟩,ls,rs,all⟩

#print axioms checked
#print axioms returned
#print axioms sound
#print axioms file
end GuardedNumbers.Access
