import BodyRequirements
import BodyFile
import NumberStores
import experiments.Observation

/-! This development experiment restricts the hypothesis about an
    assigned number to one reachable producer. Unrelated executions of
    the same send label need not return a number. -/
namespace GuardedNumbers
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

structure Demand where
  root : Nat
  slot : Nat
  read : Nat
  event : Nat
  store : NumberStores.Write
  test : Site.Test
  deriving DecidableEq

def Demand.load (q : Demand) := word "getlocal_WC_0" (q.slot+3) q.event

def Demand.stored (q : Demand) : Binding.Requirement :=
  .stored true [(q.store.fromPC, .operation q.store.source)] []

def Demand.prior (q : Demand) : Context.NumberInput :=
  ⟨.slot q.slot q.stored,false,q.test⟩

def Demand.Valid (q : Demand) (a : Image) (i : Nat) : Prop :=
  Local.assigned a i q.slot q.read (fun _ => true) ∧
  Local.guarded a i q.slot q.read (fun _ => true) ∧
  NumberStores.rowsFor a i q.slot q.read = some [q.store] ∧
  Binding.inspect a q.root i q.slot q.read true = some q.stored ∧
  (fetch (atIndex a i) q.store.fromPC).map Op.label = some q.store.source ∧
  (fetch (atIndex a i) q.read).map Op.label = some q.load ∧
  q.store.source.opcode = "send"

instance (q : Demand) (a : Image) (i : Nat) : Decidable (q.Valid a i) := by
  unfold Demand.Valid
  infer_instance

-- Restrict this experiment to identical positions for the read,
-- producer and unique reaching write in both images.
def inspect (b : Image) (a : Image) (root i pc : Nat) (part : Part) : Option Demand := do
  let .number r ⟨"getlocal_WC_0",e,[.word (n+3)]⟩ t :=
    Source.infer (atIndex a i) (fun _ => true) pc part | none
  let some [w] := NumberStores.rowsFor a i n r | none
  let q : Demand := ⟨root,n,r,e,w,t⟩
  guard (q.Valid a i ∧ q.Valid b i)
  return q

variable {a b : Image} {root i pc x : Nat} {q : Demand} {part : Part}
  {H : Type} {host : Host H} {s t : State H} {args : List String}

theorem checked (ok : inspect b a root i pc part = some q) :
    q.root = root ∧ q.Valid a i ∧ q.Valid b i ∧
    Source.infer (atIndex a i) (fun _ => true) pc part = .number q.read q.load q.test := by
  unfold inspect at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff,guard] at ok
  obtain ⟨⟨l,r⟩,rfl⟩ := ok
  exact ⟨rfl,l,r,by assumption⟩

theorem selected (ok : inspect b a root i pc part = some q) :
    Context.numbers.inspect args a root i pc part = some q.prior := by
  obtain ⟨rfl,valid,_,found⟩ := checked ok
  obtain ⟨_,_,_,binding,_⟩ := valid
  change Context.numeric a _ _ _ (Source.infer _ _ _ _) = _
  rw [found]
  simp [Context.numeric,Demand.load,word,binding,Demand.prior]

def Accepts (domain : Nat → Prop) (v : Value) : Prop :=
  v = .nil ∨ v = .bool false ∨ Source.IsNumber domain v

theorem condition (domain : Nat → Prop) (v : Value) :
    Accepts domain v ↔ Local.Contract domain true v := by
  cases v with
  | bool flag => cases flag <;> simp [Accepts,Local.Contract,Local.TrueValue,Value.truth,Source.IsNumber]
  | _ => simp [Accepts,Local.Contract,Local.TrueValue,Value.truth]

def needs (a : Image) (host : Host H) (s : State H) (x i : Nat) (q : Demand) :=
  Local.Private a host i q.slot ∧ ∃ domain, Source.Standard a.pool (host.vm i) domain false q.test ∧
    Local.Offers a host (start q.root x s) i (Accepts domain) (q.store.fromPC,q.store.source)

theorem no_stronger (old : Context.numbers.requires args a host s x i q.prior) :
    needs a host s x i q := by
  obtain ⟨domain,ops,typed⟩ := old
  change Binding.Holds a host s x i q.slot (Source.IsNumber domain) q.stored at typed
  refine ⟨typed.1,domain,ops,?_⟩
  intro u _ _ k v step
  obtain ⟨z,rest,top,known⟩ :=
    typed.2.1 _ (List.mem_singleton_self _) u k v step
  exact ⟨z,rest,top,(condition _ _).mpr known⟩

private theorem single {w : NumberStores.Write} {n : Nat} {initial : Process H} {P : Value → Prop}
    (rows : NumberStores.rowsFor a i n pc = some [w]) (calls : Scope.Opaque a host)
    (source : Local.Offers a host initial i P (w.fromPC,w.source)) :
    Local.Stores a host initial i n pc (fun _ => false) P := by
  constructor
  · intro op mem loc found
    rw [calls i] at found
    obtain ⟨group,here,inside⟩ := Context.contained rows mem
    obtain ⟨atPC,cmd⟩ := loc
    simp [NumberStores.describe,found] at here
    subst group
    have eq := List.mem_singleton.mp (inside _ (List.mem_singleton_self _))
    rw [← eq] at source
    exact source
  · intro op mem
    simp [Local.ending] at mem

theorem sound (ok : inspect b a root i pc part = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (given : needs a host s x i q) (log : History) :
    Need args a.pool (host.vm i) t log part := by
  obtain ⟨rfl,l,_,read⟩ := checked ok
  obtain ⟨assigned,tested,rows,_⟩ := l
  obtain ⟨privacy,domain,ops,source⟩ := given
  apply Source.infer_sound (domain := domain) init seen _ log
  rw [calls i,read]
  refine ⟨fun _ visit => ?_,ops⟩
  rw [← calls i] at assigned tested
  apply Local.from_assignment (exits := fun _ => false) init visit _ privacy
  · rw [tested]
    apply single rows calls
    intro u fetch reach k v result
    obtain ⟨z,rest,top,known⟩ := source u fetch reach k v result
    exact ⟨z,rest,top,(condition _ _).mp known⟩
  · simp [Local.strategy,assigned]

def scheme (b : Image) : Context.Scheme Demand where
  inspect _ := inspect b
  requires _ := needs
  sound := sound

-- The prior hypothesis also entails a valid predicate for a truthy
-- value returned by this label elsewhere.
theorem prior_everywhere {u v : State H} {k : Nat} {z : Value} {rest : List Value}
    (old : Context.numbers.requires args a host s x i q.prior)
    (sent : (step a.pool (host.vm i) q.store.source u).2 = .take k v)
    (top : v.stack = z :: rest) (truth : z.truth)
    (base : State H) (log : History) :
    Nonempty (Number a.pool (host.vm i) q.test false z base log) := by
  obtain ⟨domain,ops,typed⟩ := old
  change Binding.Holds a host s x i q.slot (Source.IsNumber domain) q.stored at typed
  obtain ⟨w,_,stack,fact⟩ := typed.2.1 _ (List.mem_singleton_self _) u k v sent
  rw [top] at stack
  cases List.cons.inj stack |>.1
  exact ops _ (fact truth) base log

theorem prior_miss {u v : State H} {k : Nat} {z : Value} {rest : List Value}
    (sent : (step a.pool (host.vm i) q.store.source u).2 = .take k v)
    (top : v.stack = z :: rest) (truth : z.truth)
    (base : State H) (log : History)
    (miss : ∀ r, scalar a.pool (host.vm i) (send q.test.pred 0) (.live (put base z) log) ≠
      boolean base log r) :
    ¬Context.numbers.requires args a host s x i q.prior := by
  intro old
  obtain ⟨d⟩ := prior_everywhere old sent top truth base log
  exact miss _ d.pred

-- An optional Integer is sufficient. In particular, requiring a number
-- unconditionally would rule out a nil result which cannot reach the test.
def optionalInt (v : Value) : Prop := v = .nil ∨ ∃ z, v = .integer z

theorem nullable {domain : Nat → Prop} (privacy : Local.Private a host i q.slot)
    (ops : Source.Standard a.pool (host.vm i) domain false q.test)
    (typed : Local.Offers a host (start q.root x s) i optionalInt (q.store.fromPC,q.store.source)) :
    needs a host s x i q := by
  refine ⟨privacy,domain,ops,?_⟩
  intro u found visit k v sent
  obtain ⟨w,rest,top,h⟩ := typed u found visit k v sent
  refine ⟨w,rest,top,?_⟩
  rcases h with rfl | ⟨z,rfl⟩
  · exact .inl rfl
  · exact .inr (.inr trivial)

-- Find the actual symbol pushed on every path to this one [] send.
def key (a : Image) (i : Nat) (q : Demand) (name : String) : Option Nat := do
  let some ⟨⟨"putobject",e,[.word id]⟩,_,none⟩ :=
    fetch (atIndex a i) (q.store.fromPC - 2) | none
  guard (q.store.source = send "[]" 1 ∧ a.pool[id]? = some (symbol name) ∧
    literal a.pool id = some (.ref id) ∧
    preceding (atIndex a i) (fun _ => true) [word "putobject" id e] q.store.fromPC)
  return id

theorem key_checked {id : Nat} {name : String} (ok : key a i q name = some id) :
    q.store.source = send "[]" 1 ∧ a.pool[id]? = some (symbol name) ∧
    literal a.pool id = some (.ref id) ∧
    ∃ e, preceding (atIndex a i) (fun _ => true) [word "putobject" id e] q.store.fromPC := by
  unfold key at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff,guard] at ok
  obtain ⟨⟨cmd,sym,ref,prior⟩,rfl⟩ := ok
  exact ⟨cmd,sym,ref,_,prior⟩

theorem argument {id : Nat} {name : String} {initial : Process H}
    (ok : key a i q name = some id)
    (init : Started a initial) (visit : At a host initial i q.store.fromPC t)
    (calls : Scope.Opaque a host) : ∃ rest, t.stack = .ref id :: rest := by
  obtain ⟨_,_,ref,e,prior⟩ := key_checked ok
  have value : Binding.constant a.pool (word "putobject" id e) = some (.ref id) := by
    exact ref
  rw [← calls i] at prior
  cases past init visit prior with
  | step _ _ run _ =>
    rw [Binding.constant_step value] at run
    cases run
    exact ⟨_,rfl⟩

def atKey (a : Image) (host : Host H) (i id : Nat) (domain : Nat → Prop) :=
  ∀ (u : State H) rest, u.stack = .ref id :: rest → ∀ k v,
    (step a.pool (host.vm i) (send "[]" 1) u).2 = .take k v →
      ∃ z tail, v.stack = z :: tail ∧ Accepts domain z

theorem keyed {id : Nat} {name : String} {domain : Nat → Prop}
    (ok : key a i q name = some id)
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (privacy : Local.Private a host i q.slot)
    (ops : Source.Standard a.pool (host.vm i) domain false q.test)
    (value : atKey a host i id domain) :
    needs a host s x i q := by
  refine ⟨privacy,domain,ops,?_⟩
  intro u _ visit k v sent
  obtain ⟨rest,top⟩ := argument ok init visit calls
  change (step a.pool (host.vm i) q.store.source u).2 = _ at sent
  rw [(key_checked ok).1] at sent
  exact value u rest top k v sent

-- Optional second step for table[key]. Tie the receiver to one
-- producer, even when a branch and a possible call separate the
-- producer and the load. Privacy is now also required for the table.
structure Receiver where
  slot : Nat
  event : Nat
  keyEvent : Nat
  store : NumberStores.Write
  deriving DecidableEq

def Receiver.load (r : Receiver) := word "getlocal_WC_0" (r.slot+3) r.event

def Receiver.read (r : Receiver) (q : Demand) (id : Nat) :=
  previous (previous q.store.fromPC (word "putobject" id r.keyEvent)) r.load

def Receiver.Valid (r : Receiver) (a : Image) (i : Nat) (q : Demand) (id : Nat) : Prop :=
  r.store.source.opcode = "send" ∧
  preceding (atIndex a i) (fun _ => true) [word "putobject" id r.keyEvent,r.load] q.store.fromPC ∧
  Local.assigned a i r.slot (r.read q id) (fun _ => true) ∧
  NumberStores.rowsFor a i r.slot (r.read q id) = some [r.store] ∧
  (fetch (atIndex a i) r.store.fromPC).map Op.label = some r.store.source

instance (r : Receiver) (a : Image) (i : Nat) (q : Demand) (id : Nat) :
    Decidable (r.Valid a i q id) := by
  unfold Receiver.Valid
  infer_instance

def receiver (a : Image) (i : Nat) (q : Demand) (id : Nat) : Option Receiver := do
  let pc := q.store.fromPC
  let some ⟨⟨"putobject",e,_⟩,_,none⟩ := fetch (atIndex a i) (pc-2) | none
  let some ⟨⟨"getlocal_WC_0",u,[.word (n+3)]⟩,_,none⟩ := fetch (atIndex a i) (pc-4) | none
  let some [w] := NumberStores.rowsFor a i n (pc-4) | none
  let r : Receiver := ⟨n,u,e,w⟩
  if r.Valid a i q id then some r else none

theorem receiver_checked {r : Receiver} {id : Nat} (ok : receiver a i q id = some r) :
    r.Valid a i q id := by
  unfold receiver at ok
  dsimp at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · cases ok
    assumption
  · contradiction

theorem receiver_key {id : Nat} {name : String} {initial : Process H}
    {r : Receiver} {table : Value → Prop}
    (sel : key a i q name = some id) (recv : receiver a i q id = some r)
    (init : Started a initial) (visit : At a host initial i q.store.fromPC t)
    (calls : Scope.Opaque a host) (privacy : Local.Private a host i r.slot)
    (out : Local.Offers a host initial i table (r.store.fromPC,r.store.source)) :
    ∃ z rest, t.stack = .ref id :: z :: rest ∧ table z := by
  obtain ⟨_,prior,assigned,rows,_⟩ := receiver_checked recv
  rw [← calls i] at prior assigned
  cases past init visit prior with
  | step _ _ push prev =>
    have value : Binding.constant a.pool (word "putobject" id r.keyEvent) = some (.ref id) :=
      (key_checked sel).2.2.1
    rw [Binding.constant_step value] at push
    cases push
    cases prev with
    | step _ seen get _ =>
      have stores := single rows calls out
      obtain ⟨z,read,ok⟩ := Local.assigned_slot init seen assigned privacy stores
      change localSlot true (r.slot+3) _ = _ at get
      simp [localSlot,read] at get
      obtain ⟨_,rfl⟩ := get
      exact ⟨z,_,rfl,ok⟩

-- The value property must hold when [] runs. Slot privacy alone
-- does not preserve the contents of a mutable hash.
theorem projected {id : Nat} {name : String} {r : Receiver} {domain : Nat → Prop}
    {table : Value → Prop}
    (sel : key a i q name = some id) (recv : receiver a i q id = some r)
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (kept : Local.Private a host i r.slot) (privacy : Local.Private a host i q.slot)
    (ops : Source.Standard a.pool (host.vm i) domain false q.test)
    (typed : Local.Offers a host (start q.root x s) i table (r.store.fromPC,r.store.source))
    (lookup : ∀ (u : State H) z rest, u.stack = .ref id :: z :: rest → table z → ∀ k v,
      (step a.pool (host.vm i) (send "[]" 1) u).2 = .take k v →
      ∃ w tail, v.stack = w :: tail ∧ Accepts domain w) :
    needs a host s x i q := by
  refine ⟨privacy,domain,ops,?_⟩
  intro u _ visit k v sent
  obtain ⟨z,rest,top,h⟩ := receiver_key sel recv init visit calls kept typed
  change (step a.pool (host.vm i) q.store.source u).2 = _ at sent
  rw [(key_checked sel).1] at sent
  exact lookup u z rest top h k v sent

-- Index claims by every entry, not only the ISeq that owns the edit.
def audit (args : List String) (x y : IBF.Input) :
    Except String (Option (Image × Image × Context.Rows Demand)) := do
  let some (a,b) ← Site.readPair args x y | return none
  if Site.Exec.check 128 args a b then
    return ((scheme b).inventory args a (plans 128 args a b)).map (a,b,·)
  return none

theorem audited {left right : IBF.Input} {rows : Context.Rows Demand}
    (ok : audit args left right = .ok (some (a,b,rows))) :
    Site.readPair args left right = .ok (some (a,b)) ∧
    (scheme b).audit 128 args left right = .ok (some rows) := by
  cases h : Site.readPair args left right <;> simp [audit,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair with
  | none => simp at ok
  | some pair =>
    obtain ⟨l,r⟩ := pair
    simp only at ok
    split at ok
    · rename_i good
      simp [Option.map_eq_some_iff] at ok
      obtain ⟨_,found,rfl,rfl,rfl⟩ := ok
      exact ⟨rfl,by simp [Context.Scheme.audit,h,bind,Except.bind,pure,Except.pure,good,found]⟩
    · simp at ok

theorem file {left right : IBF.Input} {rows : Context.Rows Demand}
    (ok : audit args left right = .ok (some (a,b,rows))) :
    (∃ count, Site.Exec.verify 128 args left right = .ok (some count)) ∧
    rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
    ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
      ∀ {W : Type} (host : Host W) (x y : Nat) (s : State W),
      ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
      Scope.Opaque a host → (∀ c ∈ cs, needs a host s x c.index c.demand) →
      Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨pair,proof⟩ := audited ok
  obtain ⟨_,_,n,eq,cert,ls,rs,all⟩ := (scheme b).file proof
  rw [pair] at eq
  cases eq
  exact ⟨⟨n,cert⟩,ls,rs,all⟩

#print axioms checked
#print axioms selected
#print axioms condition
#print axioms no_stronger
#print axioms sound
#print axioms prior_everywhere
#print axioms prior_miss
#print axioms nullable
#print axioms key_checked
#print axioms argument
#print axioms keyed
#print axioms receiver_checked
#print axioms receiver_key
#print axioms projected
#print axioms audited
#print axioms file

end GuardedNumbers

-- Fixed fixtures. The grant on the local allows the structural comparison
-- to produce a candidate. The extra analysis must independently account
-- for every numeric site and must find the same provider on both sides.
namespace GuardedNumbers.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Context

structure Expected where
  bodies : Nat
  index : Nat
  slot : Nat
  pcs : Nat × Nat × Nat × Nat
  calls : Nat
  method : String
  test : String
  symbol : Option String

def origin (a : Image) (i : Nat) (q : Demand) (name : String) : Option (String × Nat × Nat × Nat × Nat) := do
  let id ← key a i q name
  let r ← receiver a i q id
  let provider ← producer a.pool (atIndex a i) r.store.source
  return (provider,r.slot,r.store.fromPC,r.store.pc,r.read q id)

def checkSite (a : Image) (c : Claim Demand) (e : Expected) : Bool :=
  let q := c.demand
  let op := q.store.source
  let sent := (atIndex a c.index).code.toList.filter (·.label == op)
  let source := producer a.pool (atIndex a c.index) op
  c.index == e.index && q.root == c.index && q.slot == e.slot &&
    (q.store.fromPC,q.store.pc,q.read,c.pc) == e.pcs && sent.length == e.calls &&
    (key a c.index q "seconds").isSome == (e.symbol == some "seconds") &&
    (key a c.index q "zone").isSome == (e.symbol == some "zone") &&
    source == some e.method && q.test.op == e.test

def positive : List (String × Expected) :=
  [("fileutils",⟨209,108,0,(2,5,13,15),1,"blksize","==",none⟩),
   ("time",⟨22,13,6,(52,56,81,83),21,"[]","<",some "seconds"⟩),
   ("second",⟨2,1,0,(2,5,19,21),2,"blksize","==",none⟩),
   ("keyed",⟨2,1,0,(4,7,23,25),2,"[]","<",some "seconds"⟩),
   ("otherKey",⟨2,1,0,(4,7,23,25),2,"[]","<",some "zone"⟩),
   ("zone",⟨2,1,0,(15,18,26,28),1,"[]","==",some "zone"⟩),
   ("seconds",⟨2,1,0,(15,18,26,28),1,"[]","==",some "seconds"⟩),
   ("sourced",⟨2,1,0,(11,14,22,24),1,"[]","<",some "seconds"⟩),
   ("different",⟨2,1,0,(22,25,33,35),1,"[]","<",some "seconds"⟩),
   ("bypassKey",⟨2,1,0,(19,22,30,32),1,"[]","<",none⟩),
   ("substitute",⟨2,1,0,(18,21,29,31),1,"[]","<",some "seconds"⟩)]

def provider : String → Option (String × Nat × Nat × Nat × Nat)
  | "time" => some ("_strptime",7,12,15,48)
  | "zone" | "seconds" => some ("_strptime",1,6,9,11)
  | "sourced" => some ("lookup",1,2,5,7)
  | "substitute" => some ("other",1,9,12,14)
  | _ => none

def negative := ["drop","other","late","join","revisit","bypass","notnil"]

def run (name before after : String) : IO Unit := do
  let x ← Observation.input before
  let y ← Observation.input after
  let localName := match name with
    | "fileutils" => "s"
    | "time" => "seconds"
    | "zone" | "seconds" => "zone"
    | _ => "x"
  let laws := ["numeric-predicates","number:" ++ localName]
  let result ← IO.ofExcept (GuardedNumbers.audit laws x y)
  match positive.lookup name with
  | some e =>
    let some (a,b,rows) := result | throw (IO.userError s!"{name}: no guarded demand")
    let [c] := rows.flatten | throw (IO.userError s!"{name}: expected one claim")
    unless rows.length == e.bodies && checkSite a c e && checkSite b c e do
      throw (IO.userError s!"{name}: changed origin")
    for image in [a,b] do
      unless origin image c.index c.demand (e.symbol.getD "seconds") == provider name do
        throw (IO.userError s!"{name}: changed table receiver")
  | none =>
    unless result.isNone do throw (IO.userError s!"{name}: unexpected guarded demand")
    let some (a,b) ← IO.ofExcept (Site.readPair laws x y) | throw (IO.userError s!"{name}: unreadable")
    let comparable := Site.Exec.check 128 laws a b
    if negative.contains name then
      unless comparable && (Context.numbers.inventory laws a (plans 128 laws a b)).isSome do
        throw (IO.userError s!"{name}: failed before guarded analysis")
    else if comparable then
      throw (IO.userError s!"{name}: missed a change to the call or predicate")

end GuardedNumbers.Fixture

open GuardedNumbers.Fixture in
def main (args : List String) : IO Unit := do
  let names := positive.map Prod.fst ++ negative ++ ["changedKey","changedPredicate"]
  let mut rest := args
  for name in names do
    let n :: before :: after :: more := rest | throw (IO.userError s!"missing {name}")
    unless name == n do throw (IO.userError s!"expected {name}, got {n}")
    run name before after
    rest := more
  unless rest.isEmpty do throw (IO.userError "extra arguments")
  IO.println "checked guarded number origins"
