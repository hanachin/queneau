import MatchOffsets
import BodyArithmetic

/-! A successful built-in call on a known match, with an explicit
    method selection at the time of the call. Unknown operations are
    left to the base VM, including exceptional and interrupting calls.
    The regexp engine and the choice of implementation are external. -/
namespace GuardedNumbers.Indexed.Match.Dispatch
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

inductive Method where
  | beginAt
  | substring
  deriving DecidableEq, Repr

-- Slot zero describes the whole match. Groups may be absent.
structure Hit where
  byteStart : Nat
  characterStart : Nat
  text : Value
  groups : Array Capture := #[]

def Hit.captures (h : Hit) : Array Capture :=
  #[⟨h.byteStart,h.characterStart⟩] ++ h.groups

theorem Hit.first (h : Hit) :
    Complete h.captures ∧ offset h.captures 0 = some (.integer h.characterStart) := by
  have zero : h.captures[0]? = some ⟨h.byteStart,h.characterStart⟩ := by
    simp [captures,Array.getElem?_append]
  exact ⟨⟨_,zero,by simp⟩,by simp [offset,guard,zero]⟩

structure Table (H : Type) where
  lookup : H → Nat → Option Hit
  chosen : Method → Frame H → Nat → Bool
  finish : Method → Frame H → Frame H

variable {H : Type} {a : Image} {i k x : Nat} {p : Query} {s t : State (Frame H)}
  {base : Host (Frame H)} {initial : Process (Frame H)} {l : Label}
  {touch : Frame H → H} {d : Table H} {pool : Machine.Pool}

def kind (pool : Machine.Pool) (mid : Nat) : Option Method :=
  if pool[mid]? = some (symbol "begin") then some .beginAt
  else if pool[mid]? = some (symbol "[]") then some .substring else none

def serve (d : Table H) (pool : Machine.Pool) (mid : Nat) (s : State (Frame H)) :
    Option (State (Frame H)) := do
  let .integer arg :: .ref id :: rest := s.stack | none
  guard (arg = 0)
  let which ← kind pool mid
  guard (d.chosen which s.world id)
  let hit ← d.lookup s.world.extra id
  let result := match which with
    | .beginAt => Value.integer hit.characterStart
    | .substring => hit.text
  return {s with stack := result :: rest, world := d.finish which s.world}

def resolve (d : Table H) (pool : Machine.Pool) (l : Label) (s : State (Frame H)) :=
  match l with
  | ⟨"send",0,[.call (mid+1) 16 1 [],.word 0]⟩ => serve d pool mid s
  | _ => none

def invoke (d : Table H) (vm : Runtime (Frame H))
    (pool : Machine.Pool) (l : Label) (s : State (Frame H)) :=
  match resolve d pool l s with
  | none => vm.primitive pool l s
  | some t => .ok t

def withCalls (d : Table H) (base : Host (Frame H)) : Host (Frame H) :=
  {base with vm := fun i => {base.vm i with primitive := invoke d (base.vm i)}}

theorem executed (selected : resolve d pool l s = some t) :
    (step pool ((install touch (withCalls d base)).vm i) l s).2 = .take 0 t ∧
      t.locals = s.locals := by
  unfold resolve at selected
  split at selected <;> try contradiction
  constructor
  · simp [step,Flow.Machine.advance,install,run,back,outer,withCalls,invoke,resolve,selected,applyEffect]
  · unfold serve at selected
    split at selected <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at selected
    obtain ⟨_,_,_,_,_,_,rfl⟩ := selected
    rfl

theorem result {rest : List Value} (valid : p.Valid a i "$~" "begin")
    (zero : p.argument = 0) (stack : s.stack = .integer p.argument :: s.world.backref :: rest)
    (selected : resolve d a.pool p.call s = some t) :
    ∃ id hit, s.world.backref = .ref id ∧ d.lookup s.world.extra id = some hit ∧
      t.stack = .integer hit.characterStart :: rest := by
  obtain ⟨_,_,_,_,_,sym,_⟩ := valid
  cases ref : s.world.backref <;>
    simp [resolve,Query.call,serve,kind,sym,stack,zero,ref,guard,Option.bind_eq_some_iff] at selected
  obtain ⟨_,hit,found,rfl⟩ := selected
  exact ⟨_,hit,rfl,found,rfl⟩

-- The two coverage obligations are about which calls were served.
-- Neither prescribes a return value or the value in the slot.
def Begin (d : Table H) (a : Image) (host : Host (Frame H)) (initial : Process (Frame H))
    (i : Nat) (p : Query) :=
  ∀ u, At a host initial i p.number.store.fromPC u → ∀ k v,
    (step a.pool (host.vm i) p.call u).2 = .take k v → p.number.feeds a host i v →
    (resolve d a.pool p.call u).isSome

def Between (d : Table H) (a : Image) (host : Host (Frame H)) (initial : Process (Frame H))
    (i : Nat) (q : Demand) :=
  ∀ op ∈ remaining a i q, ∀ u, At a host initial i op.pc u → ∀ v,
    (step a.pool (host.vm i) op.label u).2 = .take 0 v →
    Slots.Leads a host i q.slot q.read (Slots.data (atIndex a i) q.slot q.read) (Slots.target op 0) v →
    (resolve d a.pool op.label u).isSome

def captures (d : Table H) (h : H) (id : Nat) := (d.lookup h id).map Hit.captures

theorem lookup (valid : p.Valid a i "$~" "begin") (zero : p.argument = 0)
    (used : Begin d a (install touch (withCalls d base)) initial i p) :
    Lookup a (install touch (withCalls d base)) initial i p (captures d) := by
  intro u seen rest stack k v go feeds
  obtain ⟨t,selected⟩ := Option.isSome_iff_exists.mp (used u seen k v go feeds)
  obtain ⟨id,hit,ref,found,top⟩ := result valid zero stack selected
  have ran := (executed (i := i) (touch := touch) (base := base) selected).1
  rw [ran] at go
  cases go
  exact ⟨id,hit.captures,_,rest,ref,by simp [captures,found],hit.first.1,by rw [zero]; exact hit.first.2,top⟩

theorem keep {q : Demand} (used : Between d a (install touch (withCalls d base)) initial i q) :
    Keep a (install touch (withCalls d base)) initial i q := by
  intro op mem u seen has v go leads
  obtain ⟨t,selected⟩ := Option.isSome_iff_exists.mp (used op mem u seen v go leads)
  obtain ⟨ran,sameLocals⟩ := executed (i := i) (touch := touch) (base := base) selected
  rw [ran] at go
  cases go
  unfold Local.Has at *
  rwa [sameLocals]

def Covered (d : Table H) (a : Image) (host : Host (Frame H)) (s : State (Frame H))
    (root x i : Nat) (p : Query) :=
  Begin d a host (start root x s) i p ∧ Between d a host (start root x s) i p.number ∧
    Source.Standard a.pool (host.vm i) (fun _ => False) false p.number.test

theorem file {left right : IBF.Input} {rows : Context.Rows Query} {b : Image}
    {args : List String} {y : Nat}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b "$~" "begin" 0).audit 128 args left right = .ok (some rows))
    (bound : i < a.bodies.size)
    (ent : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a (install touch (withCalls d base)))
    (given : ∀ cs, rows[i]? = some cs → ∀ c ∈ cs,
      Covered d a (install touch (withCalls d base)) s i x c.index c.demand) :
    Agreement a b (install touch (withCalls d base)) (start i x s) (start i y s) := by
  apply Match.file (captures := captures d) pair ok bound ent calls
  obtain ⟨_,_,_,all⟩ := Indexed.file pair ok
  obtain ⟨cs,row,cert,_⟩ := all i bound
  intro ds found c mem
  rw [row] at found
  cases found
  obtain ⟨_,zero,valid,_⟩ := cert c mem
  obtain ⟨used,through,standard⟩ := given _ row c mem
  exact ⟨keep through,standard,lookup valid zero used⟩

-- A concrete model of numeric-predicates on integers. Keep the base
-- implementation for any other receiver or argument list.
def binary (t : Test) (s : State H) : Option (State H) := do
  let .integer y :: .integer x :: rest := s.stack | none
  return {s with stack := .bool (Arithmetic.op x y t) :: rest}

def unary (t : Test) (s : State H) : Option (State H) := do
  let .integer x :: rest := s.stack | none
  return {s with stack := .bool (Arithmetic.pred x t) :: rest}

def integerOp (l : Label) (s : State H) : Option (State H) :=
  if l == send "==" 1 then binary .zero s else
  if l == send "<" 1 then binary .negative s else
  if l == send ">" 1 then binary .positive s else
  if l == send "zero?" 0 then unary .zero s else
  if l == send "negative?" 0 then unary .negative s else
  if l == send "positive?" 0 then unary .positive s else none

def arithmetic (vm : Runtime H) (p : Machine.Pool) (l : Label) (s : State H) :=
  match integerOp l s with
  | some t => Except.ok t
  | none => vm.primitive p l s

def numbers (base : Host H) : Host H :=
  {base with vm := fun i => {base.vm i with primitive := arithmetic (base.vm i)}}

def model (touch : Frame H → H) (d : Table H) (base : Host (Frame H)) :=
  install touch (withCalls d (numbers base))

theorem operations :
    Arithmetic.Builtins pool ((model touch d base).vm i) := by
  constructor
  · intro t x y u
    cases t <;> rfl
  · intro t x u
    cases t <;> rfl

-- This statement needs no numeric-site answer from the caller. In
-- addition to the opaque router, ask only which calls used the table.
theorem model_file {left right : IBF.Input} {rows : Context.Rows Query} {b : Image}
    {args : List String} {y : Nat}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b "$~" "begin" 0).audit 128 args left right = .ok (some rows))
    (bound : i < a.bodies.size)
    (ent : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a base)
    (given : ∀ cs, rows[i]? = some cs → ∀ c ∈ cs,
      Begin d a (model touch d base) (start i x s) c.index c.demand ∧
      Between d a (model touch d base) (start i x s) c.index c.demand.number) :
    Agreement a b (model touch d base) (start i x s) (start i y s) := by
  apply file (d := d) (touch := touch) (base := numbers base) pair ok bound ent calls
  intro cs found c mem
  obtain ⟨one,two⟩ := given cs found c mem
  exact ⟨one,two,Arithmetic.standard (operations (d := d) (base := base) (touch := touch)) _ _⟩

#print axioms operations
#print axioms model_file

#print axioms Hit.first
#print axioms executed
#print axioms result
#print axioms lookup
#print axioms keep
#print axioms file

end GuardedNumbers.Indexed.Match.Dispatch
