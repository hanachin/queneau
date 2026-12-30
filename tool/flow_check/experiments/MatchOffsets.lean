import IndexedNumbers

/-! A model for a backreference and a separate lexical parent. A read
    can update the opaque part of the world. No equivalence with MRI's
    dispatch or regular expression engine is assumed by the CLI. -/
namespace GuardedNumbers.Indexed.Match
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

structure Frame (H : Type) where
  backref : Value
  parent : Array Value
  extra : H
  deriving DecidableEq

variable {H : Type} {a : Image} {i n k x : Nat} {p : Query} {s t : State (Frame H)}
  {base : Host (Frame H)} {initial : Process (Frame H)} {l : Label}
  {touch : Frame H → H}

def back (pool : Machine.Pool) : Label → Bool
  | ⟨"getglobal",_,[.word id]⟩ => decide (pool[id]? = some (symbol "$~"))
  | _ => false

def outer : Label → Option Nat
  | ⟨"setlocal_WC_1",_,[.word (n+3)]⟩ => some n
  | _ => none

def handled (pool : Machine.Pool) (l : Label) := back pool l || (outer l).isSome

def write (n : Nat) (s : State (Frame H)) : Except (Result (Frame H)) (State (Frame H)) :=
  match s.stack with
  | [] => .error .invalid
  | v :: xs =>
    if n < s.world.parent.size then
      .ok {s with stack := xs, world := {s.world with parent := s.world.parent.setIfInBounds n v}}
    else .error .invalid

def run (touch : Frame H → H) (vm : Runtime (Frame H))
    (pool : Machine.Pool) (l : Label) (s : State (Frame H)) :=
  if back pool l then
    .ok {s with stack := s.world.backref :: s.stack, world := {s.world with extra := touch s.world}}
  else match outer l with
    | none => vm.primitive pool l s
    | some n => write n s

def install (touch : Frame H → H) (base : Host (Frame H)) : Host (Frame H) :=
  {base with vm := fun i => {base.vm i with primitive := run touch (base.vm i)}}

def same (w : Frame H) (z : Value) := z = w.backref

theorem read {m : String} (ok : p.Valid a i "$~" m) :
    Read a (install touch base) initial i p same := by
  intro u _ k v go
  obtain ⟨_,_,_,_,_,_,_,sym,_⟩ := ok
  simp [Query.get,word,step,Flow.Machine.advance,install,run,back,sym,applyEffect] at go
  obtain ⟨_,rfl⟩ := go
  exact ⟨_,_,rfl,rfl⟩

theorem local_slot (builtin : handled a.pool l)
    (go : (step a.pool ((install touch base).vm i) l s).2 = .take k t) :
    t.locals = s.locals := by
  simp only [handled,Bool.or_eq_true] at builtin
  rcases builtin with read | parent
  · unfold back at read
    split at read <;> try contradiction
    subst_vars
    simp at read
    simp [step,Flow.Machine.advance,install,run,back,read,applyEffect] at go
    obtain ⟨_,rfl⟩ := go
    rfl
  · unfold outer at parent
    split at parent <;> try contradiction
    subst_vars
    rename_i _ event n
    cases stack : s.stack <;> by_cases valid : n < s.world.parent.size <;>
      simp [step,Flow.Machine.advance,install,run,back,outer,write,stack,valid,applyEffect] at go
    obtain ⟨_,rfl⟩ := go
    rfl

def remaining (a : Image) (i : Nat) (q : Demand) :=
  let b := atIndex a i
  (Slots.requests b q.slot (Slots.data b q.slot q.read)).filter fun op => !handled a.pool op.label

def Keep (a : Image) (host : Host (Frame H)) (initial : Process (Frame H)) (i : Nat) (q : Demand) :=
  ∀ op ∈ remaining a i q, ∀ u, At a host initial i op.pc u → Local.Has integer u q.slot → ∀ v,
    (step a.pool (host.vm i) op.label u).2 = .take 0 v →
    Slots.Leads a host i q.slot q.read (Slots.data (atIndex a i) q.slot q.read) (Slots.target op 0) v →
    Local.Has integer v q.slot

theorem preserve {q : Demand} (keep : Keep a (install touch base) initial i q) :
    Slots.Preserve a (install touch base) initial i q.slot q.read integer
      (Slots.data (atIndex a i) q.slot q.read) := by
  intro op mem u seen has v go path
  by_cases builtin : handled a.pool op.label
  · obtain ⟨z,got,ok⟩ := has
    exact ⟨z,by rw [local_slot builtin go]; exact got,ok⟩
  · exact keep op (List.mem_filter.mpr ⟨mem,by simp [builtin]⟩) u seen has v go path

#print axioms read
#print axioms local_slot
#print axioms preserve

-- Given a successful match, describe the character-position lookup
-- after MRI has resolved an integer index. No regexp parsing, byte
-- conversion or dispatch implementation is certified by this model.
structure Capture where
  byteStart : Int
  characterStart : Nat
  deriving DecidableEq, Repr

def offset (captures : Array Capture) (arg : Int) : Option Value := do
  guard (0 ≤ arg)
  let entry ← captures[arg.toNat]?
  return if entry.byteStart < 0 then .nil else .integer entry.characterStart

def Complete (captures : Array Capture) :=
  ∃ whole, captures[0]? = some whole ∧ 0 ≤ whole.byteStart

theorem full {captures : Array Capture} (valid : Complete captures) :
    ∃ n : Nat, offset captures 0 = some (.integer n) := by
  obtain ⟨w,first,ok⟩ := valid
  exact ⟨w.characterStart,by simp [offset,guard,first,Int.not_lt.mpr ok]⟩

theorem absent {captures : Array Capture} {v : Capture} (found : captures[n]? = some v)
    (missing : v.byteStart < 0) : offset captures n = some .nil := by
  simp [offset,guard,found,missing]

theorem different {captures : Array Capture} {v : Capture} (valid : Complete captures)
    (found : captures[n]? = some v) (missing : v.byteStart < 0) :
    n ≠ 0 ∧ offset captures n ≠ offset captures 0 := by
  obtain ⟨_,ok⟩ := full valid
  have diff : offset captures n ≠ offset captures 0 := by rw [absent found missing,ok]; simp
  exact ⟨by intro eq; subst n; exact diff rfl,diff⟩

-- A dispatch contract for the actual receiver in the state just
-- before the send. Normal replies on paths bypassing the read are
-- unrestricted. There is no name-based assumption that a call uses
-- the built-in implementation.
def Lookup (a : Image) (host : Host (Frame H)) (initial : Process (Frame H))
    (i : Nat) (p : Query) (captures : H → Nat → Option (Array Capture)) :=
  ∀ u, At a host initial i p.number.store.fromPC u → ∀ rest,
    u.stack = .integer p.argument :: u.world.backref :: rest → ∀ k v,
    (step a.pool (host.vm i) p.call u).2 = .take k v → p.number.feeds a host i v →
    ∃ id xs z tail, u.world.backref = .ref id ∧ captures u.world.extra id = some xs ∧ Complete xs ∧
      offset xs p.argument = some z ∧ v.stack = z :: tail

theorem answer {host : Host (Frame H)} {captures : H → Nat → Option (Array Capture)}
    (zero : p.argument = 0) (source : Lookup a host initial i p captures) :
    Answer a host initial i p same := by
  intro u seen z rest stack actual k v go fed
  obtain ⟨_,xs,w,tail,_,_,valid,pos,top⟩ := source u seen rest (actual ▸ stack) k v go fed
  obtain ⟨n,atZero⟩ := full valid
  rw [zero,atZero] at pos
  cases pos
  exact ⟨_,_,top,trivial⟩

-- A nil return at the actual test cannot be justified by the
-- optional return type in a signature.
theorem rejects_nil {host : Host H} {startAt : Process H} {u v : State H}
    {eligible : H → Value → Prop} {z : Value} {rest tail : List Value}
    (seen : At a host startAt i p.number.store.fromPC u)
    (stack : u.stack = .integer p.argument :: z :: rest) (prop : eligible u.world z)
    (go : (step a.pool (host.vm i) p.call u).2 = .take k v)
    (fed : p.number.feeds a host i v) (bad : v.stack = .nil :: tail) :
    ¬ Answer a host startAt i p eligible := by
  intro yes
  obtain ⟨w,_,top,ok⟩ := yes u seen z rest stack prop k v go fed
  rw [bad] at top
  cases (List.cons.inj top).1
  exact ok

def Conditions (a : Image) (host : Host (Frame H)) (s : State (Frame H))
    (root x i : Nat) (p : Query) (captures : H → Nat → Option (Array Capture)) :=
  Keep a host (start root x s) i p.number ∧
    Source.Standard a.pool (host.vm i) (fun _ => False) false p.number.test ∧
    Lookup a host (start root x s) i p captures

theorem file {left right : IBF.Input} {rows : Context.Rows Query} {b : Image}
    {args : List String} {y : Nat} {captures : H → Nat → Option (Array Capture)}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b "$~" "begin" 0).audit 128 args left right = .ok (some rows))
    (bound : i < a.bodies.size)
    (ent : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a (install touch base))
    (given : ∀ cs, rows[i]? = some cs → ∀ c ∈ cs,
      Conditions a (install touch base) s i x c.index c.demand captures) :
    Agreement a b (install touch base) (start i x s) (start i y s) := by
  obtain ⟨_,_,_,all⟩ := Indexed.file pair ok
  obtain ⟨cs,row,cert,correct⟩ := all i bound
  apply correct _ _ _ _ ent calls
  intro c mem
  obtain ⟨root,zero,valid,_⟩ := cert c mem
  obtain ⟨keep,ops,source⟩ := given cs row c mem
  dsimp only [requires]
  rw [root]
  exact ⟨preserve keep,ops,same,read valid,answer zero source⟩

#print axioms full
#print axioms absent
#print axioms different
#print axioms answer
#print axioms rejects_nil
#print axioms file

end GuardedNumbers.Indexed.Match
