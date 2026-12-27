import BodyContext
import BodyInputs

/-! An unpack can fill several locals. Walk back over the stores
    that have already consumed a leading value. Check all incoming
    edges, then constrain only the selected element of the actual
    array, including MRI's implicit nil on a short input. -/
namespace Site.Exec.Stack.Unpack
open Flow Flow.Machine Local Origin

structure Form where
  width : Nat
  flags : Nat
  event : Nat
  deriving DecidableEq

def Form.size (d : Form) := d.width + d.flags % 2

def Form.restAt (d : Form) : Option Nat :=
  if d.flags == 1 then some d.width else if d.flags == 3 then some 0 else none

def Form.start (d : Form) := if d.flags == 3 then 1 else 0

def Form.op (d : Form) : Label := ⟨"expandarray",d.event,[.word d.width,.word d.flags]⟩

structure Field where
  first : Nat
  form : Form
  index : Nat
  deriving DecidableEq

def pop : Label → Bool
  | ⟨"setlocal_WC_0",_,[.word (_+3)]⟩ | ⟨"setlocal",_,[.word (_+3),.word 0]⟩
  | ⟨"pop",_,[]⟩ => true
  | _ => false

-- This is only a candidate path, newest label first.
def prior (b : Body) : Nat → Nat → Label → List Label
  | 0,_,_ => []
  | fuel+1,pc,l => Id.run do
    unless pop l do return []
    let some op := before b pc | return []
    return op.label :: prior b fuel op.pc op.label

def decode : Label → Option Form
  | ⟨"expandarray",e,[.word n,.word f]⟩ => if f ≤ 3 then some ⟨n,f,e⟩ else none
  | _ => none

def recognize : List Label → Nat → Label → Option Field
  | [],pc,l => (decode l).map fun d => ⟨pc,d,0⟩
  | h :: tail,pc,l =>
    if pop l then (recognize tail (previous pc h) h).map fun r => {r with index := r.index+1}
    else none

def select (b : Body) (pc : Nat) (l : Label) : Option Field := do
  let ls := prior b b.code.size pc l
  let r ← recognize ls pc l
  guard (r.index < r.form.size && preceding b (fun _ => true) ls pc)
  return r

variable {H : Type} {host : Host H} {a : Image} {i x n k pc : Nat} {l : Label}
  {p : Pool} {vm : Runtime H} {s t : State H} {initial : Process H}
  {r : Field} {property : Value → Prop}

abbrev Arrays (H : Type) := H → Value → Option (List Value)

def element (xs : List Value) (n : Nat) := xs[n]?.getD Value.nil

def Input (arrays : Arrays H) (s : State H) : Option (List Value) :=
  s.stack.head?.bind (arrays s.world)

-- MRI puts the rest array after leading fields, before trailing
-- fields. For a short post group nil fills positions on the right.
def Form.values (d : Form) (xs : List Value) :=
  if d.flags < 2 then xs else xs.drop (xs.length - d.width)

def Form.output (d : Form) (j : Nat) (xs : List Value) (v : Value) : Prop :=
  if d.restAt = some j then ∃ id, v = .ref id
  else v = element (d.values xs) (j - d.start)

def Field.need (r : Field) (property : Value → Prop) (xs : List Value) : Prop :=
  ∀ v, r.form.output r.index xs v → property v

-- Only constrain a normal completion. Failure needs no type fact.
def Expands (p : Pool) (vm : Runtime H) (arrays : Arrays H) (f : Form) :=
  ∀ s k t, (step p vm f.op s).2 = .take k t → ∃ xs, Input arrays s = some xs ∧
    ∀ j, j < f.size → ∃ v, t.stack[j]? = some v ∧ f.output j xs v

def Applies (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (property : Value → Prop) (r : Field) (arrays : Arrays H) :=
  ∀ s, At a host initial i r.first s → ∀ k t, (step a.pool (host.vm i) r.form.op s).2 = .take k t →
    ∀ xs, Input arrays s = some xs → r.need property xs

def Known (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (property : Value → Prop) (r : Field) :=
  ∃ arrays, Expands a.pool (host.vm i) arrays r.form ∧ Applies a host initial i property r arrays

private theorem local_drop (go : localSlot false n s = .take k t) :
    (∃ v, s.stack = v :: t.stack) ∧ s.world = t.world := by
  cases eq : s.stack with
  | nil => simp only [localSlot,eq] at go; split at go <;> first | contradiction | split at go <;> contradiction
  | cons w rest =>
    simp only [localSlot,eq] at go
    split at go
    · contradiction
    split at go
    · contradiction
    cases go
    exact ⟨⟨_,rfl⟩,rfl⟩

private theorem dropped (consumes : pop l) (go : (step p vm l s).2 = .take k t) :
    (∃ v, s.stack = v :: t.stack) ∧ s.world = t.world := by
  unfold pop at consumes
  split at consumes
  · simp [step,Flow.Machine.advance] at go
    exact local_drop go
  · simp [step,Flow.Machine.advance] at go
    exact local_drop go
  · simp [step,Flow.Machine.advance] at go
    split at go
    · cases go; exact ⟨⟨_,by assumption⟩,rfl⟩
    · contradiction
  · contradiction

-- A normal execution of the selected chain has advanced by exactly
-- index elements. Keep the old array state even if a store overwrote
-- the variable originally holding it.
theorem recorded {ls : List Label} (ok : recognize ls pc l = some r)
    (visit : At a host initial i pc s) (go : (step a.pool (host.vm i) l s).2 = .take k t)
    (history : Past a host initial i ls pc s) :
    ∃ u v j, At a host initial i r.first u ∧
      (step a.pool (host.vm i) r.form.op u).2 = .take j v ∧
      t.world = v.world ∧ ∀ z, t.stack[z]? = v.stack[r.index + z]? := by
  induction ls generalizing pc l s k t r with
  | nil =>
    obtain ⟨f,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    unfold decode at hit
    split at hit <;> try contradiction
    split at hit
    · cases hit
      exact ⟨s,t,k,visit,go,rfl,fun z => by simp⟩
    · contradiction
  | cons h tail ih =>
    simp only [recognize] at ok
    split at ok <;> try contradiction
    obtain ⟨priorStep,found,rfl⟩ := Option.map_eq_some_iff.mp ok
    cases history with
    | step _ earlier before rest =>
      obtain ⟨u,v,j,started,expanded,world,take⟩ := ih found earlier before rest
      obtain ⟨⟨w,unstack⟩,same⟩ := dropped (by assumption) go
      refine ⟨u,v,j,started,expanded,same.symm.trans world,?_⟩
      intro z
      have eq := take (z+1)
      rw [unstack,List.getElem?_cons_succ] at eq
      simpa only [Nat.add_assoc,Nat.add_comm 1 z] using eq

theorem offers (cert : select (atIndex a i) pc l = some r) (init : Started a initial)
    (calls : Scope.Opaque a host) (h : Known a host initial i property r) :
    Offers a host initial i property (pc,l) := by
  intro s _ visit k t go
  simp [select,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨bound,lt,real⟩ := cert
  rw [← calls i] at real
  obtain ⟨u,v,j,seen,expanded,_,stack⟩ := recorded bound visit go (past init visit real)
  obtain ⟨arr,model,assumption⟩ := h
  obtain ⟨xs,read,ok⟩ := model _ _ _ expanded
  obtain ⟨picked,point,result⟩ := ok r.index lt
  have val := (stack 0).trans point
  have good := assumption _ seen _ _ expanded _ read picked result
  cases eq : t.stack with
  | nil => simp [eq] at val
  | cons w rest =>
    simp [eq] at val
    subst w
    exact ⟨_,_,rfl,good⟩

end Site.Exec.Stack.Unpack
