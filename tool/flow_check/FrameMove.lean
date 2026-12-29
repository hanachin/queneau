import BodySegments

/-! A pure producer can move across a local write if the producer
    cannot read that slot. Neither the value below the producer nor the
    state before the write is restricted. In particular this does not
    move a method call, an allocation, a poll or a captured write. -/
namespace Site.Exec.Frames
open Flow Flow.Machine

-- Slot numbers in this file are zero-based, unlike MRI's EP offsets.
inductive Load where
  | slot (n : Nat)
  | parent (n : Nat)
  | nil | self | zero | one
  | object (id : Nat)
  deriving DecidableEq, Repr

def Load.label : Load → Label
  | .slot i => word "getlocal_WC_0" (i+3)
  | .parent i => word "getlocal_WC_1" (i+3)
  | .nil => plain "putnil"
  | .self => plain "putself"
  | .zero => plain "putobject_INT2FIX_0_"
  | .one => plain "putobject_INT2FIX_1_"
  | .object i => word "putobject" i

def Load.read : Label → Option Load
  | ⟨"getlocal_WC_0",0,[.word (i+3)]⟩ => some (.slot i)
  | ⟨"getlocal_WC_1",0,[.word (i+3)]⟩ => some (.parent i)
  | ⟨"putnil",0,[]⟩ => some .nil
  | ⟨"putself",0,[]⟩ => some .self
  | ⟨"putobject_INT2FIX_0_",0,[]⟩ => some .zero
  | ⟨"putobject_INT2FIX_1_",0,[]⟩ => some .one
  | ⟨"putobject",0,[.word i]⟩ => some (.object i)
  | _ => none

variable {H : Type}

-- The lexical parent belongs to the current activation. Its contents
-- may change at any call, callback, retry or interrupt. Only a WC_1 read
-- is interpreted here. Retained writes still run the shared service
-- with the entire state (including the old parent and the new value).
abbrev View (H : Type) := H → Array Value

def reading (view : View H) (vm : Runtime H) : Runtime H :=
  {vm with primitive := fun pool l s =>
    match l with
    | ⟨"getlocal_WC_1",0,[.word (n+3)]⟩ =>
      match (view s.world)[n]? with
      | none => .error .invalid
      | some v => .ok {s with stack := v :: s.stack}
    | _ => vm.primitive pool l s}

def Load.value (p : Pool) (view : View H) (s : State H) : Load → Option Value
  | .slot i => s.locals[i]?
  | .parent i => (view s.world)[i]?
  | .nil => some .nil
  | .self => some s.self
  | .zero => some (.integer 0)
  | .one => some (.integer 1)
  | .object i => literal p i

def Load.independent (k : Nat) : Load → Bool
  | .slot i => k != i
  | _ => true

def Load.inBounds (p : Pool) (b : Body) : Load → Bool
  | .slot i => decide (i < b.frame.locals.size)
  | .parent i => decide (i < b.outer.size)
  | .object i => (literal p i).isSome
  | _ => true

def store (k : Nat) := word "setlocal_WC_0" (k+3)
def parallel (q : Load) (k : Nat) := #[q.label,plain "swap",store k]
def sequential (q : Load) (k : Nat) := #[store k,q.label]

variable {k : Nat} {q : Load} (p : Pool) (view : View H) (vm : Runtime H)

private def push (s : State H) (log : History) : Option Value → Batch H
  | none => .stop .invalid log
  | some v => .live {s with stack := v :: s.stack} log

private theorem load (q : Load) (s : State H) (log : History) :
    scalar p (reading view vm) q.label (.live s log) = push s log (q.value p view s) := by
  cases q <;> simp [scalar,step,advance,Load.label,plain,word,localSlot,Load.value,record,push]
  · rename_i i
    rw [if_neg (by omega)]
    cases s.locals[i]? <;> rfl
  · rename_i i
    simp [reading]
    cases (view s.world)[i]? <;> rfl
  · rename_i i
    cases literal p i <;> rfl

private theorem write (k : Nat) (s : State H) (log : History) :
    scalar p vm (store k) (.live s log) =
      match s.locals[k]?,s.stack with
      | some _,v :: tail => .live {s with locals := s.locals.setIfInBounds k v,stack := tail} log
      | _,_ => .stop .invalid log := by
  simp [scalar,step,advance,store,word,localSlot,record]
  rw [if_neg (by omega)]
  cases s.locals[k]? <;> cases s.stack <;> rfl

private theorem swap (s : State H) (log : History) :
    scalar p vm (plain "swap") (.live s log) =
      match s.stack with
      | v :: w :: tail => .live {s with stack := w :: v :: tail} log
      | _ => .stop .invalid log := by
  simp [scalar,step,advance,plain,record]
  cases s.stack with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

theorem stable (ok : q.independent k) (s : State H) (tail : List Value) (v : Value) :
    q.value p view {s with locals := s.locals.setIfInBounds k v,stack := tail} = q.value p view s := by
  cases q <;> try rfl
  simp only [Load.independent,bne_iff_ne] at ok
  exact Array.getElem?_setIfInBounds_ne ok

-- Equality includes all locals, the remaining stack, self, the world,
-- the complete poll history and failure on malformed entry states.
theorem commute (ok : q.independent k) (s : State H) (log : History) :
    run (scalar p (reading view vm)) (parallel q k) (.live s log) =
    run (scalar p (reading view vm)) (sequential q k) (.live s log) := by
  let op := scalar p (reading view vm)
  change op (store k) (op (plain "swap") (op q.label (.live s log))) =
    op q.label (op (store k) (.live s log))
  unfold op
  rw [load,write]
  cases hv : q.value p view s <;> cases hs : s.stack <;> cases hk : s.locals[k]? <;>
    simp only [push,swap,write,load,stable p view ok,hv,hs,hk] <;> rfl

-- The previous stack top is written and the independent load takes
-- its place. No assumption is made about the stack below these values.
theorem transfer_of_load (ok : q.independent k) (s : State H) (log : History)
    {v old read : Value} {tail : List Value} (stack : s.stack = v :: tail)
    (has : s.locals[k]? = some old) (found : q.value p view s = some read) :
    let out := Batch.live {s with locals := s.locals.setIfInBounds k v,stack := read :: tail} log
    run (scalar p (reading view vm)) (parallel q k) (.live s log) = out ∧
    run (scalar p (reading view vm)) (sequential q k) (.live s log) = out := by
  rw [commute p view vm ok]
  suffices run (scalar p (reading view vm)) (sequential q k) (.live s log) =
      .live {s with locals := s.locals.setIfInBounds k v,stack := read :: tail} log from ⟨this,this⟩
  let op := scalar p (reading view vm)
  change op q.label (op (store k) (.live s log)) = _
  unfold op
  simp only [write,stack,has,load,stable p view ok,found,push]

-- In the outer case the value that reaches the next instruction is
-- exactly the former parent slot. No hypothesis relates its index to
-- the write index in the block: both can be EP[-3].
theorem transfer {n : Nat} (s : State H) (log : History) {v old : Value} {tail : List Value}
    (stack : s.stack = v :: tail) (has : s.locals[k]? = some old)
    {read : Value} (found : (view s.world)[n]? = some read) :
    let out := Batch.live {s with locals := s.locals.setIfInBounds k v,stack := read :: tail} log
    run (scalar p (reading view vm)) (parallel (.parent n) k) (.live s log) = out ∧
    run (scalar p (reading view vm)) (sequential (.parent n) k) (.live s log) = out :=
  transfer_of_load p view vm (q := .parent n) (k := k) rfl s log stack has found

end Site.Exec.Frames
