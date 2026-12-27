import BodyProviders
import BodyOperands

/-! Follow one value through the VM stack and local slots. Copying a
    value across a taken branch needs a frame property only on normal
    return from the interrupt service. The service may still raise. -/
namespace Site.Exec.Stack.Lineage
open Flow Flow.Machine Local

inductive Cell where
  | slot (n : Nat)
  | stack (depth : Nat)
  deriving Hashable, DecidableEq, Repr

variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H} {k d n : Nat} {l : Label}

def Cell.get (s : State H) : Cell → Option Value
  | .slot j => s.locals[j]?
  | .stack j => s.stack[j]?

def Has (P : Value → Prop) (s : State H) (atCell : Cell) :=
  ∃ v, atCell.get s = some v ∧ P v

def fromStack (d : Nat) : Label → Option Cell
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => some (if d == 0 then .slot n else .stack (d-1))
  | ⟨"setlocal_WC_0",_,[.word (_+3)]⟩
  | ⟨"pop",_,[]⟩ => some (.stack (d+1))
  | ⟨"dup",_,[]⟩ => some (.stack (d-1))
  | ⟨"swap",_,[]⟩ => some (.stack (if d == 0 then 1 else if d == 1 then 0 else d))
  | ⟨"topn",_,[.word j]⟩ => some (.stack (if d == 0 then j else d-1))
  | ⟨"opt_reverse",_,[.word j]⟩ => some (.stack (if d < j then j-1-d else d))
  | ⟨"adjuststack",_,[.word j]⟩ => some (.stack (j+d))
  | ⟨"jump",_,[]⟩ => some (.stack d)
  | ⟨"branchif",_,[]⟩ | ⟨"branchunless",_,[]⟩ | ⟨"branchnil",_,[]⟩ => some (.stack (d+1))
  | _ => none

-- A value below the inputs of an intervening operation survives
-- unchanged when that operation returns normally. The number of
-- intervening results need not equal the number of inputs.
def underneath (l : Label) (d : Nat) : Option Cell := do
  let (take,give) ← Operands.effect l
  guard (give ≤ d)
  return .stack (take + (d-give))

def fromCell (l : Label) : Cell → Option Cell
  | .slot n =>
    if unwritten n l then some (.slot n)
    else if l = word "setlocal_WC_0" (n+3) l.event then some (.stack 0)
    else none
  | .stack d => (fromStack d l).orElse (fun _ => underneath l d)

def checked (l : Label) : Bool :=
  ["jump","branchif","branchunless","branchnil"].contains l.opcode

def Poll (vm : Runtime H) (d : Nat) :=
  ∀ s t, vm.interrupt s = .ok t → t.stack[d]? = s.stack[d]?

private theorem polled (preserve : Poll vm d) (go : applyEffect (vm.interrupt s) = .take k t) :
    t.stack[d]? = s.stack[d]? := by
  cases e : vm.interrupt s with
  | ok u => rw [e] at go; cases go; exact preserve _ _ e
  | error => rw [e] at go; contradiction

private theorem branch (args : l.opcode = "branchif" ∨ l.opcode = "branchunless" ∨ l.opcode = "branchnil")
    (empty : l.operands = []) (safe : Poll vm d) (go : (step p vm l s).2 = .take k t) :
    t.stack[d]? = s.stack[d+1]? := by
  cases st : s.stack with
  | nil => rcases args with h|h|h <;> simp [step,Flow.Machine.advance,h,empty,st] at go
  | cons v rest =>
    rcases args with h|h|h <;> simp [step,Flow.Machine.advance,h,empty,st] at go
    all_goals
      split at go
      · exact polled (s := {s with stack := rest}) safe go
      · cases go; rfl

private theorem load {u : Cell} {e : Nat}
    (eq : (if d == 0 then Cell.slot n else .stack (d-1)) = u)
    (go : (step p vm (word "getlocal_WC_0" (n+3) e) s).2 = .take k t) :
    t.stack[d]? = u.get s := by
  subst u
  simp [step,Flow.Machine.advance,word,localSlot,show ¬n+3 < 3 by omega] at go
  split at go
  · contradiction
  · rename_i v found
    obtain ⟨rfl,rfl⟩ := go
    cases d <;> simp [Cell.get,found]

private theorem dropLocal {e : Nat}
    (go : (step p vm (word "setlocal_WC_0" (n+3) e) s).2 = .take k t) :
    t.stack[d]? = s.stack[d+1]? := by
  cases eq : s.stack with
  | nil =>
    simp [step,Flow.Machine.advance,word,localSlot,eq,show ¬n+3 < 3 by omega] at go
    split at go <;> contradiction
  | cons v vs => rw [(stored eq go).1]; rfl

-- MRI reverses precisely the top n entries before a sequence of
-- local assignments. Both the untouched prefix and the reversed
-- segment can contain values used by a later branch.
theorem reverse_slot {n : Nat} (xs : List Value) (size : n ≤ xs.length) (d : Nat) :
    ((xs.take n).reverse ++ xs.drop n)[d]? = xs[if d < n then n-1-d else d]? := by
  have len : (xs.take n).length = n := by simp [Nat.min_eq_left size]
  have out : (xs.take n).reverse.length = n := by simp [len]
  split
  · rw [List.getElem?_append_left (by omega),List.getElem?_reverse (by omega),len,
      List.getElem?_take,if_pos (by omega)]
  · rw [List.getElem?_append_right (by omega),out,List.getElem?_drop,Nat.add_sub_of_le (by omega)]

set_option maxHeartbeats 1500000 in
theorem copiedStack {u : Cell} (relation : fromStack d l = some u)
    (safe : checked l → Poll vm d) (go : (step p vm l s).2 = .take k t) :
    t.stack[d]? = u.get s := by
  unfold fromStack at relation
  split at relation
  · exact load (Option.some.inj relation) go
  · cases relation; exact dropLocal go
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · rename_i val vs st
      cases go; simp only [Cell.get,st]; rfl
    · contradiction
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · rename_i val vs st
      cases go; simp only [Cell.get,st]
      cases d <;> rfl
    · contradiction
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · rename_i v w vs st
      cases go; simp only [Cell.get,st]
      rcases d with _|_|d <;> rfl
    · contradiction
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · rename_i v st
      cases go
      cases d <;> simp [Cell.get,st]
    · contradiction
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · rename_i size
      cases go; exact reverse_slot _ size d
    · contradiction
  · cases relation
    simp [step,Flow.Machine.advance] at go
    split at go
    · cases go; exact List.getElem?_drop
    · contradiction
  · cases relation; exact polled (safe rfl) go
  · cases relation; exact branch (.inl rfl) rfl (safe rfl) go
  · cases relation; exact branch (.inr (.inl rfl)) rfl (safe rfl) go
  · cases relation; exact branch (.inr (.inr rfl)) rfl (safe rfl) go
  · contradiction

theorem deeper {u : Cell} (relation : underneath l d = some u)
    (facts : Operands.Primitives p vm) (go : (step p vm l s).2 = .take k t) :
    t.stack[d]? = u.get s := by
  simp [underneath,guard,Option.bind_eq_some_iff] at relation
  obtain ⟨take,give,shape,bound,rfl⟩ := relation
  obtain ⟨_,_,values,len,eq⟩ := Operands.delta facts shape go
  rw [eq,List.getElem?_append_right (by omega),len,List.getElem?_drop]
  rfl

-- A captured local can change during a call. To propagate a
-- property across a normal return, only the implication on that
-- slot is needed. A raise is not a normal edge. Handler re-entry
-- is handled separately and remains forbidden in this slice.
def Satisfies (P : Value → Prop) (x : Option Value) := ∃ v, x = some v ∧ P v

def retain (P : Value → Prop) : SlotRelation :=
  fun raised before after => raised = false → Satisfies P before → Satisfies P after

abbrev Maintains (a : Image) (host : Host H) (i j : Nat) (P : Value → Prop) :=
  Effects a host i j (retain P)

private theorem retained {P : Value → Prop} {out : Move H}
    (same : Keeps n s out) : Tracks (retain P) n s out := by
  cases out with
  | take k t =>
    change t.locals[n]? = s.locals[n]? at same
    change false = false → Satisfies P s.locals[n]? → Satisfies P t.locals[n]?
    rw [same]
    exact fun _ h => h
  | stop r =>
    cases r <;> first | trivial | exact fun impossible => by contradiction

theorem maintained {a : Image} {host : Host H} {i j : Nat} {P : Value → Prop}
    (own : Private a host i j) : Maintains a host i j P :=
  ⟨fun _ _ h => h,fun l s => retained (own.primitive l s),fun s => retained (own.interrupt s)⟩

def Frame (a : Image) (host : Host H) (i : Nat) (l : Label) (P : Value → Prop) : Cell → Prop
  | .slot j => Maintains a host i j P
  | .stack j => (checked l → Poll (host.vm i) j) ∧
    (fromStack j l = none → Operands.Primitives a.pool (host.vm i))

theorem transported {a : Image} {host : Host H} {i : Nat} {u v : Cell} {P : Value → Prop}
    (relation : fromCell l v = some u) (frame : Frame a host i l P v)
    (go : (step a.pool (host.vm i) l s).2 = .take k t) (has : Has P s u) : Has P t v := by
  cases v with
  | stack j =>
    have eq : t.stack[j]? = u.get s := by
      cases e : fromStack j l with
      | none => exact deeper (by simpa [fromCell,e] using relation) (frame.2 e) go
      | some cell =>
        simp [fromCell,e] at relation
        subst u
        exact copiedStack e frame.1 go
    obtain ⟨w,known,holds⟩ := has
    exact ⟨w,eq.trans known,holds⟩
  | slot j =>
    simp only [fromCell] at relation
    split at relation
    · cases relation
      have same := step_tracks frame l s (by assumption)
      rw [go] at same
      exact same rfl has
    split at relation
    · rename_i eq
      cases relation
      rw [eq] at go
      obtain ⟨w,known,holds⟩ := has
      refine ⟨w,Eq.trans ?_ known,holds⟩
      change t.locals[j]? = s.stack[0]?
      cases st : s.stack with
      | nil =>
        simp [step,Flow.Machine.advance,word,localSlot,st,show ¬j+3 < 3 by omega] at go
        split at go <;> contradiction
      | cons v vs => exact (stored st go).2
    · contradiction

end Site.Exec.Stack.Lineage
