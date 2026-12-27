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

set_option maxHeartbeats 1200000 in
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

def Frame (a : Image) (host : Host H) (i : Nat) (l : Label) : Cell → Prop
  | .slot j => Private a host i j
  | .stack j => (checked l → Poll (host.vm i) j) ∧
    (fromStack j l = none → Operands.Primitives a.pool (host.vm i))

theorem copied {a : Image} {host : Host H} {i : Nat} {u v : Cell}
    (relation : fromCell l v = some u) (frame : Frame a host i l v)
    (go : (step a.pool (host.vm i) l s).2 = .take k t) :
    v.get t = u.get s := by
  cases v with
  | stack j =>
    cases e : fromStack j l with
    | none => exact deeper (by simpa [fromCell,e] using relation) (frame.2 e) go
    | some cell =>
      simp [fromCell,e] at relation
      subst u
      exact copiedStack e frame.1 go
  | slot j =>
    simp only [fromCell] at relation
    split at relation
    · cases relation
      have same := step_keeps frame l s (by assumption)
      rw [go] at same
      exact same
    split at relation
    · rename_i eq
      cases relation
      rw [eq] at go
      change t.locals[j]? = s.stack[0]?
      cases st : s.stack with
      | nil =>
        simp [step,Flow.Machine.advance,word,localSlot,st,show ¬j+3 < 3 by omega] at go
        split at go <;> contradiction
      | cons v vs => exact (stored st go).2
    · contradiction

end Site.Exec.Stack.Lineage
