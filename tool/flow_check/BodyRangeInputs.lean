import BodyRanges
import BodyConsumers

/-! Find the real sequence and offset consumed by an inclusive
    slice, including a start computed by a call over the receiver. -/
namespace Site.Exec.Stack.Ranges
open Flow Flow.Machine Origin Operands

inductive Source where
  | slot (n : Nat) (data : Binding.Variable)
  | accepted (n : Nat) (calls : List Consumer.Input)
  | operation (op : Label)
  deriving DecidableEq

def describe (a : Image) (root i pc : Nat) : Label → Option Source
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ =>
    match Binding.variableAt a root i n pc with
    | some r => some (.slot n r)
    | none => (Consumer.inspect a i n pc).map (Source.accepted n)
  | l => if Binding.external l then some (.operation l) else none

structure Demand where
  pc : Nat
  receiver : Source
  start : Source
  deriving DecidableEq

-- The search is just a hint. Validate the operand count and the full
-- predecessor path, including entries that could bypass a load.
def setup (b : Body) (pc : Nat) (l : Label) : Option (List Label) :=
  if height [l] == some 1 then some []
  else (Local.before b pc).map (fun op => [op.label])

def discover (a : Image) (root i pc : Nat) (l : Label) : Option Demand := do
  let b := atIndex a i
  let extra ← setup b pc l
  let whereFrom := extra.foldl previous pc
  let r ← Local.before b whereFrom
  guard (minus a.pool && height (l :: extra) == some 1)
  guard (preceding b (fun _ => true) (extra ++ [r.label]) pc)
  let recv := previous whereFrom r.label
  return ⟨recv,← describe a root i recv r.label,← describe a root i pc l⟩

variable {H : Type} {a : Image} {host : Host H} {s t : State H} {root x i pc k : Nat}
  {l : Label} {property : Value → Prop}

def Source.Holds (a : Image) (host : Host H) (s : State H) (i : Nat)
    (property : Value → Prop) : Source → Prop
  | .slot n r => r.Holds a host s i n property
  | .accepted n calls => Consumer.Holds a host i n property calls
  | .operation op => Binding.Output a.pool (host.vm i) property op

theorem produces {src : Source} {u : State H}
    (ok : describe a root i pc l = some src)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (values : src.Holds a host s i property)
    (go : (step a.pool (host.vm i) l t).2 = .take k u) :
    ∃ v xs, u.stack = v :: xs ∧ property v := by
  unfold describe at ok
  split at ok
  · rename_i e n
    have held : Local.Has property t n := by
      split at ok
      · cases ok
        exact Binding.variable_value (by assumption) init seen calls values
      · obtain ⟨cs,cert,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact Consumer.resolved init seen calls cert values
    obtain ⟨v,read,typed⟩ := held
    simp [step,Flow.Machine.advance,localSlot,read] at go
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨v,_,rfl,typed⟩
  · split at ok
    · cases ok; exact values _ _ _ go
    · contradiction

def Integer (v : Value) := ∃ x, v = .integer x

theorem applicable {q : Demand} (ok : discover a root i pc l = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (d : Protocol a.pool (host.vm i))
    (stack : Primitives a.pool (host.vm i))
    (seq : q.receiver.Holds a host s i d.eligible) (arg : q.start.Holds a host s i Integer)
    (log : History) : Nonempty (SliceProtocol (scalar a.pool (host.vm i)) (.dynamic l) (.live t log)) := by
  simp [discover,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨extra,_,op,_,⟨constant,count⟩,prior,r,recv,u,offset,rfl⟩ := ok
  apply ranges d constant
  simp only [scalar]
  split
  · rename_i k out done
    obtain ⟨v,_,h,idx,rfl⟩ := produces (property := Integer) offset init seen calls arg done
    rw [← calls i] at prior
    obtain ⟨base,older,trace⟩ := operand (past init seen prior)
    cases older with
    | step _ earlier go _ =>
      obtain ⟨v,rest,available,valid⟩ :=
        produces (property := d.eligible) recv init earlier calls seq go
      obtain ⟨vs,_,len,shape⟩ := (Evaluation.next trace done).delta stack count
      obtain ⟨top,rfl⟩ := List.length_eq_one_iff.mp len
      simp [available,h] at shape
      exact ⟨idx,v,rest,by simp [h,shape],valid⟩
  · trivial

def scheme : Context.Scheme Demand where
  inspect _ a root i pc
    | .law _ (.slice (.dynamic l)) _ _ => discover a root i pc l
    | _ => none
  requires _ a host s i q := ∃ d : Protocol a.pool (host.vm i),
    Primitives a.pool (host.vm i) ∧ q.receiver.Holds a host s i d.eligible ∧
      q.start.Holds a host s i Integer
  sound := by
    intro H args a root i pc part q host s t x ok init seen calls req log
    split at ok
    · obtain ⟨d,stack,seq,arg⟩ := req
      exact applicable ok init seen calls d stack seq arg log
    · contradiction

end Site.Exec.Stack.Ranges
