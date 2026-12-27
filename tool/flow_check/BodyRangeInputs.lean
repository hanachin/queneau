import BodyRanges

/-! Identify both arguments of a slice from the original ISeq.
    Dynamic offsets may run a nested expression. Frozen ranges must
    have matching starts in the two actual literal pool entries. -/
namespace Site.Exec.Stack.Ranges
open Flow Flow.Machine Origin Operands

inductive Demand where
  | dynamic (receiver : Prepared.Receiver) (start : Prepared.Source)
  | literal (receiver : Prepared.Receiver) (start : Int)
  deriving DecidableEq

def discover (a : Image) (root i pc : Nat) (l : Label) : Option Demand := do
  let (n,_) ← Operands.effect l
  let q ← Prepared.find a root i pc n
  guard (minus a.pool && height (l :: q.earlier) == some 1)
  return .dynamic q (← Prepared.describe a root i pc l)

def constant (a : Image) (root i pc id : Nat) : Option Demand := do
  let q ← Prepared.find a root i pc 0
  guard (q.earlier.isEmpty)
  return .literal q (← fixed a.pool id)

variable {H : Type} {a : Image} {host : Host H} {s t : State H} {root x i pc : Nat}
  {l : Label}

def Integer (v : Value) := ∃ x, v = .integer x

def Demand.Holds (a : Image) (host : Host H) (s : State H) (x i : Nat) : Demand → Prop
  | .dynamic r start => ∃ d : Protocol a.pool (host.vm i),
    Primitives a.pool (host.vm i) ∧ r.source.Holds a host s x i d.eligible ∧
      start.Holds a host s x i Integer
  | .literal r _ => ∃ d : LiteralIndex a.pool (host.vm i), r.source.Holds a host s x i d.eligible

theorem applicable {q : Demand} (ok : discover a root i pc l = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (req : q.Holds a host s x i)
    (log : History) : Nonempty (SliceProtocol (scalar a.pool (host.vm i)) (.dynamic l) (.live t log)) := by
  simp [discover,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,r,recv,⟨stop,count⟩,u,offset,rfl⟩ := ok
  obtain ⟨d,stack,seq,arg⟩ := req
  apply ranges d stop
  simp only [scalar]
  split
  · rename_i k out done
    obtain ⟨_,_,h,idx,rfl⟩ := Prepared.produces (property := Integer) offset init seen calls arg done
    obtain ⟨base,v,rest,trace,available,valid⟩ :=
      Prepared.available (property := d.eligible) recv init seen calls seq
    obtain ⟨vs,_,len,shape⟩ := (Evaluation.next trace done).delta stack count
    obtain ⟨top,rfl⟩ := List.length_eq_one_iff.mp len
    simp [available,h] at shape
    exact ⟨idx,v,rest,by simp [h,shape],valid⟩
  · trivial

theorem literal {q : Demand} {id e : Nat} (ok : constant a root i pc id = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (req : q.Holds a host s x i)
    (log : History) : Nonempty (SliceProtocol (scalar a.pool (host.vm i)) (.literal id e) (.live t log)) := by
  simp [constant,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨r,recv,empty,y,offset,rfl⟩ := ok
  obtain ⟨d,seq⟩ := req
  obtain ⟨base,v,rest,trace,shape,valid⟩ :=
    Prepared.available (property := d.eligible) recv init seen calls seq
  rw [empty] at trace
  cases trace
  have same : t = put {t with stack := rest} v := by
    change t = {t with stack := v :: rest}
    rw [← shape]
  rw [same]
  exact frozen_ranges d offset _ _ valid log

def scheme : Context.Scheme Demand where
  inspect _ a root i pc
    | .law _ (.slice (.dynamic l)) _ _ => discover a root i pc l
    | .law _ (.slice (.literal id _)) _ _ => constant a root i pc id
    | _ => none
  requires _ a host s x i q := q.Holds a host s x i
  sound := by
    intro H args a root i pc part q host s t x ok init seen calls req log
    split at ok
    · exact applicable ok init seen calls req log
    · exact literal ok init seen calls req log
    · contradiction

end Site.Exec.Stack.Ranges
