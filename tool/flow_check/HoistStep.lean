import HoistCheck
import BodyHidden

/-! A common step over distinct suspended operands. Core instructions
    preserve the suspended read by construction. Only primitives rely
    on the named stability declaration. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack

variable {H : Type} {p : Pool} {vm : Runtime H} {source : Source} {w : Value}
  {s t : State H} {l r : Label} {k n m : Nat} {log : History}

theorem Source.Has.stack (ok : source.Has p vm s w) (xs : List Value) :
    source.Has p vm {s with stack := xs} w := by
  cases source <;> exact ok

theorem Source.Has.read (ok : source.Has p vm s w) (e : Nat) (log : History) :
    along p vm (source.code e) (.live s log) = .live (put s w) log := by
  cases source with
  | receiver =>
    change w = s.self at ok
    subst w
    rfl
  | slot j =>
    change s.locals[j]? = some w at ok
    simp [Source.code,along,scalar,step,Machine.advance,localSlot,word,record,put,ok,show ¬ j+3 < 3 by omega]
  | getter | field => exact ok e s.stack log

private theorem slot_kept {idx : Nat} (start : source.Has p vm s w)
    (go : localSlot true idx s = Action.take k t) : source.Has p vm t w := by
  unfold localSlot at go
  split at go
  · contradiction
  split at go
  · contradiction
  cases go
  exact start.stack _

private theorem dup_kept {e : Nat} (start : source.Has p vm s w)
    (go : (step p vm (plain "dup" e) s).2 = Action.take k t) : source.Has p vm t w := by
  cases st : s.stack <;> simp [step,Machine.advance,plain,st] at go
  obtain ⟨rfl,rfl⟩ := go
  exact start.stack _

private theorem primitive (same : source.Preserved p vm l)
    (external : Hidden.external p vm l) (start : source.Has p vm s w)
    (go : (step p vm l s).2 = Action.take k t) : source.Has p vm t w := by
  rw [step,external] at go
  cases h : vm.primitive p l s with
  | error => rw [h] at go; contradiction
  | ok u =>
    rw [h] at go
    cases go
    exact same external s _ w h start

set_option maxHeartbeats 1300000 in
private theorem kept (same : source.Preserved p vm l)
    (form : Operands.effect l = some (n,m)) (start : source.Has p vm s w)
    (go : (step p vm l s).2 = Action.take k t) : source.Has p vm t w := by
  obtain ⟨name,e,ops⟩ := l
  have shape := form
  simp only [Operands.effect] at shape
  split at shape
  all_goals subst_vars
  all_goals first
    | contradiction
    | exact primitive same (fun _ => rfl) start go
    | exact slot_kept start go
    | exact dup_kept start go
    | cases go; exact start.stack _
    | simp only [step,Machine.advance] at go; split at go
  all_goals first | contradiction | cases go; exact start.stack _

-- A shared instruction does not gain access to the saved operand
-- even on a path that raises and never reaches the corresponding read.
def Framed (p : Pool) (vm : Runtime H) (source : Source) (w : Value) (s : State H)
    (log : History) (l : Label) (k : Nat) :=
  (∀ tail, scalar p vm l (.live (Hidden.save s tail) log) =
    Hidden.extend tail (scalar p vm l (.live s log))) ∧
  (∀ t hist, scalar p vm l (.live s log) = .live t hist →
    t.stack.length = k ∧ source.Has p vm t w)

private theorem regular (facts : Operands.Primitives p vm)
    (alone : Hidden.Independent p vm l) (same : source.Preserved p vm l)
    (start : source.Has p vm s w) (form : Operands.effect l = some (n,m))
    (bound : n ≤ s.stack.length) (size : s.stack.length-n+m = k) :
    Framed p vm source w s log l k := by
  refine ⟨fun tail => Hidden.alone alone n m form s log tail bound,?_⟩
  intro t hist next
  simp only [scalar] at next
  split at next
  · rename_i j u done
    cases next
    obtain ⟨_,_,xs,len,eq⟩ := Operands.delta facts form done
    exact ⟨by simp [eq,len];omega,kept same form start done⟩
  · contradiction

private theorem copy {i e : Nat} (start : source.Has p vm s w) (bound : i < s.stack.length) :
    Framed p vm source w s log (word "topn" i e) (s.stack.length+1) := by
  have found := List.getElem?_eq_getElem bound
  constructor
  · intro tail
    simp [scalar,step,Machine.advance,word,Hidden.save,Hidden.extend,record,
      List.getElem?_append_left bound,found]
  · intro u hist go
    simp [scalar,step,Machine.advance,word,record,found] at go
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨rfl,start.stack _⟩

private theorem drop {e : Nat} (start : source.Has p vm s w) (bound : 0 < s.stack.length) :
    Framed p vm source w s log (plain "pop" e) (s.stack.length-1) := by
  cases h : s.stack with
  | nil => simp [h] at bound
  | cons v vs =>
    constructor
    · intro tail
      simp [scalar,step,Machine.advance,plain,Hidden.save,Hidden.extend,record,h]
    · intro u hist go
      simp [scalar,step,Machine.advance,plain,record,h] at go
      obtain ⟨rfl,rfl⟩ := go
      exact ⟨rfl,start.stack _⟩

theorem framed (facts : Operands.Primitives p vm)
    (alone : Hidden.Independent p vm l) (same : source.Preserved p vm l)
    (start : source.Has p vm s w) (shape : height l s.stack.length = some k) :
    Framed p vm source w s log l k := by
  unfold height at shape
  split at shape
  · simp [guard,Option.bind_eq_some_iff] at shape
    obtain ⟨h,rfl⟩ := shape
    exact copy start h
  · simp [guard,Option.bind_eq_some_iff] at shape
    obtain ⟨h,rfl⟩ := shape
    exact drop start (List.length_pos_iff.mpr h)
  · simp [guard,Option.bind_eq_some_iff] at shape
    obtain ⟨n,m,h,size,rfl⟩ := shape
    exact regular facts alone same start h size rfl

theorem paired (ok : twin l r) :
    scalar p vm r (.live s log) = scalar p vm l (.live s log) := by
  simp only [twin,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | ⟨eq,yes⟩
  · rfl
  rw [← eq]
  split at yes <;> first | contradiction | rfl

end Site.Exec.Hoist
