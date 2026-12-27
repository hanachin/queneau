import BodyContext
import BodyExpression

/-! A literal can determine the class of a receiver without evaluating
    application code. Preserve the receiver throughout argument setup.
    The runtime contract covers lookup and dispatch, including exceptions.
    A shared body that inspects __callee__ does not satisfy the contract. -/
namespace Site.Exec.Stack.Method
open Flow Flow.Machine Site.Methods

variable {H : Type} {args : List String} {p : Pool} {vm : Runtime H}

def Eligible (p : Pool) (created : Kind → Value → Prop) (kind : Kind) (v : Value) :=
  literalKind p v = some kind ∨ (v ≠ .nil ∧ created kind v)

structure Protocol (args : List String) (p : Pool) (vm : Runtime H) where
  created : Kind → Value → Prop
  builds : ∀ l kind s k t, creates p l = some kind → (step p vm l s).2 = .take k t →
    ∃ v rest, t.stack = v :: rest ∧ v ≠ .nil ∧ created kind v
  effects : Operands.Primitives p vm
  resolve : H → Value → IBF.Literal → Nat
  invoke : Nat → Nat → State H → Except (Result H) (State H)
  aliases : ∀ world v kind, Eligible p created kind v →
    Site.NamePairs.Respects (pairs args kind) (resolve world v)
  dispatch : ∀ q : Call, q.valid args p → ∀ s : State H, ∀ v name b, s.stack[q.argc]? = some v →
    Eligible p created q.kind v → p[q.index b]? = some name →
    vm.primitive p (q.send b) s = invoke (resolve s.world v name) q.argc s

private theorem literal {l : Label} {v : Value} (ok : constant p l = some v)
    (s : State H) (log : History) :
    scalar p vm l (.live s log) = .live {s with stack := v :: s.stack} log := by
  cases l
  simp only [constant] at ok
  split at ok <;> first | contradiction | cases Option.some.inj ok; rfl | simp [scalar,step,Flow.Machine.advance,ok,record]

def Located (d : Protocol args p vm) (kind : Kind) (n : Nat) : Batch H → Prop
  | .stop .. => True
  | .live s _ => ∃ v, s.stack[n]? = some v ∧ Eligible p d.created kind v

variable {l : Label} {kind : Kind}

theorem loaded (d : Protocol args p vm) (ok : receiver p l = some kind)
    (s : State H) (log : History) : Located d kind 0 (scalar p vm l (.live s log)) := by
  unfold receiver at ok
  split at ok
  · rename_i v h
    rw [literal h]
    exact ⟨v,rfl,.inl ok⟩
  · simp only [scalar]
    cases go : (step p vm l s).2 with
    | stop => trivial
    | take k t =>
      obtain ⟨v,vs,stk,obj⟩ := d.builds _ _ _ _ _ ok go
      exact ⟨v,by simp [stk],.inr obj⟩

theorem place {d : Protocol args p vm} {n : Nat} {start : Batch H}
    (before : Located d kind 0 start) {xs : List Label}
    (size : Operands.height xs.reverse = some n) :
    Located d kind n (along p vm xs start) := by
  cases start with
  | stop => rw [stopped]; trivial
  | live s log =>
    obtain ⟨v,found,h⟩ := before
    cases done : along p vm xs (.live s log) with
    | stop => trivial
    | live t hist =>
      have eval : Operands.Evaluation p vm s xs.reverse t := by
        apply Operands.evaluated (log := log) (hist := hist)
        rwa [List.reverse_reverse]
      obtain ⟨vs,_,len,stack⟩ := eval.delta d.effects size
      refine ⟨v,?_,h⟩
      rw [stack,← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      exact found

theorem guarded {d : Protocol args p vm} {start : Batch H} (q : Call)
    (got : Located d q.kind 0 start) : along p vm q.guards start = start := by
  unfold Call.guards
  split
  · cases start with
    | stop => rfl
    | live s log =>
      obtain ⟨v,h,elig⟩ := got
      have ne : v ≠ .nil := by
        rintro rfl
        rcases elig with h | h
        · cases h
        · exact h.1 rfl
      cases stk : s.stack with
      | nil => simp [stk] at h
      | cons x xs =>
        simp only [stk,List.getElem?_cons_zero,Option.some.injEq] at h
        subst x
        simp [along,scalar,step,Flow.Machine.advance,plain,record,branch,stk,ne]
        rw [← stk]
  · rfl

theorem delivered {q : Call} (d : Protocol args p vm) (valid : q.valid args p)
    (s : State H) (log : History) :
    Located d q.kind q.argc (Site.run (scalar p vm) q.labels (.live s log)) := by
  simp only [Call.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have got := loaded d valid.1.2 s log
  have status : Located d q.kind 0 (along p vm q.guards (scalar p vm q.load (.live s log))) := by
    rw [guarded q got]
    exact got
  have h := place status valid.2
  simpa [Site.run,Call.labels,along,List.foldl_append] using h

private def finish (log : History) (input : Except (Result H) (State H)) :=
  match applyEffect input with
  | .take _ s => Batch.live s log
  | .stop e => Batch.stop e log

theorem applicable {q : Call} (d : Protocol args p vm) (valid : q.valid args p)
    (s : State H) (log : History) :
    Nonempty (AliasProtocol (scalar p vm) (.method q)
      (Site.run (scalar p vm) q.labels (.live s log))) := by
  have got := delivered d valid s log
  cases eq : Site.run (scalar p vm) q.labels (.live s log) with
  | stop v history =>
    exact ⟨⟨fun _ => 0,fun _ _ => .stop v history,rfl,fun _ => rfl⟩⟩
  | live state history =>
    rw [eq] at got
    obtain ⟨v,stack,elig⟩ := got
    have declared := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp valid).1).1).2
    obtain ⟨x,y,first,second,_,conn⟩ := Methods.path declared
    let name := fun b : Bool => if b then y else x
    let lookup := fun b => d.resolve state.world v (name b)
    have same : d.resolve state.world v x = d.resolve state.world v y :=
      Site.NamePairs.forced (d.aliases state.world v q.kind elig) (Site.NamePairs.exact_iff.mpr conn)
    refine ⟨⟨lookup,fun target _ => finish history (d.invoke target q.argc state),same,?_⟩⟩
    intro b
    have dispatch := d.dispatch q valid state v (name b) b stack elig (by cases b; exact first; exact second)
    change finish history (vm.primitive p (q.send b) state) = finish history (d.invoke (lookup b) q.argc state)
    rw [dispatch]

end Site.Exec.Stack.Method
