import BodyOperands

/-! Summarize a shared expression on the original stack. Any early
    exit is retained, including its exact world and interrupt history.
    Facts about the producer apply only to successful evaluations. -/
namespace Site.Exec.Stack.Operands
open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H} {log hist : History}

/-- Terminate a word sequence by its last instruction. This makes the
    stack effect certificate and the source of a result share one view. -/
inductive Evaluation (p : Pool) (vm : Runtime H) (s : State H) :
    List Label → State H → Prop where
  | empty : Evaluation p vm s [] s
  | next {l : Label} {more : List Label} {u t : State H} {k : Nat} :
      Evaluation p vm s more u → (step p vm l u).2 = .take k t →
      Evaluation p vm s (l :: more) t

theorem evaluated {ls : List Label}
    (out : along p vm ls.reverse (.live s log) = .live t hist) :
    Evaluation p vm s ls t := by
  induction ls generalizing t hist with
  | nil => cases out; exact .empty
  | cons l more ih =>
    simp only [along,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at out
    change scalar p vm l (along p vm more.reverse (.live s log)) = .live t hist at out
    cases x : along p vm more.reverse (.live s log) with
    | stop => rw [x] at out; contradiction
    | live u now =>
      rw [x] at out
      simp only [scalar] at out
      split at out
      · cases out; exact .next (ih x) (by assumption)
      · contradiction

theorem Evaluation.delta {ls : List Label} {n : Nat} (trace : Evaluation p vm s ls t)
    (facts : Primitives p vm) (size : height ls = some n) :
    ∃ vs, t.self = s.self ∧ vs.length = n ∧ t.stack = vs ++ s.stack := by
  induction trace generalizing n with
  | empty =>
    simp [height] at size
    exact ⟨[],rfl,size,rfl⟩
  | next before next ih =>
    simp [height,Option.bind_eq_some_iff,guard] at size
    obtain ⟨m,older,r,w,shape,limit,rfl⟩ := size
    obtain ⟨tmp,same,len,stk⟩ := ih older
    obtain ⟨self,_,out,count,stack⟩ := Operands.delta facts shape next
    refine ⟨out ++ tmp.drop r,self.trans same,?_,?_⟩
    · simp [count,len,Nat.add_comm]
    · simp [stack,stk,List.drop_append_of_le_length (by omega : r ≤ tmp.length)]

theorem result {ls : Array Label}
    (out : Site.run (scalar p vm) ls (.live s log) = .live t hist)
    (facts : Primitives p vm) (size : height ls.toList.reverse = some 1) :
    Evaluation p vm s ls.toList.reverse t ∧ ∃ v, t.stack = v :: s.stack := by
  have done : Evaluation p vm s ls.toList.reverse t := by
    apply evaluated (log := log) (hist := hist)
    rw [List.reverse_reverse]
    simpa [Site.run,along] using out
  obtain ⟨vs,_,len,stack⟩ := done.delta facts size
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
  exact ⟨done,v,stack⟩

-- The value type is allowed to depend on the world after evaluation.
-- No premise is required about errors, non-returning calls or effects.
def Produces (p : Pool) (vm : Runtime H) (l : Label) (property : H → Value → Prop) :=
  ∀ u k t, (step p vm l u).2 = .take k t →
    ∀ v xs, t.stack = v :: xs → property t.world v

theorem operation {property : H → Value → Prop} {l : Label} {ls : List Label}
    {v : Value} {xs : List Value}
    (done : Evaluation p vm s (l :: ls) t) (stack : t.stack = v :: xs)
    (typed : Produces p vm l property) : property t.world v := by
  cases done with
  | next _ success => exact typed _ _ _ success v xs stack

theorem localValue {property : Value → Prop} {index event : Nat} {v : Value} {xs : List Value}
    (done : Evaluation p vm s [word "getlocal_WC_0" (index+3) event] t)
    (stack : t.stack = v :: xs) (typed : ∃ z, s.locals[index]? = some z ∧ property z) :
    property v := by
  obtain ⟨z,read,ok⟩ := typed
  cases done with
  | next prior success =>
    cases prior
    change localSlot true (index+3) s = _ at success
    simp [localSlot,read] at success
    rcases success with ⟨_,rfl⟩
    exact (List.cons.inj stack).1 ▸ ok

open Origin
variable {a : Image} {host : Host H} {i pc : Nat}

theorem operand {ls suffix : List Label} {initial : Process H}
    (earlier : Past a host initial i (ls ++ suffix) pc t) :
    ∃ u, Past a host initial i suffix (ls.foldl previous pc) u ∧
      Evaluation a.pool (host.vm i) u ls t := by
  induction ls generalizing pc t with
  | nil => exact ⟨t,earlier,.empty⟩
  | cons head rest ih =>
    cases earlier with
    | step _ _ go prior =>
      obtain ⟨before,older,progress⟩ := ih prior
      exact ⟨before,older,.next progress go⟩

end Site.Exec.Stack.Operands
