import BodyExpression

/-! The dynamic operand of an interpolation is evaluated above
    different private values. Prove a frame rule from individual
    operations. A primitive may have effects or raise, provided it
    cannot read, retain or overwrite the hidden tail. -/
namespace Site.Exec.Stack.Hidden
open Flow Flow.Machine Operands

variable {H : Type} {p : Pool} {vm : Runtime H} {l : Label}

def save (s : State H) (xs : List Value) := {s with stack := s.stack ++ xs}
def extend (xs : List Value) : Batch H → Batch H
  | .live s log => .live (save s xs) log
  | .stop r log => .stop r log

def Alone (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ n m, Operands.effect l = some (n,m) → ∀ s log xs, n ≤ s.stack.length →
    scalar p vm l (.live (save s xs) log) = extend xs (scalar p vm l (.live s log))

def external (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s, Flow.Machine.advance p vm l s = (false,applyEffect (vm.primitive p l s))

def Independent (p : Pool) (vm : Runtime H) (l : Label) :=
  external p vm l → ∀ n m, Operands.effect l = some (n,m) → ∀ s xs, n ≤ s.stack.length →
    vm.primitive p l (save s xs) = (vm.primitive p l s).map (save · xs)

theorem primitive (op : external p vm l) (independent : Independent p vm l) :
    Alone p vm l := by
  intro n m effect s log xs depth
  have same := independent op n m effect s xs depth
  unfold external at op
  simp only [scalar,step,op,same,record]
  cases vm.primitive p l s <;> rfl

private theorem local_read {n : Nat} (op : ∀ t, Flow.Machine.advance p vm l t =
    (false,localSlot true n t)) : Alone p vm l := by
  intro _ _ _ s log xs _
  by_cases small : n < 3
  · simp [scalar,step,op,save,localSlot,record,small,extend]
  cases read : s.locals[n-3]? <;>
    simp [scalar,step,op,save,localSlot,record,small,read,extend]

private theorem literal_read {n e : Nat} : Alone p vm (word "putobject" n e) := by
  intro _ _ _ s log xs _
  have op : ∀ t, Flow.Machine.advance p vm (word "putobject" n e) t =
      match Flow.Machine.literal p n with
      | some v => (false,Action.take 0 (put t v))
      | none => (false,Action.stop .invalid) := by
    intro t
    cases h : Flow.Machine.literal p n <;> simp [Flow.Machine.advance,word,put,h]
  cases read : Flow.Machine.literal p n <;>
    simp [scalar,step,op,save,put,record,read,extend]

private theorem duplicate {e : Nat} : Alone p vm (plain "dup" e) := by
  intro n m shape s log xs depth
  change some (1,2) = some (n,m) at shape
  cases shape
  cases h : s.stack with
  | nil => simp [h] at depth
  | cons v vs =>
    have op : ∀ t : State H, Flow.Machine.advance p vm (plain "dup" e) t =
        match t.stack with
        | w :: _ => (false,Action.take 0 (put t w))
        | [] => (false,Action.stop .invalid) := by
      intro t
      cases h : t.stack <;> simp [Flow.Machine.advance,plain,put,h]
    simp [scalar,step,op,save,put,record,h,extend]

set_option maxHeartbeats 1200000 in
theorem alone (independent : Independent p vm l) : Alone p vm l := by
  intro n m shape
  rcases l with ⟨name,e,operands⟩
  have ok := shape
  simp only [Operands.effect] at ok
  split at ok
  all_goals subst_vars
  all_goals first
    | contradiction
    | exact primitive (fun _ => rfl) independent n m shape
    | exact local_read (fun _ => rfl) n m shape
    | exact literal_read n m shape
    | exact duplicate n m shape
    | intro _ _ _ _; rfl

theorem framed {ls : List Label} {size : Nat}
    (facts : Primitives p vm) (heightOk : height ls = some size)
    (kept : ∀ cmd ∈ ls, Alone p vm cmd)
    (base : State H) (log : History) (extra : List Value) :
    along p vm ls.reverse (.live (save base extra) log) =
      extend extra (along p vm ls.reverse (.live base log)) := by
  induction ls generalizing size with
  | nil => rfl
  | cons l more ih =>
    simp [height,guard,Option.bind_eq_some_iff] at heightOk
    obtain ⟨earlier,h,n,m,shape,limit,rfl⟩ := heightOk
    have law := ih h (fun x mem => kept x (List.mem_cons_of_mem _ mem))
    simp only [List.reverse_cons,along,List.foldl_append,List.foldl_nil,List.foldl_cons] at *
    rw [law]
    cases prior : more.reverse.foldl (fun t k => scalar p vm k t) (.live base log) with
    | stop => rfl
    | live s hist =>
      have done : Evaluation p vm base more s := evaluated prior
      obtain ⟨vs,_,len,stack⟩ := done.delta facts h
      exact kept l List.mem_cons_self n m shape s hist extra (by simp [stack,len];omega)

theorem expression {xs : Array Label} (facts : Primitives p vm)
    (heightOk : height xs.toList.reverse = some 1)
    (ops : ∀ l ∈ xs.toList, Independent p vm l) (base : State H) (log : History)
    (extra : List Value) :
    Site.run (scalar p vm) xs (.live (save base extra) log) =
      extend extra (Site.run (scalar p vm) xs (.live base log)) := by
  have each : ∀ l ∈ xs.toList.reverse, Alone p vm l := by
    intro l mem
    have inList := List.mem_reverse.mp mem
    exact alone (ops l inList)
  simpa [along,Site.run] using framed facts heightOk each base log extra

end Site.Exec.Stack.Hidden
