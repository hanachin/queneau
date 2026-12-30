import GuardedSlots

/-! Exercise the continuation condition on particular post-call states.
    A bound applies only to the test evaluator. Exhaustion gives no
    answer. The proof of preservation uses the unbounded relation. -/
namespace GuardedNumbers.Slots
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Local

variable {H : Type} {a : Image} {host : Host H} {i n pc x : Nat}
  {marks : Region} {s : State H}

def next? (a : Image) (host : Host H) (i n : Nat) (marks : Region)
    (x : Nat) (s : State H) : Option (Nat × State H) := do
  let op ← fetch (atIndex a i) x
  guard (host.router.allow a.pool i op.label && unwritten n op.label)
  let .take k v := (step a.pool (host.vm i) op.label s).2 | none
  guard (marks.contains (target op k))
  return (target op k,v)

theorem later (neq : x ≠ pc) :
    Leads a host i n pc marks x s ↔
      ∃ y t, next? a host i n marks x s = some (y,t) ∧ Leads a host i n pc marks y t := by
  constructor
  · intro path
    cases path with
    | here => contradiction
    | next fetch allow safe step live rest =>
      simp at live
      exact ⟨_,_,by simp [next?,guard,fetch,allow,safe,step,live],rest⟩
  · rintro ⟨y,t,checked,path⟩
    simp [next?,guard,Option.bind_eq_some_iff] at checked
    obtain ⟨op,get,⟨allowed,safe⟩,ok⟩ := checked
    split at ok
    · rename_i k u step
      split at ok
      · rename_i live
        simp at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .next get allowed safe step (by simpa using live) path
      · contradiction
    · contradiction

-- none is an inconclusive run. A completed run gives either a
-- state at the read or an exit from the checked region.
def follows? (a : Image) (host : Host H) (i n pc : Nat) (marks : Region) :
    Nat → Nat → State H → Option (Option (State H))
  | 0,_,_ => none
  | fuel+1,x,s =>
    if x = pc then some (some s) else
      match next? a host i n marks x s with
      | none => some none
      | some (y,t) => follows? a host i n pc marks fuel y t

theorem follows {fuel : Nat} {answer : Option (State H)}
    (ok : follows? a host i n pc marks fuel x s = some answer) :
    Leads a host i n pc marks x s ↔ answer.isSome = true := by
  induction fuel generalizing x s with
  | zero => contradiction
  | succ fuel ih =>
    rw [follows?] at ok
    split at ok
    · subst x
      cases ok
      exact iff_of_true .here rfl
    · rename_i different
      rw [later different]
      split at ok
      · rename_i empty
        cases ok
        simp [empty]
      · rename_i _ y t found
        rw [← ih ok]
        exact ⟨by rintro ⟨_,_,eq,hit⟩; rw [found] at eq; cases eq; exact hit,
          fun hit => ⟨_,_,found,hit⟩⟩

def feeds? (a : Image) (host : Host H) (i n pc : Nat) (op : Op)
    (fuel : Nat) (u : State H) : Option (Option (State H)) :=
  let marks := data (atIndex a i) n pc
  match store? a host i op (trail (atIndex a i) op.pc) u with
  | none => some none
  | some (y,t) =>
    if marks.contains y then follows? a host i n pc marks fuel y t else some none

theorem feeds {fuel : Nat} {op : Op} {answer : Option (State H)}
    (ok : feeds? a host i n pc op fuel s = some answer) :
    Feeds a host i n pc op s ↔ answer.isSome = true := by
  simp only [feeds?] at ok
  split at ok
  · rename_i failed
    cases ok
    simp [Feeds,failed]
  · rename_i _ y t stored
    split at ok
    · rename_i hit
      rw [← follows ok]
      constructor
      · rintro ⟨_,_,found,_,path⟩
        rw [stored] at found
        cases found
        exact path
      · exact fun path => ⟨y,t,stored,hit,path⟩
    · rename_i missed
      cases ok
      refine iff_of_false ?_ (by simp)
      rintro ⟨_,_,found,hit,_⟩
      rw [stored] at found
      cases found
      exact missed hit

-- At a step on both slices, a normal return which actually leads to
-- the read must retain a number. The identity of that number is free.
theorem retained {initial : Process H} {domain : Nat → Prop} {op : Op} {v : State H}
    (keep : Stable a host initial i n pc domain)
    (src : op ∈ requests (atIndex a i) n (data (atIndex a i) n pc))
    (guarded : op ∈ requests (atIndex a i) n (test (atIndex a i) n pc))
    (seen : Origin.At a host initial i op.pc s) (old : Source.Slot domain s n)
    (go : (step a.pool (host.vm i) op.label s).2 = .take 0 v)
    (path : Leads a host i n pc (data (atIndex a i) n pc) (target op 0) v)
    (check : Leads a host i n pc (test (atIndex a i) n pc) (target op 0) v) :
    Source.Slot domain v n := by
  obtain ⟨z,read,num⟩ := old
  have truth : TrueValue z := by
    cases z <;> simp_all only [TrueValue,Value.truth,Source.IsNumber]
  obtain ⟨z',x,cond⟩ := keep.1 op src s seen ⟨z,read,fun _ => num⟩ v go path
  obtain ⟨w,y,yes⟩ := keep.2 op guarded s seen ⟨z,read,truth⟩ v go check
  rw [x] at y
  exact ⟨z',x,cond ((Option.some.inj y).symm ▸ yes)⟩

-- Conversely, a returned number meets both tests, including when
-- the original and replacement numbers differ.
theorem replaced {domain : Nat → Prop}
    (num : Source.Slot domain s n) :
    Has (Local.Contract domain true) s n ∧ Has TrueValue s n := by
  obtain ⟨z,read,fact⟩ := num
  refine ⟨⟨z,read,fun _ => fact⟩,z,read,?_⟩
  cases z <;> simp_all only [TrueValue,Value.truth,Source.IsNumber]

#print axioms retained
#print axioms replaced
#print axioms later
#print axioms follows
#print axioms feeds

end GuardedNumbers.Slots
