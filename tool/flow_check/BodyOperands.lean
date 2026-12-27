import BodyOrigins

/-! Prove that a computed operand does not consume its surroundings.
    Read actual previous steps, including the old instructions of
    nested edits. Successful steps may change the entire world.
    Exceptional steps do not contribute a fabricated result. -/
namespace Site.Exec.Stack.Operands
open Flow Flow.Machine Origin

variable {H : Type}

def effect (l : Label) : Option (Nat × Nat) :=
  match l.opcode,l.operands with
  | "putself",[] | "putnil",[] | "putobject_INT2FIX_0_",[] | "putobject_INT2FIX_1_",[]
  | "putobject",[.word _] | "getlocal_WC_0",[.word _] | "getlocal",[.word _,.word 0] =>
    some (0,1)
  | "dup",[] => some (1,2)
  | "getlocal_WC_1",_ | "getinstancevariable",_ | "getglobal",_ | "opt_getconstant_path",_
  | "dupstring",_ | "dupchilledstring",_ | "duparray",_ | "duphash",_
  | "objtostring",_ | "anytostring",_ | "send",_
  | "concatstrings",_ | "newarray",_ | "newhash",_ => Site.effect l
  | _,_ => none

def Delta (take give : Nat) (s t : State H) :=
  t.self = s.self ∧ take ≤ s.stack.length ∧
    ∃ vs, vs.length = give ∧ t.stack = vs ++ s.stack.drop take

-- Only the unmodelled primitive is constrained. Core loads and dup
-- below are proved directly from their word-machine implementation.
def Primitives (p : Pool) (vm : Runtime H) :=
  ∀ l take give, effect l = some (take,give) → ∀ s t,
    vm.primitive p l s = .ok t → Delta take give s t

-- Labels in reverse execution order. Start with an empty temporary
-- stack so an expression cannot borrow even one word from its caller.
def height : List Label → Option Nat
  | [] => some 0
  | l :: older => do
    let h ← height older
    let (take,give) ← effect l
    guard (take ≤ h)
    return (h-take+give)

variable {p : Pool} {vm : Runtime H} {l : Label} {k take give : Nat} {s t : State H}

private theorem external (facts : Primitives p vm)
    (shape : effect l = some (take,give))
    (go : applyEffect (vm.primitive p l s) = Action.take k t) : Delta take give s t := by
  cases he : vm.primitive p l s with
  | error e => rw [he] at go; contradiction
  | ok u =>
    rw [he] at go
    cases go
    exact facts l take give shape s _ he

private theorem push (v : Value) (s : State H) : Delta 0 1 s {s with stack := v :: s.stack} :=
  ⟨rfl,Nat.zero_le _,[v],rfl,rfl⟩

private theorem read_slot {idx : Nat} (go : localSlot true idx s = Action.take k t) :
    Delta 0 1 s t := by
  unfold localSlot at go
  split at go
  · contradiction
  split at go
  · contradiction
  cases go
  exact push _ _

set_option maxHeartbeats 1400000 in
theorem delta (facts : Primitives p vm) (shape : effect l = some (take,give))
    (go : (step p vm l s).2 = Action.take k t) : Delta take give s t := by
  obtain ⟨name,event,operands⟩ := l
  simp only [step,Flow.Machine.advance] at go
  split at go
  all_goals first
    | exact external facts shape go
    | simp [effect] at shape
  all_goals
    obtain ⟨rfl,rfl⟩ := shape
    first
    | exact read_slot go
    | cases go; exact push _ _
    | split at go
  all_goals first
    | contradiction
    | cases go; exact push _ _
    | rename_i v vs stack
      cases go
      refine ⟨rfl,by simp [stack],[v,v],rfl,?_⟩
      simp [stack]

variable {a : Image} {host : Host H} {initial : Process H} {i pc : Nat}

theorem preserved {labels suffix : List Label} {n : Nat}
    (facts : Primitives a.pool (host.vm i))
    (h : Past a host initial i (labels ++ suffix) pc s)
    (size : height labels = some n) :
    ∃ t vs, Past a host initial i suffix (labels.foldl previous pc) t ∧
      s.self = t.self ∧ vs.length = n ∧ s.stack = vs ++ t.stack := by
  induction labels generalizing n s pc with
  | nil =>
    simp [height] at size
    exact ⟨s,[],h,rfl,size,rfl⟩
  | cons l rest ih =>
    simp [height,Option.bind_eq_some_iff,guard] at size
    obtain ⟨m,older,r,w,effect,limit,rfl⟩ := size
    cases h with
    | step _ _ next before =>
      obtain ⟨base,tmp,prior,same,len,stk⟩ := ih before older
      obtain ⟨self,_,out,count,stack⟩ := delta facts effect next
      refine ⟨base,out ++ tmp.drop r,prior,self.trans same,?_,?_⟩
      · simp [count,len,Nat.add_comm]
      · simp [stack,stk,List.drop_append_of_le_length (by omega : r ≤ tmp.length)]

end Site.Exec.Stack.Operands
