import BodySources

/-! Frame conditions for a single local slot. These permit arbitrary
    effects on the world, other locals and the operand stack. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

variable {H : Type}

def unwritten (slot : Nat) (l : Label) : Bool :=
  match l.opcode,l.operands with
  | "setlocal_WC_0",[.word i] | "setlocal",[.word i,.word 0] => i != slot+3
  | _,_ => true

-- The same instruction proof serves two clients. One needs an
-- unchanged local even when a primitive raises. The other needs only
-- a property of the slot on normal return.
abbrev SlotRelation := Bool → Option Value → Option Value → Prop

def Tracks (R : SlotRelation) (n : Nat) (s : State H) : Move H → Prop
  | .take _ t => R false s.locals[n]? t.locals[n]?
  | .stop (.raised _ t) => R true s.locals[n]? t.locals[n]?
  | _ => True

def slotEq : SlotRelation := fun _ x y => y = x

abbrev Keeps := @Tracks H slotEq

structure Effects (a : Image) (host : Host H) (i n : Nat) (R : SlotRelation) : Prop where
  refl : ∀ v, R false v v
  primitive : ∀ l s, Tracks R n s (applyEffect ((host.vm i).primitive a.pool l s))
  interrupt : ∀ s, Tracks R n s (applyEffect ((host.vm i).interrupt s))

-- A host may inspect other locals and raise or deliver interrupts.
-- Changing this slot via a binding or captured environment is excluded.
structure Private (a : Image) (host : Host H) (i n : Nat) : Prop where
  primitive : ∀ l s, Keeps n s (applyEffect ((host.vm i).primitive a.pool l s))
  interrupt : ∀ s, Keeps n s (applyEffect ((host.vm i).interrupt s))
  pop : ∀ v s w t, host.pop i v s = .error (w,t) → t.locals[n]? = s.locals[n]?
  restore : ∀ j v s t, (host.restore i j v s t).1[n]? = s.locals[n]?

variable {a : Image} {host : Host H} {i n : Nat} {s : State H}

variable {R : SlotRelation}

private theorem local_tracks (refl : ∀ v, R false v v) {idx : Nat} (s : State H) (get : Bool)
    (ok : get = true ∨ idx ≠ n+3) : Tracks R n s (localSlot get idx s) := by
  simp only [localSlot]
  split
  · trivial
  rename_i big
  split
  · trivial
  split
  · exact refl _
  rename_i no
  split
  · trivial
  have ne : idx-3 ≠ n := by
    have := ok.resolve_left no
    omega
  change R false _ ((s.locals.setIfInBounds (idx-3) _)[n]?)
  rw [Array.getElem?_setIfInBounds_ne ne]
  exact refl _

private theorem checkpoint (effects : Effects a host i n R) (s : State H) (xs : List Value) :
    Tracks R n s (applyEffect ((host.vm i).interrupt {s with stack := xs})) := by
  have h := effects.interrupt {s with stack := xs}
  generalize applyEffect _ = v at *
  cases v with
  | take => exact h
  | stop r => cases r <;> exact h

set_option maxHeartbeats 1800000 in
theorem step_tracks (effects : Effects a host i n R) (l : Label) (s : State H)
    (ok : unwritten n l) : Tracks R n s (step a.pool (host.vm i) l s).2 := by
  obtain ⟨op,event,xs⟩ := l
  simp only [step,Flow.Machine.advance]
  split
  all_goals
    first
    | exact effects.primitive _ s
    | exact effects.interrupt s
    | exact local_tracks effects.refl s true (.inl rfl)
    | apply local_tracks effects.refl s false; right; simpa [unwritten] using ok
    | exact effects.refl _
    | skip
  all_goals
    repeat' first
      | exact effects.primitive _ s
      | exact effects.interrupt s
      | exact checkpoint effects s _
      | exact effects.refl _
      | trivial
      | split
  rename_i err
  have h := checkpoint effects s []
  rw [err] at h
  exact h

theorem step_keeps (privacy : Private a host i n) (l : Label) (s : State H)
    (ok : unwritten n l) : Keeps n s (step a.pool (host.vm i) l s).2 :=
  step_tracks (R := slotEq) ⟨fun _ => rfl,privacy.primitive,privacy.interrupt⟩ l s ok

-- Slot of a leading positional parameter in an initialized frame.
-- Blocks here refer to the formal *after* argument destructuring.
-- Optional parameters are excluded even if often supplied.
def ordinal (sig : Array Nat × Nat) (n : Nat) : Option Nat := do
  let (fields,slots) := sig
  let [kind,_,size,lead,_,_,_] := fields.toList | none
  guard ((kind == 1 || kind == 2) && lead ≤ size && size ≤ slots && n < slots && slots-1-n < lead)
  return slots-1-n

theorem bind_slot {sig : Array Nat × Nat} {xs : List Value} {arg pos : Nat} {locals : Array Value}
    (formal : ordinal sig n = some arg) (made : bindPositional sig xs = some (pos,locals)) :
    locals[n]? = xs[arg]? := by
  obtain ⟨fields,slots⟩ := sig
  simp only [ordinal,bindPositional] at formal made
  split at made
  · rename_i flags size lead opt block data
    rw [data] at formal
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at formal made
    obtain ⟨⟨_,_,less,lt⟩,rfl⟩ := formal
    obtain ⟨_,⟨_,_,le,hi⟩,_,rfl⟩ := made
    rw [List.getElem?_toArray,List.getElem?_reverse (by simp; omega)]
    simp only [List.length_append,List.length_replicate]
    have eq : xs.length + (slots - xs.length) = slots := by omega
    rw [eq,List.getElem?_append_left (by omega)]
  · contradiction

theorem rest_slot {sig : Array Nat × Nat} {xs : List Value} {arg pos : Nat} {locals : Array Value}
    {d : Router H} {w u : H} (formal : ordinal sig n = some arg)
    (made : bindRest d sig xs w = some (pos,locals,u)) : locals[n]? = xs[arg]? := by
  obtain ⟨fields,slots⟩ := sig
  simp only [ordinal,bindRest] at formal made
  split at made
  · rename_i flags size lead opt block data
    rw [data] at formal
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at formal made
    obtain ⟨⟨_,_,less,lt⟩,rfl⟩ := formal
    obtain ⟨_,⟨sz,cap,le⟩,id,world,_,_,rfl,_⟩ := made
    rw [List.getElem?_toArray,List.getElem?_reverse (by simp; omega)]
    simp only [List.length_append,List.length_take,List.length_replicate,List.length_cons]
    have eq : min (lead+opt) xs.length + (lead+opt-xs.length + (slots-size+1)) = slots := by omega
    rw [eq,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
  · contradiction

theorem method_slot {sig : Array Nat × Nat} {xs : List Value} {arg pos : Nat} {locals : Array Value}
    {d : Router H} {w u : H} (formal : ordinal sig n = some arg)
    (made : bindMethod d sig xs w = some (pos,locals,u)) : locals[n]? = xs[arg]? := by
  unfold bindMethod at made
  split at made
  · rename_i ord ls bound
    cases made
    exact bind_slot formal bound
  · exact rest_slot formal made

end Site.Exec.Stack.Local
