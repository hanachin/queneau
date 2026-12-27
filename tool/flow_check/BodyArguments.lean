import BodyCaptured

/-! Type the actual operands before a routed call. Bits describe only
    a top prefix of the operand stack. An unknown value occupies one
    slot, never counts as a number, and can still be passed as an
    unrelated argument or variadic tail. -/
namespace Site.Exec.Stack.Arguments
open Flow Flow.Machine Origin Source Arithmetic

abbrev Bits := List Bool
abbrev Operator := Label → Option Bool

inductive Shape : Bits → List Value → Prop where
  | nil {rest} : Shape [] rest
  | cons {tag tags v vs} : (tag = true → IsNumber integers v) → Shape tags vs →
      Shape (tag :: tags) (v :: vs)

theorem at_bit {tags : Bits} {vs : List Value} {k : Nat}
    (fact : Shape tags vs) (yes : tags[k]? = some true) :
    ∃ v, vs[k]? = some v ∧ IsNumber integers v := by
  induction fact generalizing k with
  | nil => simp at yes
  | cons head _ ih =>
    cases k with
    | zero =>
      simp at yes
      exact ⟨_,rfl,head yes⟩
    | succ => exact ih yes

-- Only a successful binary operation on two known integers can
-- contribute a result. The runtime gives a single-instruction law
-- about its stack effect; it need not return or be side-effect free.
def Operators {H : Type} (a : Image) (host : Host H) (kind : Operator) :=
  ∀ i l flag, kind l = some flag → ∀ x y (base : State H) k t,
    (step a.pool (host.vm i) l (put (put base (.integer x)) (.integer y))).2 = .take k t →
    ∃ v, t.stack = v :: base.stack ∧ (flag = true → IsNumber integers v)

def transfer (kind : Operator) (ns : List Nat) (l : Label) (tags : Bits) : Option Bits :=
  match l with
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => some (ns.contains n :: tags)
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ | ⟨"putobject_INT2FIX_1_",_,[]⟩ => some (true :: tags)
  | ⟨"putself",_,[]⟩ | ⟨"putnil",_,[]⟩ => some (false :: tags)
  | _ => do
    let flag ← kind l
    let true :: true :: rest := tags | none
    return flag :: rest

-- Labels are ordered from latest to earliest as in Origin.Past.
def analyze (kind : Operator) (ns : List Nat) : List Label → Option Bits
  | [] => some []
  | l :: more => do
    guard (ns.all fun n => Local.unwritten n l)
    transfer kind ns l (← analyze kind ns more)

variable {H : Type} {a : Image} {host : Host H} {initial : Process H} {parent : Fields.Parent H}
  {ns : List Nat} {kind : Operator} {l : Label} {i pc k : Nat} {s t : State H} {bits out : Bits}

private theorem number {v : Value} (yes : IsNumber integers v) : ∃ n, v = .integer n := by
  cases v <;> first | contradiction | exact ⟨_,rfl⟩

private theorem binary {tag : Bool} (arithmetic : Operators a host kind)
    (fact : kind l = some tag) (shape : Shape (true :: true :: bits) s.stack)
    (go : (step a.pool (host.vm i) l s).2 = .take k t) : Shape (tag :: bits) t.stack := by
  obtain ⟨stack,ls,self,w⟩ := s
  cases shape with
  | cons top tail =>
    cases tail with
    | cons second rest =>
      obtain ⟨y,rfl⟩ := number (top rfl)
      obtain ⟨x,rfl⟩ := number (second rfl)
      obtain ⟨v,h,known⟩ := arithmetic i l tag fact x y ⟨_,ls,self,w⟩ k t go
      rw [h]
      exact .cons known rest

private theorem advance (arithmetic : Operators a host kind)
    (typed : Formals.Integers s ns) (shape : Shape bits s.stack)
    (ok : transfer kind ns l bits = some out)
    (go : (step a.pool (host.vm i) l s).2 = .take k t) : Shape out t.stack := by
  unfold transfer at ok
  split at ok
  · cases ok
    rename_i n _
    simp [step,Flow.Machine.advance,localSlot] at go
    split at go
    · contradiction
    split at go
    · contradiction
    rename_i v found
    obtain ⟨rfl,rfl⟩ := go
    refine .cons ?_ shape
    intro flag
    obtain ⟨x,h,num⟩ := typed _ (List.contains_iff_mem.mp flag)
    rw [h] at found
    exact (Option.some.inj found) ▸ num
  · cases ok
    simp [step,Flow.Machine.advance] at go
    obtain ⟨rfl,rfl⟩ := go
    exact .cons (fun _ => trivial) shape
  · cases ok
    simp [step,Flow.Machine.advance] at go
    obtain ⟨rfl,rfl⟩ := go
    exact .cons (fun _ => trivial) shape
  · cases ok
    simp [step,Flow.Machine.advance] at go
    obtain ⟨rfl,rfl⟩ := go
    exact .cons (by simp) shape
  · cases ok
    simp [step,Flow.Machine.advance] at go
    obtain ⟨rfl,rfl⟩ := go
    exact .cons (by simp) shape
  · cases fact : kind l with
    | none => simp [fact] at ok
    | some flag =>
      simp [fact] at ok
      split at ok
      · cases ok
        exact binary arithmetic fact shape go
      · contradiction

-- Work backwards from the current, typed caller, using preservation
-- only on the checked suffix. This avoids assuming that the same
-- invariant was already established at some earlier recursive call.
theorem shape {ls : List Label} (facts : Fields.RuntimeFacts a host parent)
    (arithmetic : Operators a host kind) (typed : Formals.Integers s ns)
    (past : Past a host initial i ls pc s) (ok : analyze kind ns ls = some bits) :
    Shape bits s.stack := by
  induction past generalizing bits with
  | nil =>
    simp [analyze] at ok
    subst bits
    exact .nil
  | @step l t u x j more found seen go prior ih =>
    simp [analyze,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨noWrite,incoming,before,after⟩ := ok
    have start : Formals.Integers t ns := by
      intro n member
      have keep := Local.step_keeps (facts.protect i n) l t (noWrite n member)
      rw [go] at keep
      obtain ⟨v,read,num⟩ := typed n member
      exact ⟨v,Eq.trans (Eq.symm keep) read,num⟩
    exact advance arithmetic start (ih start before) after go

end Site.Exec.Stack.Arguments
