import BodyFormals

/-! Transfer a typed local from a parent to a handler, including
    re-entry through retry. A view records which slots in this frame
    and in the immediately enclosing environment have to be integers.
    It is an untrusted proposal, checked against the instructions. -/
namespace Site.Exec.Stack.Fields
open Flow Flow.Machine Origin Source Frames Arithmetic

variable {H : Type}

structure View where
  here : List Nat := []
  outer : List Nat := []
  deriving DecidableEq

structure Layout where
  scope : List Nat
  view : Nat → View

abbrev Parent (H : Type) := H → Array Value

def Valid (w : Layout) (parent : Parent H) (i : Nat) (s : State H) :=
  i ∈ w.scope ∧ Formals.Integers s (w.view i).here ∧
    ∀ n ∈ (w.view i).outer, ∃ v, (parent s.world)[n]? = some v ∧ IsNumber integers v

def Same (parent : Parent H) (s t : State H) := parent t.world = parent s.world

-- These are single-operation contracts. They make no comparison
-- between a program and its replacement.
structure RuntimeFacts (a : Image) (host : Host H) (parent : Parent H) : Prop where
  ops : ∀ i, Builtins a.pool (host.vm i)
  protect : ∀ i n, Local.Private a host i n
  primitive : ∀ i l s, Holds (Same parent s) (applyEffect ((host.vm i).primitive a.pool l s))
  interrupt : ∀ i s, Holds (Same parent s) (applyEffect ((host.vm i).interrupt s))
  pop : ∀ i v s w t, host.pop i v s = .error (w,t) → Same parent s t
  capture : ∀ i j v s, parent (host.capture i j v s) = s.locals
  restore : ∀ i j v s t, parent (host.restore i j v s t).2 = parent s.world
  read : ∀ i n e s v, (parent s.world)[n]? = some v →
    (step a.pool (host.vm i) (word "getlocal_WC_1" (n+3) e) s).2 = .take 0 (put s v)

def notAssigned (n : Nat) (l : Label) :=
  match l.opcode,l.operands with
  | "setlocal_WC_1",[.word x] | "setlocal",[.word x,.word 1] => x != n+3
  | _,_ => true

def intact (w : Layout) (i : Nat) (op : Op) :=
  ((w.view i).here.all fun n => Local.unwritten n op.label) &&
  ((w.view i).outer.all fun n => notAssigned n op.label)

def linked (w : Layout) (i : Nat) (h : Handler) :=
  !childFrame h || h.child == 0 || (w.scope.contains (h.child-1) &&
    (w.view (h.child-1)).here.isEmpty &&
    (w.view (h.child-1)).outer.all fun n => (w.view i).here.contains n)

def check (a : Image) (w : Layout) :=
  w.scope.all fun i =>
    (atIndex a i).code.toList.all (intact w i) && (rows (atIndex a i)).all (linked w i)

variable {a : Image} {host : Host H} {initial : Process H} {parent : Parent H}
  {w : Layout} {i n : Nat} {s t : State H}

private theorem checkpoint (facts : RuntimeFacts a host parent) (i : Nat) (s : State H)
    (xs : List Value) :
    Holds (Same parent s) (applyEffect ((host.vm i).interrupt {s with stack := xs})) := by
  have fact := facts.interrupt i {s with stack := xs}
  generalize applyEffect _ = v at *
  cases v with
  | take => exact fact
  | stop r => cases r <;> exact fact

set_option maxHeartbeats 1800000 in
theorem same_parent (facts : RuntimeFacts a host parent) (i : Nat) (l : Label) (s : State H) :
    Holds (Same parent s) (step a.pool (host.vm i) l s).2 := by
  obtain ⟨op,e,xs⟩ := l
  simp only [step,Flow.Machine.advance]
  split
  all_goals
    repeat' first
      | exact facts.primitive i _ s
      | exact facts.interrupt i s
      | exact checkpoint facts i s _
      | rfl
      | trivial
      | split
      | unfold localSlot
  rename_i err
  have h := checkpoint facts i s []
  rw [err] at h
  exact h

private theorem carry (held : Valid w parent i s)
    (kept : ∀ n ∈ (w.view i).here, t.locals[n]? = s.locals[n]?)
    (same : Same parent s t) : Valid w parent i t := by
  refine ⟨held.1,?_,?_⟩
  · intro n mem
    obtain ⟨v,h,num⟩ := held.2.1 n mem
    exact ⟨v,(kept n mem).trans h,num⟩
  · unfold Same at same
    rw [same]
    exact held.2.2

private theorem ordinary {op : Op} (facts : RuntimeFacts a host parent)
    (held : Valid w parent i s) (protectedSlots : intact w i op) :
    Holds (Valid w parent i) (step a.pool (host.vm i) op.label s).2 := by
  have same := same_parent facts i op.label s
  have keeps : ∀ n ∈ (w.view i).here, Local.Keeps n s (step a.pool (host.vm i) op.label s).2 :=
    fun n mem => Local.step_keeps (facts.protect i n) _ s (List.all_eq_true.mp (Bool.and_eq_true_iff.mp protectedSlots).1 n mem)
  generalize (step _ _ _ _).2 = move at *
  cases move with
  | take => exact carry held keeps same
  | stop r =>
    cases r with
    | raised => exact carry held keeps same
    | _ => trivial

def Calls (a : Image) (host : Host H) (initial : Process H) (w : Layout) (parent : Parent H) :=
  ∀ i pc s op q, At a host initial i pc s → fetch (atIndex a i) pc = some op →
    ¬host.router.allow a.pool i op.label → Valid w parent i s →
    prepare host.router a.pool (signatures a) i op.label s = some q →
    Valid w parent q.target q.callee ∧ Parked host (Valid w parent) ⟨i,nextPC op,false,none,q.caller⟩

theorem opaque_calls (assume : Scope.Opaque a host) : Calls a host initial w parent := by
  intro i _ _ _ _ _ _ routed
  simp [assume i] at routed

theorem stable {x : Nat} (cert : check a w) (facts : RuntimeFacts a host parent)
    (input : Valid w parent i s) (calls : Calls a host (start i x s) w parent) :
    Stable a host (start i x s) (Valid w parent) := by
  simp only [check,List.all_eq_true,Bool.and_eq_true] at cert
  constructor
  · intro j pc t eq
    simp [start] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact input
  · exact fun _ _ _ h => h
  · intro j pc t op _ found _ held
    exact ordinary facts held ((cert j held.1).1 op
      (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)))
  · intro j v t z u held pop
    exact carry held (fun n _ => (facts.protect j n).pop _ _ _ _ pop) (facts.pop _ _ _ _ _ pop)
  · intro j h mem ne enters v t gap held
    have link := (cert j held.1).2 h mem
    simp [linked,ne,enters] at link
    constructor
    · refine ⟨link.1.1,?_,?_⟩
      · simp [Formals.Integers,link.1.2]
      · intro n member
        simp only [facts.capture]
        exact held.2.1 n (link.2 n member)
    · intro k u
      exact carry held (fun n _ => (facts.protect j n).restore k v t u) (facts.restore j k v t u)
  · exact calls

theorem visit {x pc j : Nat} (init : Started a (start i x s)) (cert : check a w)
    (facts : RuntimeFacts a host parent) (input : Valid w parent i s)
    (calls : Calls a host (start i x s) w parent) (seen : At a host (start i x s) j pc t) :
    Valid w parent j t :=
  Frames.invariant init (stable cert facts input calls) seen

end Site.Exec.Stack.Fields
