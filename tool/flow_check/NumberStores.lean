import NumberScope
import BodyBindings

/-! Reuse the numeric premise on the producer of an assigned value.
    No premise on the variable by name, no guess that a call will raise,
    and no permission to replace an input after an opaque operation.
    For adjacent stores and reads even slot privacy is unnecessary. -/
namespace Site.Exec.Stack.NumberStores
open Flow Flow.Machine Origin

structure Write where
  pc : Nat
  event : Nat
  fromPC : Nat
  source : Label
  deriving DecidableEq

def Write.provider (p : Pool) (w : Write) : Binding.Provider :=
  match Binding.constant p w.source with
  | some (.integer z) => .constant (.integer z)
  | _ => .operation w.source

def prior (p : Pool) (xs : List Write) : Binding.Requirement :=
  .stored false (xs.map fun w => (w.fromPC,w.provider p)) []

-- Only the original, unnamed numeric protocol is available to producers.
-- In particular neither search hints nor a declaration about a different
-- variable can justify an unknown method or a second local.
def supported (a : Image) (i : Nat) (w : Write) :=
  match w.provider a.pool with
  | .constant (.integer _) => true
  | .operation ⟨"send",_,[.call (_+1) 16 0 [],.word 0]⟩ =>
    Site.numeric ["numeric-predicates"] a.pool (atIndex a i) w.source
  | _ => false

def describe (b : Body) (n : Nat) (op : Op) : Option (List Write) := do
  let (pc,l) ← Local.assignment b (fun _ => true) n op
  return [⟨op.pc,op.label.event,pc,l⟩]

def rowsFor (a : Image) (i n pc : Nat) :=
  let b := atIndex a i
  Context.collect (describe b n) (Local.writes b n (Local.reach b n pc fun _ => false))

-- Keep the original entry certificate, including all assignments and
-- their locations. No filtered providers and no exceptional exits.
def Valid (a : Image) (i n pc : Nat) (xs : List Write) : Prop :=
  let b := atIndex a i
  (b.frame.metadata[0]? = some 1 ∨
    (b.frame.metadata[0]? = some 2 ∧ (Local.ordinal (signature b) n).isNone)) ∧
    Local.assigned a i n pc (fun _ => true) ∧ rowsFor a i n pc = some xs ∧
    xs.all (supported a i) ∧ NumberScope.closed a i n ∧
    Binding.inspect a i i n pc true = some (prior a.pool xs)

instance (a : Image) (i n pc : Nat) (xs : List Write) : Decidable (Valid a i n pc xs) := by
  unfold Valid
  infer_instance

def inspect (a : Image) (i n pc : Nat) : Option (List Write) := do
  let xs ← rowsFor a i n pc
  guard (!xs.isEmpty && decide (Valid a i n pc xs))
  return xs

def adjacent (a : Image) (i n pc : Nat) (xs : List Write) :=
  xs.any fun w => w.pc+2 == pc && w.fromPC + 1 + w.source.operands.length == w.pc &&
    preceding (atIndex a i) (fun _ => true)
      [word "setlocal_WC_0" (n+3) w.event,w.source] pc

variable {a : Image} {i n pc : Nat} {xs : List Write} {H : Type}
  {host : Host H} {initial : Process H} {s : State H} {domain : Nat → Prop}

theorem checked (ok : inspect a i n pc = some xs) : Valid a i n pc xs := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.2

theorem entry (ok : Valid a i n pc xs) :
    Binding.inspect a i i n pc true = some (prior a.pool xs) := by
  obtain ⟨_,_,_,_,_,found⟩ := ok
  exact found

-- The only user-supplied result condition concerns successful returns of
-- the original numeric sends. Fixed integer literals require no premise.
def Result (a : Image) (host : Host H) (i : Nat) (domain : Nat → Prop) (w : Write) :=
  match Binding.constant a.pool w.source with
  | some (.integer _) => True
  | _ => Binding.Output a.pool (host.vm i) (Source.IsNumber domain) w.source

def Supplies (a : Image) (host : Host H) (i n pc : Nat) (domain : Nat → Prop) (xs : List Write) :=
  (adjacent a i n pc xs = false → Local.Private a host i n) ∧
    ∀ w ∈ xs, Result a host i domain w

theorem from_prior {x : Nat}
    (old : Binding.Holds a host s x i n (Source.IsNumber domain) (prior a.pool xs)) :
    Supplies a host i n pc domain xs := by
  refine ⟨fun _ => old.1,?_⟩
  intro w mem
  have h := old.2.1 (w.fromPC,w.provider a.pool) (List.mem_map.mpr ⟨w,mem,rfl⟩)
  unfold Write.provider at h
  unfold Result
  split at h
  · trivial
  · exact h

private theorem output {w : Write} (h : Result a host i domain w) :
    Binding.Output a.pool (host.vm i) (Source.IsNumber domain) w.source := by
  unfold Result at h
  split at h
  · rename_i z known
    intro u k t step
    rw [Binding.constant_step known] at step
    cases step
    exact ⟨_,_,rfl,trivial⟩
  · exact h

theorem immediate (init : Started a initial) (seen : At a host initial i pc s)
    (routing : host.router.allow a.pool i = fun _ => true)
    (direct : adjacent a i n pc xs)
    (values : ∀ w ∈ xs, Result a host i domain w) : Source.Slot domain s n := by
  obtain ⟨w,mem,ok⟩ := List.any_eq_true.mp direct
  have path := (Bool.and_eq_true_iff.mp ok).2
  rw [← routing] at path
  cases past init seen path with
  | step _ _ store earlier =>
    cases earlier with
    | step _ _ produce _ =>
      obtain ⟨v,rest,top,num⟩ := output (values w mem) _ _ _ produce
      exact ⟨v,(Local.stored top store).2,num⟩

theorem sound (ok : Valid a i n pc xs) (init : Started a initial)
    (seen : At a host initial i pc s) (routing : host.router.allow a.pool i = fun _ => true)
    (given : Supplies a host i n pc domain xs) : Source.Slot domain s n := by
  cases direct : adjacent a i n pc xs with
  | true => exact immediate init seen routing direct given.2
  | false =>
    obtain ⟨_,assigned,rows,_,_,_⟩ := ok
    rw [← routing] at assigned
    apply Local.assigned_slot init seen assigned (given.1 direct)
    constructor
    · intro op mem src found
      rw [routing] at found
      obtain ⟨ys,read,inside⟩ := Context.contained rows mem
      obtain ⟨x,l⟩ := src
      simp [describe,found] at read
      subst ys
      have val := output (given.2 _ (inside _ (List.mem_singleton_self _)))
      exact fun u _ _ => val u
    · intro op mem
      simp [Local.ending] at mem

end Site.Exec.Stack.NumberStores
