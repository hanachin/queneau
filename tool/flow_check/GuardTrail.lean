import Suspension

/-! Optional proof witnesses for guard comparisons. A path describes
    synchronized instructions and the silent pairs already eliminated by
    the comparison. Traces are built backwards, with shared prefixes. -/
namespace Flow.GuardFlow
open Machine Facts

structure Hop where
  left : Nat
  right : Nat
  before : Option Label
  after : Option Label
  edge : Nat
  following : Info

def Hop.moves {H : Type} (p : Pool) (rt : Runtime H) (stepAt : Hop) (s t : State H) : Prop :=
  match stepAt.before, stepAt.after with
  | some op, some _ => (step p rt op s).2 = .take stepAt.edge t
  | _, _ => s = t

inductive Replay {H : Type} (p : Pool) (rt : Runtime H) : List Hop → State H → Prop where
  | entry (s : State H) : Replay p rt [] s
  | more {s t op path} : Replay p rt path s → Hop.moves p rt op s t → Replay p rt (op::path) t

-- An annotation is justified on every normal replay of the prefix. A
-- raised exception stops that prefix, as it does in the equivalence proof.
structure Path (keep : Bool) (p : Pool) (f : Env) where
  steps : List Hop
  holds : ∀ {H : Type} (rt : Runtime H), Environment keep p rt → ∀ s,
    Replay p rt steps s → Holds f s

variable {keep : Bool} {p : Pool} {f : Env}

def Path.start (keep : Bool) (p : Pool) : Path keep p {} :=
  ⟨[], fun _ _ s _ => empty s⟩

def Path.advance (path : Path keep p f) (x y : Nat) (a b : Label)
    (tr : Propagate keep p a f) (k : Nat) : Path keep p (tr.val k) :=
  ⟨⟨x,y,some a,some b,k,((tr.val k).stack.head?.getD {}).info⟩ :: path.steps, by
    intro H rt law s seen
    cases seen with
    | more prev go =>
      exact tr.property rt _ _ _ law (path.holds rt law _ prev) go⟩

-- Paired silent instructions preserve the state at their destination.
-- Only the guard walker introduces these steps, after proving Silent.
def Path.skip (path : Path keep p f) (x y : Nat) (a : Label) (left : Bool) : Path keep p f :=
  ⟨⟨x,y,if left then some a else none,if left then none else some a,0,
      (f.stack.head?.getD {}).info⟩ :: path.steps, by
    intro H rt law s seen
    cases seen with
    | more prev go =>
      cases left <;> simp [Hop.moves] at go <;> subst s <;> exact path.holds rt law _ prev⟩

inductive Subject where
  | top
  | local (slot : Nat)
  | alias

def OnValue {H : Type} (s : State H) (info : Info) : Subject → Prop
  | .top => ∃ v vs, s.stack = v :: vs ∧ info.ok v
  | .local slot => ∃ v, s.locals[slot]? = some v ∧ info.ok v
  | .alias => ∃ v vs, ∃ i : Nat, s.stack = v :: vs ∧ s.locals[i]? = some v

structure Finding (keep : Bool) (p : Pool) where
  path : List Hop
  left : Nat
  right : Nat
  change : String
  subject : Subject
  info : Info
  guaranteed : ∀ {H : Type} (rt : Runtime H), Environment keep p rt → ∀ s,
    Replay p rt path s → OnValue s info subject

theorem explained {H : Type} (mark : Finding keep p) (rt : Runtime H) (law : Environment keep p rt)
    (s : State H) (seen : Replay p rt mark.path s) : OnValue s mark.info mark.subject :=
  mark.guaranteed rt law s seen

structure Summary (keep : Bool) (p : Pool) where
  left : Nat
  facts : List (Finding keep p)

end Flow.GuardFlow
