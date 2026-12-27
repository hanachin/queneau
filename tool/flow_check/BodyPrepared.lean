import BodyConsumers

/-! Recover the receiver of a call at a later PC. Argument evaluation
    may have changed the world. Require a property of the original
    returned value and use the current state for dispatch. -/
namespace Site.Exec.Stack.Prepared
open Flow Flow.Machine Origin Operands

inductive Source where
  | slot (n : Nat) (data : Binding.Variable)
  | accepted (n : Nat) (calls : List Consumer.Input)
  | operation (op : Label)
  deriving DecidableEq

def describe (a : Image) (root i pc : Nat) : Label → Option Source
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ =>
    match Binding.variableAt a root i n pc with
    | some r => some (.slot n r)
    | none => (Consumer.inspect a i n pc).map (Source.accepted n)
  | l => if Binding.external l then some (.operation l) else none

variable {H : Type} {a : Image} {host : Host H} {s t : State H} {root x i pc k : Nat}
  {l : Label} {property : Value → Prop}

def Source.Holds (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (property : Value → Prop) : Source → Prop
  | .slot n r => r.Holds a host s x i n property
  | .accepted n calls => Consumer.Holds a host i n property calls
  | .operation op => Binding.Output a.pool (host.vm i) property op

theorem produces {src : Source} {u : State H}
    (ok : describe a root i pc l = some src)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (values : src.Holds a host s x i property)
    (go : (step a.pool (host.vm i) l t).2 = .take k u) :
    ∃ v xs, u.stack = v :: xs ∧ property v := by
  unfold describe at ok
  split at ok
  · rename_i e n
    have held : Local.Has property t n := by
      split at ok
      · cases ok
        exact Binding.variable_value (by assumption) init seen calls values
      · obtain ⟨cs,cert,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact Consumer.resolved init seen calls cert values
    obtain ⟨v,read,typed⟩ := held
    simp [step,Flow.Machine.advance,localSlot,read] at go
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨v,_,rfl,typed⟩
  · split at ok
    · cases ok; exact values _ _ _ go
    · contradiction

-- Propose the shortest instruction sequence that supplies the next
-- n values without borrowing any earlier stack entries. This search
-- never authorizes a rewrite. Check the height and all predecessors
-- independently below before relying on any word in the proposal.
def arguments (b : Body) (pc n : Nat) : Option (List Label) := do
  let mut need := n
  let mut pos := pc
  let mut extra := #[]
  for _ in [:b.code.size] do
    if need == 0 then break
    let op ← Local.before b pos
    let (take,give) ← Operands.effect op.label
    guard (give ≤ need)
    need := need - give + take
    extra := extra.push op.label
    pos := op.pc
  guard (need == 0)
  return extra.toList

structure Receiver where
  pc : Nat
  source : Source
  earlier : List Label
  deriving DecidableEq

def find (a : Image) (root i pc count : Nat) : Option Receiver := do
  let b := atIndex a i
  let extra ← arguments b pc count
  let pos := extra.foldl previous pc
  let r ← Local.before b pos
  guard (preceding b (fun _ => true) (extra ++ [r.label]) pc)
  let recv := previous pos r.label
  return ⟨recv,← describe a root i recv r.label,extra⟩

theorem available {q : Receiver} {count : Nat} (ok : find a root i pc count = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (typed : q.source.Holds a host s x i property) :
    ∃ u r rest, Evaluation a.pool (host.vm i) u q.earlier t ∧
      u.stack = r :: rest ∧ property r := by
  simp [find,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨extra,_,op,_,prior,v,source,rfl⟩ := ok
  rw [← calls i] at prior
  obtain ⟨base,older,trace⟩ := operand (past init seen prior)
  cases older with
  | step _ earlier go _ =>
    obtain ⟨value,rest,stack,holds⟩ := produces (property := property) source init earlier calls typed go
    exact ⟨base,value,rest,trace,stack,holds⟩

-- The top values may have been produced by arbitrary successful
-- calls. The receiver now in use is the value from before those calls,
-- even if its original local was reassigned in the meantime.
theorem preserved {q : Receiver} {count : Nat} (ok : find a root i pc count = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (typed : q.source.Holds a host s x i property)
    (stack : Primitives a.pool (host.vm i)) (size : height q.earlier = some count) :
    ∃ args r rest, args.length = count ∧ t.stack = args ++ (r :: rest) ∧ property r := by
  obtain ⟨u,r,rest,trace,shape,eligible⟩ := available ok init seen calls typed
  obtain ⟨args,_,len,eq⟩ := trace.delta stack size
  exact ⟨args,r,rest,len,by rw [eq,shape],eligible⟩

end Site.Exec.Stack.Prepared
