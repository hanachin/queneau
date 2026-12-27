import BodyLocals
import BodyFrames

/-! Lift a type declared on an actual argument to all reads of the
    corresponding private, unassigned formal in all invocations.
    A resumed caller is not a new invocation. Check every parked frame. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

variable {H : Type}

def directOnly (a : Image) (i : Nat) :=
  a.bodies.toList.all fun b => (rows b).all fun h => !childFrame h || h.child != i+1

def parameter (a : Image) (i n : Nat) : Option Nat := do
  let b := atIndex a i
  let k ← ordinal (signature b) n
  guard (b.code.toList.all (unwritten n ·.label) && directOnly a i)
  return k

def values (l : Label) (s : State H) : List Value :=
  match l.operands with
  | .call _ _ argc _ :: _ => (s.stack.take argc).reverse
  | _ => []

def Has (value : Value → Prop) (s : State H) (n : Nat) :=
  ∃ v, s.locals[n]? = some v ∧ value v

-- Only actual invocations supply an argument. The caller never supplies
-- a fact about the slot after running a callee or executing a handler.
def Passed (a : Image) (host : Host H) (initial : Process H) (i arg : Nat)
    (value : Value → Prop) :=
  ∀ j pc s op q, At a host initial j pc s →
    fetch (atIndex a j) pc = some op → ¬host.router.allow a.pool j op.label →
    prepare host.router a.pool (signatures a) j op.label s = some q → q.target = i →
    ∃ v, (values op.label s)[arg]? = some v ∧ value v

structure Received (a : Image) (host : Host H) (initial : Process H) (i n arg : Nat)
    (value : Value → Prop) : Prop where
  privacy : Private a host i n
  initialSlot : ∀ pc s, initial = start i pc s → Has value s n
  passed : Passed a host initial i arg value

variable {a : Image} {host : Host H} {initial : Process H}
  {i n arg j : Nat} {s : State H} {value : Value → Prop}

theorem no_handler (cert : directOnly a i) {h : Handler} (present : h ∈ rows (atIndex a j))
    (positive : h.child ≠ 0) (enters : childFrame h) : h.child-1 ≠ i := by
  cases hb : a.bodies[j]? with
  | none =>
    simp [atIndex,hb,rows,missing,table] at present
  | some b =>
    simp only [atIndex,hb,Option.getD_some] at present
    have all := List.all_eq_true.mp cert b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))
    have ok := List.all_eq_true.mp all h present
    simp [enters] at ok
    omega

theorem supplied_args {l : Label} {q : Request H}
    (made : prepare host.router a.pool (signatures a) j l s = some q) :
    q.caller.locals = s.locals ∧
      bindMethod host.router (signature (atIndex a q.target)) (values l s) s.world =
        some (q.ordinal,q.callee.locals,q.callee.world) := by
  unfold prepare at made
  split at made
  · simp [Option.bind_eq_some_iff,guard] at made
    obtain ⟨_,w⟩ := made
    split at w
    · simp [Option.bind_eq_some_iff] at w
      obtain ⟨target,_,pos,locals,world,ok,out⟩ := w
      cases out
      exact ⟨rfl,ok⟩
    · contradiction
  · contradiction

private def Held (value : Value → Prop) (i n j : Nat) (s : State H) :=
  j = i → Has value s n

private theorem carry {t : State H} (old : Held value i n j s)
    (same : j = i → t.locals[n]? = s.locals[n]?) : Held value i n j t := by
  intro eq
  obtain ⟨v,read,ok⟩ := old eq
  exact ⟨v,(same eq).trans read,ok⟩

theorem slot {pc : Nat} (cert : parameter a i n = some arg)
    (init : Started a initial) (given : Received a host initial i n arg value)
    (seen : At a host initial i pc s) : Has value s n := by
  simp [parameter,guard,Option.bind_eq_some_iff] at cert
  suffices proof : Frames.Stable a host initial (Held value i n) from
    Frames.invariant init proof seen rfl
  constructor
  · rintro j x t h rfl
    exact given.initialSlot _ _ h
  · exact fun _ _ _ held => held
  · intro j x t op _ found _ held
    have keep : j = i → Keeps n t (step a.pool (host.vm j) op.label t).2 := by
      rintro rfl
      obtain ⟨idx,bound,h⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
      apply step_keeps given.privacy
      rw [← h]
      exact cert.2.1 idx bound
    generalize (step _ _ _ _).2 = move at *
    cases move with
    | take => exact carry held keep
    | stop r =>
      cases r with
      | raised => exact carry held keep
      | _ => trivial
  · intro j v t w u held raised
    apply carry held
    rintro rfl
    exact given.privacy.pop _ _ _ _ raised
  · intro j h mem ne enters v t gap held
    refine ⟨fun eq => (no_handler cert.2.2 mem ne enters eq).elim,?_⟩
    intro k u
    apply carry held
    rintro rfl
    exact given.privacy.restore k v t u
  · intro j x t op q here found route held made
    obtain ⟨same,bound⟩ := supplied_args made
    constructor
    · intro eq
      obtain ⟨v,source,known⟩ := given.passed j x t op q here found route made eq
      rw [eq] at bound
      exact ⟨v,(method_slot cert.1 bound).trans source,known⟩
    · exact fun _ _ => carry held (fun _ => congrArg (·[n]?) same)

-- The numeric consumer also admits small integers without any heap
-- contract. Other consumers can use arbitrary predicates on values.
abbrev Supplied (a : Image) (host : Host H) (initial : Process H) (i n arg : Nat)
    (domain : Nat → Prop) := Received a host initial i n arg (IsNumber domain)

end Site.Exec.Stack.Local
