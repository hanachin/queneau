import BodyReadRuntime
import StringConversion

/-! An omitted operation needs more than a constraint on normal returns.
    Use the stack machine's own notion of reference identity. Effects and
    pending asynchronous work belong to H, polls to the observed history.
    These are requirements on a runtime, never a test of a Ruby method. -/
namespace Site.Exec.Omission
open Flow Flow.Machine
variable {H : Type} {p : Pool} {vm : Runtime H} {l : Label} {need : Contracts.Return}

inductive Duty where
  | completes | reference | state | polls
  deriving DecidableEq, Repr

def duties := [Duty.completes, .reference, .state, .polls]

-- The state after the first invocation can already contain arbitrary
-- effects. Only the second invocation must leave that state unchanged.
def meets [DecidableEq H] (s : State H) (v : Value) (log : History) (out : Batch H) :
    Duty → Bool
  | .completes => match out with
    | .stop .. => false
    | .live .. => true
  | .reference => match out with
    | .stop .. => true
    | .live t _ => decide (t.stack.head? = some v)
  | .state => match out with
    | .stop .. => true
    | .live t _ => decide ({t with stack := t.stack.drop 1} = s)
  | .polls => match out with
    | .stop _ h | .live _ h => decide (h = log)

-- A missing premise and a false premise are different diagnostics.
def absent (supplied : List Duty) := duties.filter fun d => !supplied.contains d

def violated [DecidableEq H] (s : State H) (v : Value) (log : History) (out : Batch H) :=
  duties.filter fun d => !meets s v log out d

theorem all_supplied {supplied : List Duty} :
    absent supplied = [] ↔ ∀ d, d ∈ supplied := by
  simp only [absent,List.filter_eq_nil_iff,Bool.not_eq_true',Bool.not_eq_false,
    List.contains_iff_mem]
  exact ⟨fun h d => h d (by cases d <;> simp [duties]),fun h d _ => h d⟩

-- The four obligations are jointly necessary and sufficient for the
-- equality used by the production replay theorem.
theorem complete [DecidableEq H] {s : State H} {v : Value} {log : History} {out : Batch H} :
    violated s v log out = [] ↔ out = .live (put s v) log := by
  simp only [violated,List.filter_eq_nil_iff,Bool.not_eq_true',Bool.not_eq_false]
  constructor
  · intro ok
    cases out with
    | stop => exact False.elim (by have := ok .completes (by simp [duties]); contradiction)
    | live t h =>
      have top := ok .reference (by simp [duties])
      have rest := ok .state (by simp [duties])
      have polls := ok .polls (by simp [duties])
      obtain ⟨_ | ⟨w,ws⟩,locals,self,world⟩ := t
      · contradiction
      simp [meets] at top rest polls
      subst w s h
      rfl
  · rintro rfl d _
    cases d <;> simp [meets,put]

def repeats [DecidableEq H] (p : Pool) (vm : Runtime H) (l : Label) (need : Contracts.Return) :=
  ∀ s log t hist, scalar p vm l (.live (put s s.self) log) = .live t hist →
    ∃ u v, Replay.Accept need v ∧ t = put u v ∧ hist = log ∧
      (v ≠ .nil → violated u v hist (scalar p vm l (.live (put u u.self) log)) = [])

theorem repeat_iff [DecidableEq H] :
    repeats p vm l need ↔ Replay.Cached p vm l need := by
  simp only [repeats,Replay.Cached,complete]
  constructor
  all_goals
    intro ok s log t hist first
    obtain ⟨u,v,post,rfl,rfl,again⟩ := ok _ _ _ _ first
    exact ⟨u,v,post,rfl,rfl,again⟩

-- A concrete implementation can derive all four properties from an
-- immediate cache hit. It need not assume a pure initial evaluation.
theorem cache [DecidableEq H] {args : List String} {a : Body} {name : String}
    (d : Replay.Model.Interface args H) (called : Reads.callName p l = some name)
    (auth : ("unobserved-repeat:" ++ name) ∈ args) (post : Reads.postName need name args ∈ args) :
    repeats p (Replay.Model.runtime a vm d) l need :=
  repeat_iff.mpr (Replay.Model.memoized d called auth post)

-- For erasing to_s the expected reference is already on the stack.
-- Preserve the actual successor of the instruction, including the poll
-- bit; scalar alone would forget a second edge.
def result (s : State H) (l : Label) (step : Bool × Move H) : Batch H :=
  let h := record [] ⟨l,s.stack,step.1⟩
  match step.2 with
  | .take 0 t => .live t h
  | .take (_+1) _ => .stop .invalid h
  | .stop why => .stop why h

theorem conversion [DecidableEq H] {s : State H} {v : Value} {act : Bool × Move H} :
    violated s v [] (result (put s v) l act) = [] ↔ act = (false,.take 0 (put s v)) := by
  rw [complete]
  rcases act with ⟨_ | _,(_ | ⟨k,t⟩)⟩ <;> first | cases k <;> simp [result,record] | simp [result,record]

def erases [DecidableEq H] (p : Pool) (vm : Runtime H) (exact : H → Nat → Prop) :=
  ∀ l s id, StringConversion.conversion p l → exact s.world id →
    violated s (.ref id) [] (result (put s (.ref id)) l (advance p vm l (put s (.ref id)))) = []

theorem identity_iff [DecidableEq H] {exact : H → Nat → Prop}
    (loads : ∀ l s t, StringConversion.literalLoad p l → (step p vm l s).2 = .take 0 t →
      StringConversion.Exact exact t) :
    erases p vm exact ↔ StringConversion.Identity p vm exact := by
  simp only [erases,conversion]
  constructor
  · intro ok
    refine ⟨loads,?_⟩
    rintro l ⟨xs,locals,self,world⟩ call ⟨id,rest,e,h⟩
    change xs = _ at e
    subst xs
    exact ok l ⟨rest,locals,self,world⟩ id call h
  · intro law l s id call same
    exact law.identity l _ call ⟨id,s.stack,rfl,same⟩

end Site.Exec.Omission


namespace Site.Exec.Omission
open Flow Flow.Machine Stack Replay.Model
variable {H : Type} [DecidableEq H] {args : List String}

-- A witness commits to both the changed point and the observable
-- continuation. A return through some other entry is insufficient.
structure Visit (H : Type) where
  method : String
  index : Nat
  initial : State H
  receiver : Nat
  ready : State H
  log : History
  returned : Value
  finalState : State H
  history : History

structure Steps where
  joinPC : Nat
  before : Nat
  total : Nat

def joins (trace : Visit H) (pc : Nat) : Stack.Process H → Bool
  | ⟨i,[],⟨.pc x t,h⟩⟩ => decide (i = trace.index ∧ x = pc ∧
      t = put trace.ready (.ref trace.receiver) ∧ h = trace.log)
  | _ => false

def ends (trace : Visit H) : Stack.Process H → Bool
  | ⟨i,[],⟨.done (.returned v s),h⟩⟩ =>
    decide (i = trace.index ∧ v = trace.returned ∧ s = trace.finalState ∧ h = trace.history)
  | _ => false

def executes (trace : Visit H) (steps : Steps) (a : Image) (host : Host H) : Bool :=
  let initial := start trace.index 0 trace.initial
  joins trace steps.joinPC (Stack.run a host steps.before initial) &&
    ends trace (Stack.run a host steps.total initial)

def Ran (trace : Visit H) (steps : Steps) (a : Image) (host : Host H) :=
  let initial := start trace.index 0 trace.initial
  Stack.run a host steps.before initial =
    ⟨trace.index,[],⟨.pc steps.joinPC (put trace.ready (.ref trace.receiver)),trace.log⟩⟩ ∧
  Stack.Returns a host initial trace.index (.returned trace.returned trace.finalState) trace.history

theorem ran {trace : Visit H} {steps : Steps} {a : Image} {host : Host H}
    (ok : executes trace steps a host) : Ran trace steps a host := by
  simp only [executes,Bool.and_eq_true] at ok
  obtain ⟨u,v⟩ := ok
  refine ⟨?_,steps.total,?_⟩
  · unfold joins at u
    split at u <;> try contradiction
    simp only [decide_eq_true_eq] at u
    obtain ⟨rfl,rfl,rfl,rfl⟩ := u
    assumption
  · unfold ends at v
    split at v <;> try contradiction
    simp only [decide_eq_true_eq] at v
    obtain ⟨rfl,rfl,rfl,rfl⟩ := v
    assumption

def changed (args : List String) (p : Pool) (name : String) (u v : Nat) : Point → Bool
  | ⟨0,0,.read c _ _ i j⟩ =>
    i == u && j == v && c.memoName p == some name && c.memoOK args p
  | _ => false

def witness (args : List String) (left right : IBF.Input)
    (d : Nat → Interface args H) (base : Host H) (t : Visit H) (u v : Steps) : Bool :=
  match Exec.verify Reads.mode args left right, readPair args left right with
  | .ok (some 1), .ok (some (a,b)) =>
    let maps := plans Reads.mode args a b
    let host := Getters.install a d base
    Getters.covers args a maps &&
      (maps t.index).any (changed args a.pool t.method u.joinPC v.joinPC) &&
      executes t u a host && executes t v b host
  | _,_ => false

-- No unproved coverage, reachability, or model hypotheses. The executable
-- witness uses finite runs to establish non-vacuity. Agreement itself is
-- the unbounded theorem, for the very same host and checked IBF images.
theorem demonstrated {left right : IBF.Input} {d : Nat → Interface args H}
    {base : Host H} {t : Visit H} {u v : Steps}
    (ok : witness args left right d base t u v) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      let maps := plans Reads.mode args a b
      let host := Getters.install a d base
      let initial := start t.index 0 t.initial
      (∃ pt ∈ maps t.index, changed args a.pool t.method u.joinPC v.joinPC pt) ∧
      Stack.Conditions args a maps host initial ∧ Stack.Agreement a b host initial initial ∧
      Ran t u a host ∧ Ran t v b host := by
  unfold witness at ok
  split at ok <;> try contradiction
  rename_i a b pass decoded
  obtain ⟨a',b',read,linked,sound⟩ := Stack.binary pass
  rw [decoded] at read
  cases read
  simp only [Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨coverage,visit⟩,first⟩,second⟩ := ok
  have valid : Stack.Conditions args a (plans Reads.mode args a b) (Getters.install a d base)
      (start t.index 0 t.initial) := Getters.conditions linked coverage
  exact ⟨a,b,decoded,visit,valid,sound _ _ _ _ _ (.inl ⟨rfl,rfl⟩) valid,ran first,ran second⟩

end Site.Exec.Omission


namespace Site.Exec.Omission
open Flow Flow.Machine

-- A conversion that returns a fresh object even on an exact String.
-- Its successful returns are references, yet the instruction cannot be
-- erased. The literal environment below already contains the right
-- method symbol and the counterexample uses a recognized send.
theorem reference_is_insufficient :
    ∃ (p : Pool) (vm : Runtime Unit) (exact : Unit → Nat → Prop) (l : Label),
      StringConversion.conversion p l ∧ StringConversion.Returns p vm ∧
      ¬ erases p vm exact ∧ ¬ StringConversion.Identity p vm exact := by
  let p : Pool := #[StringConversion.toS]
  let vm : Runtime Unit := {
    primitive := fun _ _ s => .ok {s with stack := .ref 32 :: s.stack.drop 1}
    interrupt := Except.ok }
  let exact := fun (_ : Unit) n => n = 31
  let l : Label := ⟨"opt_send_without_block",0,[.call 1 16 0 []]⟩
  let s : State Unit := ⟨[],#[],.nil,()⟩
  have call : StringConversion.conversion p l := by decide +revert
  refine ⟨p,vm,exact,l,call,⟨?_⟩,?_,?_⟩
  · intro op x y valid ok
    unfold StringConversion.conversion at valid
    split at valid <;> try contradiction
    all_goals
      change Action.take 0 {x with stack := .ref 32 :: x.stack.drop 1} = Action.take 0 y at ok
      cases ok
      exact ⟨32,_,rfl⟩
  · intro h
    have eq := conversion.mp (h l s 31 call rfl)
    simp [advance,vm,l,s,applyEffect,put] at eq
  · intro h
    have eq := h.identity l (put s (.ref 31)) call ⟨31,[],rfl,rfl⟩
    simp [advance,vm,l,s,applyEffect,put] at eq

end Site.Exec.Omission
