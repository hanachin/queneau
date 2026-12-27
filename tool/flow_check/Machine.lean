import Images

/-! A small, executable reference machine. It is a proof and test target.
    The CLI never runs the user's program. The model has no source path,
    line number, call-site identity or other way to observe the current PC.
    Effects stand for unmodelled Ruby operations and interrupt delivery. -/
namespace Flow.Machine

inductive Value where
  | nil
  | bool (v : Bool)
  | integer (v : Int)
  | ref (id : Nat)
  deriving DecidableEq, Repr

def Value.truth : Value → Bool
  | .nil | .bool false => false
  | _ => true

-- Locals are indexed from EP[-VM_ENV_DATA_SIZE], then EP[-4], etc.
-- Stack index 0 is the top. H includes external state affected by calls.
structure State (H : Type) where
  stack : List Value
  locals : Array Value
  self : Value
  world : H
  deriving DecidableEq

inductive Result (H : Type) where
  | returned (value : Value) (state : State H)
  | raised (exception : Value) (state : State H)
  | invalid
  deriving DecidableEq

structure Event where
  label : Label
  stack : List Value
  poll : Bool

abbrev Pool := Array IBF.Literal

structure Runtime (H : Type) where
  primitive : Pool → Label → State H → Except (Result H) (State H)
  interrupt : State H → Except (Result H) (State H)

variable {H : Type}
abbrev Move (H : Type) := Action (State H) (Result H)

-- The special values here use the 64-bit MRI ABI. All other literal
-- identities refer to the common pool, never to process addresses.
def literal (pool : Pool) (id : Nat) : Option Value := do
  let v ← pool[id]?
  if v.tag &&& 32 == 0 then return .ref id
  match v.tag % 32 with
  | 17 => return .nil
  | 18 => return .bool true
  | 19 => return .bool false
  | 21 =>
    let bits ← v.fields[0]?
    return .integer (Linear.signed bits / 2)
  | _ => none

def branch (name : String) (v : Value) : Bool :=
  if name == "branchnil" then decide (v = .nil)
  else if name == "branchunless" then !v.truth
  else v.truth

def localSlot (get : Bool) (idx : Nat) (s : State H) : Move H :=
  if idx < 3 then .stop .invalid else
  match s.locals[idx-3]? with
  | none => .stop .invalid
  | some value =>
    if get then .take 0 {s with stack := value :: s.stack}
    else match s.stack with
      | [] => .stop .invalid
      | x :: rest => .take 0 {s with stack := rest, locals := s.locals.setIfInBounds (idx-3) x}

private def applyEffect (effect : Except (Result H) (State H)) : Move H :=
  match effect with
  | .ok s => .take 0 s
  | .error e => .stop e

-- Every branch uses successor zero when taken and successor one when
-- falling through. leave and taken branches are interrupt checkpoints.
def advance (pool : Pool) (rt : Runtime H) (l : Label) (s : State H) : Bool × Move H :=
  let push := fun v => (false, Action.take 0 {s with stack := v :: s.stack})
  let invalid := (false, Action.stop Result.invalid)
  match l.opcode, l.operands with
  | "leave", [] =>
    match s.stack with
    | [v] =>
      (true, .stop (match rt.interrupt {s with stack := []} with
                    | .ok s' => .returned v s'
                    | .error e => e))
    | _ => invalid
  | "jump", [] => (true, applyEffect (rt.interrupt s))
  | "branchif", [] | "branchunless", [] | "branchnil", [] =>
    match s.stack with
    | [] => invalid
    | v :: rest =>
      let s' := {s with stack := rest}
      if branch l.opcode v then (true, applyEffect (rt.interrupt s')) else (false, .take 1 s')
  | "putself", [] => push s.self
  | "putnil", [] => push .nil
  | "putobject_INT2FIX_0_", [] => push (.integer 0)
  | "putobject_INT2FIX_1_", [] => push (.integer 1)
  | "putobject", [.word id] =>
    match literal pool id with
    | some v => push v
    | none => invalid
  | "getlocal_WC_0", [.word idx] | "getlocal", [.word idx, .word 0] =>
    (false, localSlot true idx s)
  | "setlocal_WC_0", [.word idx] | "setlocal", [.word idx, .word 0] =>
    (false, localSlot false idx s)
  | "pop", [] =>
    match s.stack with
    | _ :: xs => (false, .take 0 {s with stack := xs})
    | _ => invalid
  | "dup", [] =>
    match s.stack with
    | x :: _ => push x
    | _ => invalid
  | "swap", [] =>
    match s.stack with
    | x :: y :: xs => (false, .take 0 {s with stack := y :: x :: xs})
    | _ => invalid
  | "topn", [.word n] =>
    match s.stack[n]? with
    | some v => push v
    | none => invalid
  | "adjuststack", [.word n] =>
    if n ≤ s.stack.length then (false, .take 0 {s with stack := s.stack.drop n}) else invalid
  | "opt_reverse", [.word n] =>
    if n ≤ s.stack.length then
      (false, .take 0 {s with stack := (s.stack.take n).reverse ++ s.stack.drop n})
    else invalid
  | _, _ => (false, applyEffect (rt.primitive pool l s))

def step (pool : Pool) (rt : Runtime H) (l : Label) (s : State H) : Event × Move H :=
  let (poll, action) := advance pool rt l s
  (⟨l, s.stack, poll⟩, action)

-- A plain instruction never selects a second edge. This is needed
-- when lifting a short path proof back into a larger method.
theorem successor {pool : Pool} {rt : Runtime H} {l : Label} {s t : State H} {k : Nat}
    (go : (step pool rt l s).2 = .take k t) :
    k = 0 ∨ k = 1 ∧ (l.opcode = "branchif" ∨ l.opcode = "branchunless" ∨ l.opcode = "branchnil") := by
  rcases l with ⟨op,e,xs⟩
  simp only [step,advance,applyEffect,localSlot] at go
  simp only
  repeat' first | split at go | simp only [Action.take.injEq,reduceCtorEq] at go
  all_goals first | contradiction | exact .inl go.1.symm | exact .inr ⟨go.1.symm, by simp⟩

abbrev Log (H : Type) := Trace (State H) (Result H) Event

def run (pool : Pool) (rt : Runtime H) (body : IBF.Body) (fuel : Nat) (s : State H) :
    Option (Log H) :=
  (Linear.decode body).map fun xs => Linear.execute xs (step pool rt) fuel (some 0) s

-- Exact agreement is enough for bodies outside the executable fragment.
-- A changed body must actually decode. Two failures never imply agreement.
def Matches (pool : Pool) (rt : Runtime H) (a b : IBF.Body) : Prop :=
  a.frame = b.frame ∧ (a = b ∨
    Images.supported a = true ∧ Images.supported b = true ∧
    ∀ fuel state, ∃ trace,
      run pool rt a fuel state = some trace ∧ run pool rt b fuel state = some trace)

theorem machine_match (pool : Pool) (rt : Runtime H) {a b : IBF.Body}
    (h : Images.SameProgram (State H) (Result H) Event a b) :
    Matches pool rt a b := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with eq | ⟨sa, sb, xs, ys, px, py, runs⟩
  · exact .inl eq
  refine .inr ⟨sa, sb, ?_⟩
  intro fuel state
  simp only [run, px.1, py.1, Option.map_some, runs]
  exact ⟨_, rfl, rfl⟩

/-- The hypothesis is the production binary decision. The two machines
    agree for every initial stack, local environment, external state,
    common primitive/interrupt implementation and finite step bound. -/
theorem binary_machine (rt : Runtime H) {flags : Nat} {left right : IBF.Input} {n : Nat}
    (ok : Images.decideIBF flags left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧
      ∀ i : Nat, Option.Rel (Matches a.literals rt) a.records[i]? b.records[i]? := by
  obtain ⟨a, b, ha, hb, pool, len, related⟩ := Images.binary_programs (State H) (Result H) Event ok
  refine ⟨a, b, ha, hb, congrArg IBF.Tables.literals pool, len, ?_⟩
  intro i
  have h := related i
  generalize hx : a.records[i]? = x
  generalize hy : b.records[i]? = y
  rw [hx, hy] at h
  cases h with
  | none => exact .none
  | some prog => exact .some (machine_match _ rt prog)

end Flow.Machine
