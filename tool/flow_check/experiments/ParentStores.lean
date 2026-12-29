import FrameMachine
import experiments.Observation

/-! Probe the gap between writing a captured slot and an arbitrary host
    service. These checks do not enable a rewrite in the CLI. -/
namespace ParentStores
open Flow Flow.Machine Site Site.Exec

structure Transfer where
  source : Nat
  target : Nat
  value : Value

def read (t : Transfer) := word "getlocal_WC_0" (t.source + 3)
def write (t : Transfer) := word "setlocal_WC_1" (t.target + 3)
def reverseTop (n : Nat) := word "opt_reverse" n
def before (xs : List Transfer) :=
  xs.map read ++ [reverseTop xs.length] ++ xs.map write
def after (xs : List Transfer) :=
  xs.flatMap fun t => [read t, write t]

variable {H : Type} (p : Machine.Pool) (vm : Runtime H)

-- The new local semantics is an experiment. A store consumes one value,
-- always returns and can update the world (including a log of writes).
-- It cannot observe the caller's remaining stack, mutate the child
-- locals or interrupt the fragment.
abbrev Update (H : Type) := H → Nat → Value → H

def install (change : Update H) : Runtime H :=
  {vm with primitive := fun pool l s =>
    match l, s.stack with
    | ⟨"setlocal_WC_1",0,[.word (n+3)]⟩, v :: tail =>
      .ok {s with world := change s.world n v, stack := tail}
    | _, _ => vm.primitive pool l s}

def valid (locals : Array Value) (xs : List Transfer) :=
  ∀ t ∈ xs, locals[t.source]? = some t.value

variable (change : Update H) (log : History)

private theorem load (t : Transfer) (s : State H)
    (ok : s.locals[t.source]? = some t.value) :
    scalar p vm (read t) (.live s log) = .live {s with stack := t.value :: s.stack} log := by
  simp [read,word,scalar,step,advance,localSlot,ok,record]
  rw [if_neg (by omega)]

private theorem store (t : Transfer) (s : State H) :
    scalar p (install vm change) (write t) (.live {s with stack := t.value :: s.stack} log) =
      .live {s with world := change s.world t.target t.value} log := by
  rfl

theorem loads (xs : List Transfer) (s : State H) (ok : valid s.locals xs) :
    along p vm (xs.map read) (.live s log) =
      .live {s with stack := (xs.map Transfer.value).reverse ++ s.stack} log := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [valid,List.forall_mem_cons] at ok
    simp only [List.map_cons,along,List.foldl_cons,load p vm log t s ok.1]
    simpa [along] using ih {s with stack := t.value :: s.stack} ok.2

theorem flip (vs : List Value) (s : State H) :
    scalar p vm (reverseTop vs.length) (.live {s with stack := vs.reverse ++ s.stack} log) =
      .live {s with stack := vs ++ s.stack} log := by
  simp [scalar,step,advance,reverseTop,word,record]

def put (w : H) (t : Transfer) := change w t.target t.value

theorem stores (xs : List Transfer) (s : State H) :
    along p (install vm change) (xs.map write)
      (.live {s with stack := xs.map Transfer.value ++ s.stack} log) =
    .live {s with world := xs.foldl (put change) s.world} log := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    let current := {s with stack := ts.map Transfer.value ++ s.stack}
    have step := store p vm change log t current
    simp only [List.map_cons,List.cons_append,along,List.foldl_cons]
    unfold current at step
    rw [step]
    exact ih {s with world := put change s.world t}

theorem interleaved (xs : List Transfer) (s : State H) (ok : valid s.locals xs) :
    along p (install vm change) (after xs) (.live s log) =
      .live {s with world := xs.foldl (put change) s.world} log := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [valid,List.forall_mem_cons] at ok
    simp only [after,List.flatMap_cons,List.cons_append,List.nil_append,along,List.foldl_cons]
    rw [load p _ log _ s ok.1,store]
    exact ih {s with world := put change s.world t} ok.2

-- The two exit states agree for any incoming stack, history and world,
-- including any ordered log accumulated by the chosen update function.
theorem same (xs : List Transfer) (s : State H) (ok : valid s.locals xs) :
    along p (install vm change) (before xs) (.live s log) =
    along p (install vm change) (after xs) (.live s log) := by
  have rev := flip p (install vm change) log (xs.map Transfer.value) s
  rw [List.length_map] at rev
  rw [interleaved p vm change log xs s ok]
  simp only [before,along,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have start := loads p (install vm change) log xs s ok
  unfold along at start
  rw [start,rev]
  exact stores p vm change log xs s

-- The current Frames.Journal records a visit for every operation
-- outside localOp, including both the reversal and each parent store.
-- Even the list of recorded labels is different.
def observed (code : List Label) := code.filter fun l => !Frames.localOp l

theorem visits (xs : List Transfer) :
    observed (before xs) = reverseTop xs.length :: xs.map write ∧
    observed (after xs) = xs.map write := by
  have inputs : observed (xs.map read) = [] := by
    induction xs with
    | nil => rfl
    | cons t ts ih => exact ih
  have outputs : observed (xs.map write) = xs.map write := by
    clear inputs
    induction xs with
    | nil => rfl
    | cons t ts ih => exact congrArg (List.cons (write t)) ih
  constructor
  · simp only [before,observed,List.filter_append]
    unfold observed at inputs outputs
    rw [inputs,outputs]
    rfl
  · clear inputs outputs
    induction xs with
    | nil => rfl
    | cons t ts ih => exact congrArg (List.cons (write t)) ih

theorem different (xs : List Transfer) : observed (before xs) ≠ observed (after xs) := by
  rw [(visits xs).1,(visits xs).2]
  intro eq
  have := congrArg List.length eq
  simp at this

-- EP[-5], EP[-4], EP[-3] in the block and its lexical parent.
def copies (k v kn : Value) : List Transfer :=
  [⟨2,2,k⟩,⟨1,1,v⟩,⟨0,0,kn⟩]

abbrev Writes := List (Nat × Value)

theorem ordered (k v kn : Value) (rt : Runtime Writes) (earlier : Writes)
    (tail : List Value) (self : Value) :
    let s : State Writes := ⟨tail,#[kn,v,k],self,earlier⟩
    let update := fun (h : Writes) n u => (n,u) :: h
    let run := fun code => along p (install rt update) code (.live s log)
    let result := Batch.live {s with world := (0,kn) :: (1,v) :: (2,k) :: earlier} log
    run (before (copies k v kn)) = result ∧ run (after (copies k v kn)) = result := by
  let s : State Writes := ⟨tail,#[kn,v,k],self,earlier⟩
  have ok : valid s.locals (copies k v kn) := by
    simp [valid,copies,s]
  refine ⟨?_,rfl⟩
  exact (same p rt (fun h n u => (n,u)::h) log _ s ok).trans rfl

-- A service allowed by Runtime can inspect the entire operand
-- stack. Using exactly the same service on both sides is insufficient.
def inspecting : Runtime (List Nat) where
  primitive _ _ s := .ok {s with stack := s.stack.tail, world := s.stack.length :: s.world}
  interrupt := .ok

theorem differentStacks (k v kn : Value) :
    let start : State (List Nat) := ⟨[],#[kn,v,k],.nil,[]⟩
    let run := fun code => along p inspecting code (.live start log)
    run (before (copies k v kn)) = .live {start with world := [1,2,3]} log ∧
    run (after (copies k v kn)) = .live {start with world := [1,1,1]} log := by
  constructor <;> rfl

-- A store that can change a future source invalidates the argument.
-- Record each write and overwrite v after saving canon. The two
-- programs then choose different inputs for the second store.
def interfering : Runtime Writes where
  primitive _ l s := match l, s.stack with
    | ⟨"setlocal_WC_1",0,[.word (n+3)]⟩, u :: rest =>
      .ok {s with stack := rest, world := (n,u) :: s.world,
                  locals := if n == 2 then s.locals.setIfInBounds 1 .nil else s.locals}
    | _, _ => .error .invalid
  interrupt := .ok

theorem differentReads (k kn : Value) :
    let original := copies k (.ref 0) kn
    let start : State Writes := ⟨[],#[kn,.ref 0,k],.nil,[]⟩
    let run := fun code => along p interfering code (.live start log)
    run (before original) ≠ run (after original) := by
  dsimp only
  intro eq
  have want : Batch.live (⟨[],#[kn,.nil,k],.nil,[(0,kn),(1,.ref 0),(2,k)]⟩ : State Writes) log =
              Batch.live (⟨[],#[kn,.nil,k],.nil,[(0,kn),(1,.nil),(2,k)]⟩ : State Writes) log := eq
  cases want

-- Read the actual optparse fixture. The index, instruction offset,
-- slots and exits are checked here only to identify this experiment.
-- This is not a whole-image equivalence check or a rewrite rule.
structure Window where
  code : List Label
  lines : List Bool
  deriving DecidableEq

def fragment (input : IBF.Input) (pc n : Nat) : Option Window := do
  let .ok raw := IBF.decode input | none
  let block ← raw.records[199]?
  let b ← decodeBody true (Array.range raw.literals.size) block
  let some (owner+1) := b.frame.metadata[11]? | none
  let outer ← raw.records[owner]?
  guard (owner == 107 && b.frame.handlers.isEmpty)
  let names := fun (xs : Array Nat) => xs.mapM (fun i => raw.literals[i]?)
  guard ((← names b.frame.locals) == #["k","v","kn"].map symbol)
  guard ((← names outer.frame.locals) == #["key","icase","pat","candidates","canon","sw","cn"].map symbol)
  let lines ← raw.events[199]?
  let ops := b.code.extract 19 (19+n)
  guard ((← ops[0]?).pc == pc && ops.size == n && lines.size == b.code.size)
  let exit ← b.code[19+n]?
  guard (exit.label == plain "putnil" && (← b.code[20+n]?).label.opcode == "leave")
  guard (b.code.all fun op => op.dest.all fun dst => dst ≤ pc || exit.pc ≤ dst)
  return ⟨ops.toList.map Op.label,(lines.extract 19 (19+n)).toList⟩

def original : Window := ⟨before (copies .nil .nil .nil), [true,false,false,false,false,false,false]⟩
def separated (multiline : Bool) : Window :=
  ⟨after (copies .nil .nil .nil), [true,false,multiline,false,multiline,false]⟩

-- The matched labels determine both runs for any three input values.
-- Line events are checked separately and are absent from the execution
-- model in `same`. They are not silently assumed equal.
theorem checked {left right : IBF.Input} {pc : Nat} {split : Bool}
    (l : fragment left pc 7 = some original)
    (r : fragment right pc 6 = some (separated split))
    (k v kn : Value) (tail : List Value) (self : Value) (w : H) :
    ∃ a b, fragment left pc 7 = some a ∧ fragment right pc 6 = some b ∧
      observed a.code ≠ observed b.code ∧
      a.lines.count true = 1 ∧ b.lines.count true = (if split then 3 else 1) ∧
      let s : State H := ⟨tail,#[kn,v,k],self,w⟩
      along p (install vm change) a.code (.live s log) =
      along p (install vm change) b.code (.live s log) := by
  refine ⟨original,separated split,l,r,different (copies .nil .nil .nil),rfl,?_,?_⟩
  · cases split <;> rfl
  · let s : State H := ⟨tail,#[kn,v,k],self,w⟩
    have ok : valid s.locals (copies k v kn) := by simp [s,valid,copies]
    exact same p vm change log (copies k v kn) s ok

#print axioms same
#print axioms ordered
#print axioms different
#print axioms differentStacks
#print axioms differentReads
#print axioms checked
end ParentStores

open ParentStores in
def main (args : List String) : IO Unit := do
  let [pc, left, right, joined, wrong] := args | throw <| IO.userError "expected PC and four IBF files"
  let some offset := pc.toNat? | throw <| IO.userError "invalid PC"
  unless fragment (← Observation.input left) offset 7 == some original do
    throw <| IO.userError "parallel assignment"
  unless fragment (← Observation.input right) offset 6 == some (separated true) do
    throw <| IO.userError "split assignment"
  unless fragment (← Observation.input joined) offset 6 == some (separated false) do
    throw <| IO.userError "same-line assignment"
  let some other := fragment (← Observation.input wrong) offset 6 | throw <| IO.userError "missing negative control"
  unless other == {separated true with code := (separated true).code.set 2 (Site.word "getlocal_WC_0" 3)} do
    throw <| IO.userError "expected kn instead of v"
  if other == separated true then throw <| IO.userError "missed changed source"
  IO.println "checked assignment windows"
