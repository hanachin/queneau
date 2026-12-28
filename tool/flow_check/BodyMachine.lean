import BodySteps
import SiteMeaning

/-! Execution at the word PCs in a Site image. Neither a partition of
    the code nor a rewrite certificate is an input to the interpreter. -/
namespace Site.Exec
open Flow Flow.Machine

structure Handler where
  child : Nat
  kind : Nat
  start : Nat
  stop : Nat
  cont : Nat
  sp : Nat
  deriving DecidableEq, Repr

def table : List Nat → Option (List Handler)
  | [] => some []
  | i :: k :: a :: b :: c :: d :: rest =>
    (table rest).map (⟨i,k,a,b,c,d⟩ :: ·)
  | _ => none

-- MRI tests the saved PC *after* the instruction, also on rethrow.
def active (b : Body) (pc : Nat) : List Handler :=
  ((table b.frame.handlers.toList).getD []).filter fun h => h.start < pc && pc ≤ h.stop

theorem reversed_inactive (b : Body) (pc : Nat) {h : Handler} (rev : h.stop < h.start) :
    h ∉ active b pc := by
  intro mem
  have test := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at test
  omega

def fetch (b : Body) (pc : Nat) : Option Op := b.code.find? (·.pc == pc)

def nextPC (op : Op) : Nat :=
  op.pc + 1 + op.label.operands.length + (if op.dest.isSome then 1 else 0)

-- Runtime tokens include non-local exits. The caller identifies the
-- target frame. A remote retry or break can run ensure, but cannot
-- resume at a local retry or break row.
inductive Reason where
  | error | retry | brk | redo | next | escaping
  deriving DecidableEq, Repr

def catches (why : Reason) (h : Handler) : Bool :=
  h.kind == 5 || match why with
    | .error => h.kind == 3
    | .retry => h.kind == 7
    | .brk => h.kind == 9
    | .redo => h.kind == 11
    | .next => h.kind == 13
    | .escaping => false

-- Calls to other frames are parameters. H includes the heap, captured
-- environments, pending exceptions and an ordered history of effects.
-- No callback sees physical PCs or the choice of a rewrite.
structure Services (H : Type) where
  vm : Runtime H
  reason : Value → State H → Reason
  payload : Value → State H → Value
  child : Nat → Value → State H → Result H
  pop : Value → State H → Result H

inductive Mark where
  | poll (input : List Value)
  | handler (kind child sp : Nat) (token : Value) (saved : List Value)
  | unwind (token : Value)
  | call (caller callee methodId : Nat) (receiver : Value) (arguments : List Value)
  deriving DecidableEq, Repr

abbrev History := List Mark

-- Reverse chronological history. Exceptional transfers get a separate
-- step so an exception raised by a handler can trigger another lookup.
inductive Place (H : Type) where
  | pc (word : Nat) (s : State H)
  | trap (rows : List Handler) (token : Value) (s : State H)
  | done (r : Result H)

structure Cursor (H : Type) where
  place : Place H
  history : History

variable {H : Type} (p : Pool) (rt : Services H) (b : Body)

def finish (rows : List Handler) (log : History) : Result H → Cursor H
  | .raised v s => ⟨.trap rows v s, log⟩
  | r => ⟨.done r, log⟩

def record (log : History) (e : Event) :=
  if e.poll then Mark.poll e.stack :: log else log

def action (op : Op) (log : History) : Move H → Cursor H
  | .stop r => finish (active b (nextPC op)) log r
  | .take k s =>
    let dst := if k == 0 then op.dest.getD (nextPC op) else nextPC op
    ⟨.pc dst s, log⟩

-- compile.c subtracts the incoming result slot from rescue but not
-- ensure. When control exits without a value, ensure can reserve one
-- uninitialised word. Never fabricate a Ruby value in that word.
def depthOK (h : Handler) (n : Nat) :=
  h.sp ≤ n || (h.kind == 5 && h.sp == n+1)

def handle (h : Handler) (v : Value) (s : State H) (log : History) : Cursor H :=
  let base := s.stack.drop (s.stack.length - h.sp)
  let log' := Mark.handler h.kind h.child h.sp v base :: log
  if !depthOK h s.stack.length then ⟨.done .invalid,log'⟩
  else if h.kind == 3 || h.kind == 5 then
    match rt.child h.child v {s with stack := base} with
    | .returned value t =>
      if h.sp > s.stack.length then ⟨.done .invalid,log'⟩
      else ⟨.pc h.cont {t with stack := value :: base}, log'⟩
    | other => finish (active b h.cont) log' other
  else
    let stack := if h.kind == 7 then s.stack else
      if h.kind == 11 then base else rt.payload v s :: base
    ⟨.pc h.cont {s with stack}, log'⟩

def tick : Cursor H → Cursor H
  | ⟨.done r,log⟩ => ⟨.done r,log⟩
  | ⟨.trap rows v s,log⟩ =>
    match rows.find? (catches (rt.reason v s)) with
    | none => ⟨.done (rt.pop v s), .unwind v :: log⟩
    | some h => handle rt b h v s log
  | ⟨.pc pc s,log⟩ =>
    match fetch b pc with
    | none => ⟨.done .invalid,log⟩
    | some op =>
      let out := step p rt.vm op.label s
      action b op (record log out.1) out.2

-- n is a time index, never a bound for accepting a comparison.
abbrev atTime := walk (tick p rt b)

def Reaches (entry c : Cursor H) := ∃ n, atTime p rt b n entry = c

def Returns (entry : Cursor H) (r : Result H) (log : History) :=
  Reaches p rt b entry ⟨.done r,log⟩

def Diverges (entry : Cursor H) :=
  ∀ r log, ¬Returns p rt b entry r log

def Valid (entry : Cursor H) :=
  ∀ log, ¬Returns p rt b entry .invalid log

-- Every finite prefix, including one observed part way through a
-- non-terminating execution. Histories store the newest event first.
def Observes (entry : Cursor H) (events : List Mark) :=
  ∃ n, events.reverse <:+ (atTime p rt b n entry).history

end Site.Exec
