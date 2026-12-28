import BodyMachine
import YieldGuards
import GuardDetails

/-! Ordinary guards in the caller of a synchronous literal block. Calls
    and interrupts remain observable. In particular, no fact about a local
    at the call site is carried over to a later read of that local. -/
namespace BlockGuards
open Flow Machine GuardFlow
open GuardIBF (depth work)

-- A scheduler may yield again only after a normal block exit. It can
-- change the caller's locals or heap, suspend with a new argument, return,
-- or raise. The external state includes captures and the suspended frame.
-- Local retry/redo and their cleanup are part of one execution of the
-- unchanged child image. A non-local jump out of this scope is unsupported.
inductive Reply (H : Type) where
  | done (out : Except (Result H) (State H))
  | enter (state : State H)

structure Driver (H : Type) where
  start : State H → Reply H
  resume : Value → State H → Reply H
  entries : State H → Nat
  interpret : IBF.Body → State H → Log H
  -- A VM control token targeting this specific synchronous invocation.
  -- Ordinary exceptions, interrupts and remote exits have no such target.
  directed : Nat → Value → State H → Option Value

variable {H : Type}

def Reply.state : Reply H → Option (State H)
  | .done _ => none
  | .enter s => some s

def Driver.finish (d : Driver H) : Log H → Reply H
  | .emit _ t => d.finish t
  | .stop (.returned v s) => d.resume v s
  | .stop r => .done (.error r)
  | .stuck _ | .limit _ => .done (.error .invalid)

-- A scheduler can supply any finite length depending on the initial
-- state. Running out of entries never returns a successful result.
def Driver.invoke (d : Driver H) (block : IBF.Body) :
    Nat → Reply H → Except (Result H) (State H)
  | _, .done result => result
  | 0, .enter _ => .error .invalid
  | n+1, .enter s => d.invoke block n (d.finish (d.interpret block s))

def Driver.next (d : Driver H) : YieldGuards.Next H :=
  fun v s => (d.resume v s).state

theorem Driver.continuation (d : Driver H) (t : Log H) :
    (d.finish t).state = YieldGuards.resume d.next t := by
  induction t with
  | emit _ _ ih => exact ih
  | stop r => cases r <;> rfl
  | limit | stuck => rfl

-- Project the actual driver after k attempts. An early exit is final,
-- even if the bound on the number of invocations is larger.
def Driver.advance (d : Driver H) (block : IBF.Body) : Reply H → Reply H
  | .done out => .done out
  | .enter s => d.finish (d.interpret block s)

def Driver.after (d : Driver H) (block : IBF.Body) (r : Reply H) : Nat → Reply H
  | 0 => r
  | k+1 => d.advance block (d.after block r k)

theorem Driver.entry (d : Driver H) (block : IBF.Body) (r : Reply H) (k : Nat) :
    (d.after block r k).state = YieldGuards.atEntry (d.interpret block) d.next r.state k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Driver.after,YieldGuards.atEntry,← ih]
    cases d.after block r k with
    | done => rfl
    | enter s => exact d.continuation (d.interpret block s)

theorem Driver.suffix (d : Driver H) (block : IBF.Body) (r : Reply H) (k n : Nat) :
    d.invoke block (k+n) r = d.invoke block n (d.after block r k) := by
  induction k generalizing n with
  | zero => simp [Driver.after]
  | succ k ih =>
    rw [Nat.succ_add,← Nat.add_succ,ih,Driver.after]
    cases d.after block r k <;> simp only [Driver.invoke,Driver.advance]

theorem Driver.abort (d : Driver H) (block : IBF.Body) (s t : State H) (e : Value)
    (n : Nat) (raised : d.finish (d.interpret block s) = .done (.error (.raised e t))) :
    d.invoke block (n+1) (.enter s) = .error (.raised e t) := by
  rw [Driver.invoke, raised, Driver.invoke]

theorem Driver.interrupted (d : Driver H) (block : IBF.Body) (r : Reply H)
    {s t : State H} {e : Value} {k : Nat} (n : Nat)
    (atK : YieldGuards.atEntry (d.interpret block) d.next r.state k = some s)
    (exit : d.finish (d.interpret block s) = .done (.error (.raised e t))) :
    d.invoke block (k+(n+1)) r = .error (.raised e t) ∧
    YieldGuards.atEntry (d.interpret block) d.next r.state (k+1) = none := by
  rw [← d.entry] at atK
  have reach : d.after block r k = .enter s := by
    cases h : d.after block r k <;> simp [h,Reply.state] at atK
    exact congrArg Reply.enter atK
  rw [d.suffix,reach,← d.entry,Driver.after,reach,Driver.advance,exit]
  exact ⟨d.abort block s t e n exit,rfl⟩

-- Reuse the repeated-yield theorem at every reachable entry, including
-- the effects preceding an exception. Equality here is for the entire
-- child log and terminal state, not its return value alone.
def History (d : Driver H) (block : IBF.Body) (s : State H) (k : Nat) :=
  let run := d.interpret block
  let entry := YieldGuards.atEntry run d.next (d.start s).state k
  (entry, entry.map run)

theorem actual (d : Driver H) (block : IBF.Body) (s : State H) (k : Nat) :
    History d block s k =
      let entry := (d.after block (d.start s) k).state
      (entry, entry.map (d.interpret block)) := by
  simp only [History,Driver.entry]

theorem visits (d : Driver H) {x y : IBF.Body}
    (same : ∀ s, d.interpret x s = d.interpret y s) (s : State H) (k : Nat) :
    History d x s k = History d y s k := by
  have eq := YieldGuards.compose (left := d.interpret x) (right := d.interpret y)
    (input := fun _ => True) (fun t _ => same t)
    d.next (d.start s).state (fun _ _ _ => trivial) k
  exact Prod.ext eq.1 eq.2

theorem invoke_eq (d : Driver H) {x y : IBF.Body}
    (same : ∀ s, d.interpret x s = d.interpret y s) (n : Nat) (r : Reply H) :
    d.invoke x n r = d.invoke y n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | done => rfl
    | enter s => rw [Driver.invoke, Driver.invoke, same, ih]

-- Record the whole VM call label, including its child operand and event
-- mask. A continuation is local to one parent image and can move.
structure Dispatch where
  name : String
  mid : Nat
  event : Nat
  child : Nat
  catches : Bool
  deriving DecidableEq

def Dispatch.label (c : Dispatch) : Label :=
  ⟨"send", c.event, [.call (c.mid+1) 4 0 [], .word (c.child+1)]⟩

def locate (p : Pool) (g : Graph) (f : IBF.Frame) : Option (Nat × Dispatch) := do
  let [(pc,n)] := g.filter (fun row => row.2.label.opcode == "send") | none
  let [.call (mid+1) 4 0 [], .word (child+1)] := n.label.operands | none
  let name ← Site.sym p mid
  guard (!name.isEmpty && !name.contains ':')
  return (pc,⟨name,mid,n.label.event,child,!f.handlers.isEmpty⟩)

-- Rethrow, retry, redo. Do not let a break or a non-local return
-- pass as an ordinary exception from an opaque primitive. The same
-- restriction applies to the child's rescue and ensure images.
def localExit (catches : Bool) (op : Site.Op) : Bool :=
  match op.label.opcode, op.label.operands with
  | "throw", [.word kind] => [0,4,5].contains kind || (catches && kind == 2)
  | "throw", _ | "invokeblock", _ | "invokesuper", _ => false
  | "send", _ => false
  | _, _ => true

def safeChild (a : IBF.Raw) (catches : Bool) (child : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 => Id.run do
    let some b := a.records[child]? | return false
    let some decoded := Site.program (Array.range a.literals.size) b | return false
    if !decoded.code.all (localExit catches) then return false
    let some rows := Site.Exec.table b.frame.handlers.toList | return false
    for h in rows.eraseDups do
      if h.child == 0 then
        if ![7,11,13].contains h.kind then return false
        continue
      if ![3,5].contains h.kind || h.child ≤ child+1 then return false
      let some nested := a.records[h.child-1]? | return false
      if nested.frame.metadata[11]? != some (child+1) then return false
      let expected := if h.kind == 3 then 4 else 5
      if nested.frame.metadata[0]? != some expected then return false
    for id in (rows.map (·.child)).eraseDups do
      if id > 0 && !safeChild a catches (id-1) fuel then return false
    return true

-- A protected send can have exactly one break row. PC-1 is the
-- non-raising putself. The catch ends at the same word as normal
-- fallthrough. There is one live operand below the receiver of send.
def Dispatch.table (c : Dispatch) (pc : Nat) : Array Nat :=
  if c.catches then #[c.child+1,9,pc-1,pc+3,pc+3,1] else #[]

theorem Dispatch.target {c : Dispatch} (has : c.catches = true) (pc : Nat) :
    Site.Exec.table (c.table pc).toList =
      some [⟨c.child+1,9,pc-1,pc+3,pc+3,1⟩] ∧
      (pc-1 < pc+3 ∧ pc+3 ≤ pc+3) := by
  simp [Dispatch.table,has,Site.Exec.table]
  omega

-- A directed break resumes with its payload above the suspended
-- operand. Restore only the stack prefix, never captured locals or H.
def recover (d : Driver H) (c : Dispatch) (saved : State H) :
    Except (Result H) (State H) → Except (Result H) (State H)
  | .error (.raised e t) =>
    match c.catches, d.directed c.child e t, saved.stack with
    | true, some v, [_,x] => .ok {t with stack := [v,x], self := saved.self}
    | _, _, _ => .error (.raised e t)
  | out => out

theorem directed_break (d : Driver H) (c : Dispatch) (saved t : State H)
    (has : c.catches = true) {e v self x : Value} (active : d.directed c.child e t = some v)
    (stack : saved.stack = [self,x]) :
    recover d c saved (.error (.raised e t)) = .ok {t with stack := [v,x], self := saved.self} := by
  simp [recover,has,active,stack]

theorem propagate (d : Driver H) (c : Dispatch) (saved t : State H) {e : Value}
    (ordinary : d.directed c.child e t = none) :
    recover d c saved (.error (.raised e t)) = .error (.raised e t) := by
  cases h : c.catches <;> simp [recover,h,ordinary]

def install (rt : Runtime H) (c : Dispatch) (d : Driver H) (block : IBF.Body) : Runtime H :=
  {rt with primitive := fun pool l s =>
    if l = c.label then recover d c s (d.invoke block (d.entries s) (d.start s))
    else rt.primitive pool l s}

theorem runtime_eq (rt : Runtime H) (c : Dispatch) (d : Driver H) {x y : IBF.Body}
    (same : ∀ s, d.interpret x s = d.interpret y s) :
    install rt c d x = install rt c d y := by
  have eq : d.invoke x = d.invoke y := funext fun n => funext (invoke_eq d same n)
  simp only [install,eq]

-- Specialize the polymorphic world to keep the actual block entries,
-- including the complete child trace on a failing attempt. An ordinary
-- primitive cannot inspect, forge, or erase previous entries.
abbrev Entries (H : Type) := List (State H × Log H)

def Driver.entriesAt (d : Driver H) (block : IBF.Body) (s : State H) : Entries H :=
  (List.range (d.entries s)).filterMap fun k =>
    ((d.after block (d.start s) k).state).map fun input => (input,d.interpret block input)

theorem Driver.recorded (d : Driver H) (block : IBF.Body) (s input : State H) (log : Log H) :
    (input,log) ∈ d.entriesAt block s ↔
    ∃ k, k < d.entries s ∧ History d block s k = (some input,some log) := by
  simp only [entriesAt,List.mem_filterMap,List.mem_range,actual]
  apply exists_congr
  intro k
  cases (d.after block (d.start s) k).state <;> simp

abbrev Recorded (H : Type) := H × Entries H

def mapState {K : Type} (f : H → K) (s : State H) : State K := {s with world := f s.world}

def record (prior : Entries H) : Except (Result H) (State H) →
    Except (Result (Recorded H)) (State (Recorded H))
  | .ok t => .ok (mapState (·,prior) t)
  | .error (.raised e t) => .error (.raised e (mapState (·,prior) t))
  | .error (.returned v t) => .error (.returned v (mapState (·,prior) t))
  | .error .invalid => .error .invalid

def observe (rt : Runtime H) (c : Dispatch) (d : Driver H) (block : IBF.Body) :
    Runtime (Recorded H) :=
  let base := install rt c d block
  {primitive := fun p l s =>
    let plain := mapState Prod.fst s
    let log := if l = c.label then s.world.2 ++ d.entriesAt block plain else s.world.2
    record log (base.primitive p l plain)
   interrupt := fun s => record s.world.2 (base.interrupt (mapState Prod.fst s))}

def setup (g : Graph) (pc : Nat) : Bool :=
  match g.lookup (pc-1) with
  | some ⟨⟨"putself",_,[]⟩,[target]⟩ => pc > 0 && pc == target
  | _ => false

-- The actual lookup and the parent link are checked independently of
-- the search above. Each captured ID must be a local of this method.
abbrev Link (a : IBF.Raw) (i : Nat) (parent block : IBF.Body)
    (g : Graph) (pc : Nat) (c : Dispatch) :=
  a.records[i]? = some parent ∧ i < c.child ∧ a.records[c.child]? = some block ∧
  parent.frame.metadata[0]? = some 1 ∧ block.frame.metadata[0]? = some 2 ∧
  block.frame.metadata[1]? = some 0 ∧ block.frame.metadata[2]? = some 0 ∧
  block.frame.optional.isEmpty = true ∧
  block.frame.metadata[11]? = some (i+1) ∧
  block.frame.captures.all (fun entry => parent.frame.locals.contains entry.1) = true ∧
  Site.sym a.literals c.mid = some c.name ∧
  g.lookup pc = some ⟨c.label, [pc+3]⟩ ∧ setup g pc = true ∧
  parent.frame.optional.isEmpty = true ∧ parent.frame.handlers = c.table pc ∧
  safeChild a c.catches c.child 32 = true

-- The common runtime may change *any* slot on a normal return, including
-- the suspended operand. The two sides still agree. Installing the
-- synchronous driver specializes this statement to matching block logs.
def Agreement (p : Pool) (x y : IBF.Body) :=
  ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
    ∀ {H : Type} (rt : Runtime H) (s : State H) (n m : Nat),
      Facts.Allocations p rt → 2*depth < n → 2*depth < m →
      project (Linear.execute xs (step p rt) n (some 0) s) =
      project (Linear.execute ys (step p rt) m (some 0) s)

theorem compose {p : Pool} {x y : IBF.Body} (agrees : Agreement p x y)
    (rt : Runtime H) (c : Dispatch) (d : Driver H) {u v : IBF.Body}
    (same : ∀ s, d.interpret u s = d.interpret v s)
    (alloc : Facts.Allocations p (install rt c d u)) :
    (∀ s k, History d u s k = History d v s k) ∧
    ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
      ∀ s n m, 2*depth < n → 2*depth < m →
      effects (Linear.execute xs (step p (install rt c d u)) n (some 0) s) =
      effects (Linear.execute ys (step p (install rt c d v)) m (some 0) s) := by
  obtain ⟨xs,ys,px,py,eq⟩ := agrees
  refine ⟨visits d same,xs,ys,px,py,?_⟩
  intro s n m en em
  rw [← runtime_eq rt c d same,← effects_project,← effects_project (Linear.execute ys _ _ _ _),
      eq _ s n m alloc en em]

structure Match where
  record : Nat
  pcBefore : Nat
  pcAfter : Nat
  dispatch : Dispatch

def Certificate (args : List String) (a b : IBF.Raw) (hit : Match) :=
  ∃ x y block g h,
    a.literals = b.literals ∧ a.records.set hit.record y = b.records ∧ x ≠ y ∧
    ("sync-yield:" ++ hit.dispatch.name) ∈ args ∧
    GuardIBF.frames {x.frame with handlers := y.frame.handlers} y.frame ∧
    Linear.blockGraph x = some g ∧ Linear.blockGraph y = some h ∧
    Link a hit.record x block g hit.pcBefore hit.dispatch ∧
    Link b hit.record y block h hit.pcAfter hit.dispatch ∧
    Agreement a.literals x y

def check (args : List String) (a b : IBF.Raw) :
    Option {hit : Match // Certificate args a b hit} := do
  let some i := (a.records.zip b.records).findIdx? (fun pair => decide (pair.1 ≠ pair.2)) | none
  let x ← a.records[i]?
  let y ← b.records[i]?
  match hg : Linear.blockGraph x, hh : Linear.blockGraph y with
  | some g, some h =>
    let (pc,c) ← locate a.literals g x.frame
    let (after,d) ← locate b.literals h y.frame
    guard (c = d)
    let block ← a.records[c.child]?
    if ok : a.literals = b.literals ∧ a.records.set i y = b.records ∧ x ≠ y ∧
        ("sync-yield:" ++ c.name) ∈ args ∧
        GuardIBF.frames {x.frame with handlers := y.frame.handlers} y.frame ∧
        Link a i x block g pc c ∧ Link b i y block h after c then
      if wf : wellFormed g ∧ wellFormed h then
        let result ← walk a.literals g h depth work {} 0 0
        return ⟨⟨i,pc,after,c⟩,by
          obtain ⟨pool,others,changed,scope,frames,left,right⟩ := ok
          obtain ⟨xs,ix,lg⟩ := Linear.block_program hg (shape.mp wf.1)
          obtain ⟨ys,iy,lh⟩ := Linear.block_program hh (shape.mp wf.2)
          refine ⟨x,y,block,g,h,pool,others,changed,scope,frames,hg,hh,left,right,
            xs,ys,ix,iy,?_⟩
          intro H rt s n m alloc en em
          rw [Linear.simulation lg,Linear.simulation lh]
          exact result.property _ alloc s (Facts.empty s) n m en em⟩
    none
  | _,_ => none

def verify (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  return (check args a b).map fun _ => 1

theorem binary {args : List String} {left right : IBF.Input} {n : Nat}
    (yes : verify args left right = .ok (some n)) :
    n = 1 ∧ ∃ a b hit, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      Certificate args a b hit := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [verify,hl,hr,bind,Except.bind,pure,Except.pure] at yes
  rename_i a b
  cases h : check args a b with
  | none => simp [h] at yes
  | some proof =>
    simp [h] at yes
    exact ⟨by omega,a,b,proof.val,rfl,rfl,proof.property⟩

-- Use the very same child reached from both parent images. This also
-- specializes the parent simulation to a runtime which retains a log
-- of every entry in the terminal state, on both return and exception.
theorem binary_effects {args : List String} {left right : IBF.Input} {count : Nat}
    (yes : verify args left right = .ok (some count)) :
    ∃ a b hit x y block g h xs ys,
      IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧ Certificate args a b hit ∧
      Link a hit.record x block g hit.pcBefore hit.dispatch ∧
      Link b hit.record y block h hit.pcAfter hit.dispatch ∧
      Linear.Program x xs ∧ Linear.Program y ys ∧
      ∀ {H : Type} (rt : Runtime H) (d : Driver H),
        let runtime := observe rt hit.dispatch d block
        Facts.Allocations a.literals runtime →
        ∀ s n m, 2*depth < n → 2*depth < m →
        effects (Linear.execute xs (step a.literals runtime) n (some 0) s) =
        effects (Linear.execute ys (step b.literals runtime) m (some 0) s) := by
  obtain ⟨_,a,b,hit,hl,hr,cert⟩ := binary yes
  have saved := cert
  obtain ⟨x,y,block,g,h,pool,_,_,_,_,_,_,l,r,xs,ys,px,py,agree⟩ := cert
  refine ⟨a,b,hit,x,y,block,g,h,xs,ys,hl,hr,saved,l,r,px,py,?_⟩
  intro H rt d runtime alloc s n m en em
  rw [← pool,← effects_project,← effects_project (Linear.execute ys _ _ _ _),
    agree runtime s n m alloc en em]

open Lean (Json toJson)

-- A second pass records the guard path for diagnostics only.
def details (args : List String) (a b : IBF.Raw) : Option Json := do
  let hit := (← check args a b).val
  let c := hit.dispatch
  let x ← a.records[hit.record]?
  let y ← b.records[hit.record]?
  let child ← a.records[c.child]?
  let mut captures := #[]
  for (id,flags) in child.frame.captures do
    let j ← x.frame.locals.findIdx? (· == id)
    let name ← Site.sym a.literals id
    captures := captures.push <| Json.mkObj [("name",toJson name),("flags",toJson flags),
      ("slot",toJson (x.frame.locals.size-1-j))]
  let g ← Linear.blockGraph x
  let h ← Linear.blockGraph y
  let path := GuardFlow.Path.start false a.literals
  let checked ← GuardFlow.inspect false a.literals g h depth work {} 0 0 (some path)
  let mut space := work
  let mut facts := #[]
  for m in checked.val.facts do
    let cost := m.path.length + 1
    guard (cost ≤ space)
    space := space - cost
    facts := facts.push (GuardDetails.detail hit.record m)
  return Json.mkObj [("record",toJson hit.record),("subject",toJson c.name),
    ("requires",toJson ["sync-yield:" ++ c.name]),("child",toJson c.child),
    ("pcBefore",toJson hit.pcBefore),("pcAfter",toJson hit.pcAfter),
    ("resumeBefore",toJson (hit.pcBefore+3)),("resumeAfter",toJson (hit.pcAfter+3)),
    ("catchesBreak",toJson c.catches),("flags",toJson 4),("argc",toJson 0),
    ("captures",toJson captures),("facts",toJson facts)]

end BlockGuards
