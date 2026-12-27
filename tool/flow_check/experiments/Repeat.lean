import experiments.Nested

/-! One round starts at a block body and ends at its next entry or at
    the method outcome. No guessed iteration bound enters the proof. -/
namespace Repeat
open Flow.Machine Contexts
open Nested (Reason Result Layer)
open Handlers (Region)

inductive Restart where
  | retry | redo
  deriving DecidableEq

inductive Form where
  | bare | always | guarded
  deriving DecidableEq

structure Rule where
  jump : Restart
  form : Form
  deriving DecidableEq

structure Clause where
  layer : Layer
  rule : Option Rule
  deriving DecidableEq

structure Scope where
  clauses : List Clause
  visit : String
  finish : Nat
  header : Option Nat
  deriving DecidableEq

def Scope.layout (s : Scope) : Nested.Scope := ⟨s.clauses.map (·.layer),s.visit,s.finish⟩
-- With a leading redo guard, the block starts at the guard and the
-- rescue ranges start after it. retry resumes at the latter PC.
def Scope.first (s : Scope) := if s.header.isSome then 1 else Nested.origin s.layout.layers
def Scope.base (s : Scope) := if s.header.isSome then 9 else s.first
def Scope.table (s : Scope) (n : Nat) := Nested.tableAt s.layout.layers n s.base s.first

abbrev Program := Handlers.Protected Scope

-- A new yield installs block arguments and locals. Restarts keep the
-- current block frame and never ask the yielding method for arguments.
inductive Request (W E : Type) where
  | yieldTo (w : W)
  | stop (out : Outcome W E)

inductive State (W E : Type) where
  | entry (fromJump : Option Restart) (w : W)
  | done (out : Outcome W E)

inductive Pending (W E : Type) where
  | out (value : Result W E)
  | jump (kind : Restart) (w : W)

structure Runtime (W E : Type) where
  vm : Nested.Runtime W E
  visit : String → Option Value → W → Request W E
  enter : Option Restart → W → W
  header : Nat → W → Outcome W E
  headerPoll : Option Value → W → Except (E × W) W
  skip : E → Value → W → Except (E × W) W
  popJump : Nested.Frame E → Restart → W → Except (E × W) W

variable {W E : Type} (r : Runtime W E)

-- TAG_RETRY targets this rescue's parent. The retry row wins over
-- the same layer's ensure only for retry. redo passes through ensure.
def restartLookup (k : Restart) (ls : List Layer) (n pc : Nat) :=
  (Nested.rowsAt ls n).find? fun e =>
    decide (e.start < pc ∧ pc ≤ e.stop) && match e.target with
      | .retry => k == .retry
      | .cleanup _ => true
      | .recover _ => false

theorem retry_target (l : Layer) (ls : List Layer) (n : Nat) :
    restartLookup .retry (l::ls) n (n+1) = some ⟨.retry,n,n+1,0,0⟩ := by
  simp [restartLookup,Nested.rowsAt]

-- Even when a leading guard moves the protected start, the retry
-- row restores that start with an empty stack.
theorem retry_relocated (l : Layer) (ls : List Layer) (n base : Nat) :
    (restartLookup .retry (l::ls) n (n+1)).map (Nested.relocate base) =
      some ⟨.retry,base+n,base+(n+1),base,0⟩ := by
  simp [retry_target,Nested.relocate]

theorem redo_cleanup (l : Layer) (ls : List Layer) (n : Nat) :
    restartLookup .redo (l::ls) n (n+1) = some ⟨.cleanup l.cleanup,0,n+1,l.cont n,1⟩ := by
  simp [restartLookup,Nested.rowsAt]

-- After the last cleanup the block PC is on the inclusive end of
-- the redo range. Skip the six words for next, then read the redo
-- row (no child, tag 11, start, stop, continuation, empty stack).
def redoTarget (raw : Array Nat) (pc : Nat) : Option Nat := do
  let _::_::_::_::_::_::0::dest::stop::start::11::0::_ := raw.toList.reverse | none
  guard (start < pc ∧ pc ≤ stop)
  return dest

def lastPC (ls : List Layer) (n : Nat) := ls.foldl (fun pc l => l.cont pc) n

open Nested (lookup tableAt past_cleanup) in
theorem redo_target (ls : List Layer) {n first base : Nat} (le : first ≤ base) (pos : 0 < n) :
    lookup ls n (lastPC ls n) false = none ∧
    redoTarget (tableAt ls n base first) (base + lastPC ls n) = some first := by
  have hit (layers : List Layer) (m : Nat) :
      m ≤ lastPC layers m ∧ lookup layers m (lastPC layers m) false = none := by
    induction layers generalizing m with
    | nil => exact ⟨Nat.le_refl _,rfl⟩
    | cons l tail ih =>
      obtain ⟨h,eq⟩ := ih (l.cont m)
      have z : m+1 < l.cont m := by unfold Layer.cont; omega
      exact ⟨Nat.le_trans (by omega) h,(past_cleanup l tail (Nat.lt_of_lt_of_le z h) false).trans eq⟩
  obtain ⟨h,eq⟩ := hit ls n
  have h' := Nat.lt_of_lt_of_le pos h
  refine ⟨eq,?_⟩
  have range : first < base + lastPC ls n := by omega
  unfold lastPC at range
  simp [redoTarget,tableAt,guard,lastPC,range]

def popJump (frame : Nested.Frame E) (k : Restart) (w : W) : Pending W E :=
  match r.popJump frame k w with
  | .ok u => .jump k u
  | .error (e,u) => .out (.exit (.raised e) u)

-- An interrupt can replace either restart while the rescue still
-- owns the active exception. No re-entry occurs on this edge.
theorem interrupted_restart (k : Restart) (e d : E) (w u : W)
    (stop : r.popJump (.rescue e) k w = .error (d,u)) :
    popJump r (.rescue e) k w = .out (.exit (.raised d) u) := by
  simp [popJump,stop]

def rescueExit (e : E) (out : Outcome W E) : Pending W E :=
  match out with
  | .ok v w => .out (.ok v w)
  | .exit d w =>
    let (a,u) := Nested.pop r.vm (.rescue e) (.raised d) w
    .out (.exit a u)

-- A false guard takes branchunless and polls before putnil and leave.
-- Both polls can interrupt while the original exception is still active.
def handle (h : Handlers.Rescue) (rule : Rule) (e : E) (w : W) : Pending W E :=
  let calls := if rule.form = .bare then
    {r.vm.calls with recover := fun _ _ => Outcome.ok .nil} else r.vm.calls
  match (Handlers.attempt calls h e (r.vm.enter (.recover h) w)).1 with
  | .exit d u => rescueExit r e (.exit d u)
  | .ok v u =>
    if rule.form = .guarded ∧ v.truth = false then
      match r.skip e v u with
      | .error (d,t) => rescueExit r e (.exit d t)
      | .ok t => rescueExit r e (Handlers.leave r.vm.calls .rescueLeave (some e) .nil t)
    else popJump r (.rescue e) rule.jump u

-- An ensure on the redo path may replace the jump before the block
-- reaches its redo catch. A restart is not a Ruby exception in $!.
def cleanRedo (l : Layer) (w : W) : Pending W E :=
  let u := r.vm.enter (.cleanup l.cleanup) w
  let result := match r.vm.calls.cleanup l.cleanup.mid none u with
    | .ok v t => ((Nested.redirect l.onCleanup v : Option (Reason E)),t)
    | .exit e t => (some (.raised e),t)
  match result with
  | (none,t) => popJump r (.ensure none) .redo t
  | (some d,t) =>
    let (a,z) := Nested.pop r.vm (.ensure none) d t
    .out (.exit a z)

def after (l : Layer) : Pending W E → Pending W E
  | .jump .retry w => .jump .retry w
  | .jump .redo w => cleanRedo r l w
  | .out o => .out (Nested.clean r.vm l.cleanup l.onCleanup o)

theorem retry_skips (l : Layer) (w : W) :
    after r l (.jump .retry w) = .jump .retry w := rfl

theorem redo_interrupted (l : Layer) (w u z : W) (v : Value) (e : E)
    (ordinary : l.onCleanup = .value)
    (ok : r.vm.calls.cleanup l.cleanup.mid none (r.vm.enter (.cleanup l.cleanup) w) = .ok v u)
    (stop : r.popJump (.ensure none) .redo u = .error (e,z)) :
    after r l (.jump .redo w) = .out (.exit (.raised e) z) := by
  simp [after,cleanRedo,ok,ordinary,Nested.redirect,popJump,stop]

def one (c : Clause) : Pending W E → Pending W E
  | .out (.exit (.raised e) w) =>
    match c.rule with
    | some rule => after r c.layer (handle r c.layer.handler rule e w)
    | none => .out (Nested.one r.vm c.layer (.exit (.raised e) w))
  | o => after r c.layer o

-- Validate the selected row before propagating a restart, and re-use
-- the table-driven interpreter for non-repeating handlers.
def atPC (c : Clause) (tail : List Layer) (n pc : Nat) : Pending W E → Option (Pending W E)
  | .jump .retry w => some (.jump .retry w)
  | .jump .redo w => do
    let row ← Nested.lookup (c.layer::tail) n pc false
    guard (row.target = .cleanup c.layer.cleanup)
    return cleanRedo r c.layer w
  | .out o => do
    match c.rule, o with
    | some rule, .exit (.raised e) w =>
      let row ← Nested.lookup (c.layer::tail) n pc true
      let .recover h := row.target | none
      let out := handle r h rule e w
      match out with
      | .jump k _ =>
        let target ← restartLookup k (c.layer::tail) n row.cont
        guard (target.target = (if k = .retry then .retry else .cleanup c.layer.cleanup))
      | _ => pure ()
      return after r c.layer out
    | _, _ => return .out (← Nested.atPC r.vm c.layer tail n pc o)

theorem atPC_eq (c : Clause) (tail : List Layer) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n)
    (o : Pending W E) : atPC r c tail n pc o = some (one r c o) := by
  cases o with
  | jump k w =>
    cases k <;> simp [guard,atPC,one,after,Nested.first_control c.layer tail lo hi]
  | out out =>
    cases out with
    | ok => cases h : c.rule <;> simp [atPC,one,after,h,Nested.atPC_eq r.vm c.layer tail lo hi,Nested.one]
    | exit d w =>
      cases d with
      | raised e =>
        cases h : c.rule with
        | none => simp [atPC,one,h,Nested.atPC_eq r.vm c.layer tail lo hi]
        | some rule =>
          simp [atPC,one,h,Nested.first_raise c.layer tail lo hi]
          cases handle r c.layer.handler rule e w with
          | out => rfl
          | jump k => cases k <;> simp [guard,retry_target,redo_cleanup]
      | _ => cases h : c.rule <;> simp [atPC,one,h,Nested.atPC_eq r.vm c.layer tail lo hi,Nested.one,after]

-- No code at the retrying layer or further out runs on this edge.
theorem retry_bypasses_outer (cs : List Clause) (w : W) :
    cs.foldl (fun u c => one r c u) (.jump .retry w) = .jump .retry w := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

def unwind : List Clause → Nat → Nat → Pending W E → Option (Pending W E)
  | [], _, _, o => some o
  | c::cs, n, pc, o => do
    let u ← atPC r c (cs.map (·.layer)) n pc o
    unwind cs (c.layer.cont n) (c.layer.cont n) u

theorem unwind_eq (cs : List Clause) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n)
    (o : Pending W E) : unwind r cs n pc o = some (cs.foldl (fun u c => one r c u) o) := by
  induction cs generalizing n pc o with
  | nil => rfl
  | cons c cs ih =>
    simp only [unwind,atPC_eq r c _ lo hi,List.foldl_cons]
    exact ih (show 0 < c.layer.cont n by unfold Nested.Layer.cont; omega) (Nat.le_refl _) _

-- The visitor is invoked with none on entry and some v after a normal
-- block return (including next). It can use v and the updated world to
-- decide whether, and with which arguments, to yield again.
def request (s : Scope) (previous : Option Value) (w : W) : State W E :=
  match r.visit s.visit previous w with
  | .yieldTo u => .entry none u
  | .stop out => .done (Nested.afterCall r.vm s.layout out)

def returned (s : Scope) (v : Value) (w : W) : State W E :=
  match r.vm.blockLeave v w with
  | .ok u => request r s (some v) u
  | .error (e,u) =>
    match r.vm.pop .block (.raised e) u with
    | .ok t => .done (Nested.raiseMethod r.vm e t)
    | .error (d,t) => .done (Nested.raiseMethod r.vm d t)

def resume (s : Scope) : Pending W E → State W E
  | .jump k w => .entry (some k) w
  | .out (.ok v w) | .out (.exit (.nxt v) w) => returned r s v w
  | .out o => .done (Nested.resume r.vm s.layout o)

theorem restart_keeps_frame (s : Scope) (k : Restart) (w : W) :
    resume r s (.jump k w) = .entry (some k) w := rfl

theorem next_yields (s : Scope) (v : Value) (w u z : W)
    (pass : r.vm.blockLeave v w = .ok u)
    (more : r.visit s.visit (some v) u = .yieldTo z) :
    resume r s (.out (.exit (.nxt v) w)) = .entry none z := by
  simp [resume,returned,pass,request,more]

def protect (s : Scope) (n pc : Nat) : Composition.State W E → Option (State W E)
  | .live [v] u => (unwind r s.clauses n pc (.out (.ok v u))).map (resume r s)
  | .exit e u => (unwind r s.clauses n pc (.out (.exit (.raised e) u))).map (resume r s)
  | _ => none

theorem protect_joined (s : Scope) {x y : Composition.State W E} (same : Branches.Joined x y)
    {n m i j : Nat} (li : 0 < i) (hi : i ≤ n) (lj : 0 < j) (hj : j ≤ m) :
    ∃ o, protect r s n i x = some o ∧ protect r s m j y = some o := by
  obtain ⟨o,rfl,rfl⟩ := same
  refine ⟨resume r s (s.clauses.foldl (fun u c => one r c u) (.out (Nested.lift o))),?_⟩
  cases o <;> simp [Composition.push,protect,Nested.lift,unwind_eq r s.clauses li hi,
    unwind_eq r s.clauses lj hj]

inductive Start (W E : Type) where
  | body (w : W)
  | resolved (s : State W E)

-- The optional header is outside every rescue/ensure. A false guard
-- takes branchunless with the guard value still on the stack at the
-- poll. A true guard takes an unconditional backward jump with no value.
def start (s : Scope) (k : Option Restart) (w : W) : Start W E :=
  match s.header with
  | none => .body w
  | some mid =>
    if k == some .retry then .body w else
    let fail := fun e t => Start.resolved (.done (Nested.resume r.vm s.layout (.exit (.raised e) t)))
    match r.header mid w with
    | .exit e t => fail e t
    | .ok v t =>
      match r.headerPoll (if v.truth then none else some v) t with
      | .error (e,u) => fail e u
      | .ok u => if v.truth then .resolved (.entry (some .redo) u) else .body u

theorem retry_skips_header (s : Scope) (w : W) :
    start r s (some .retry) w = .body w := by
  unfold start
  cases s.header <;> rfl

theorem interrupted_jump (s : Scope) (mid : Nat) (w u z : W) (v : Value) (e : E)
    (has : s.header = some mid) (yes : v.truth = true)
    (call : r.header mid w = .ok v u) (stop : r.headerPoll none u = .error (e,z)) :
    start r s (some .redo) w =
      .resolved (.done (Nested.resume r.vm s.layout (.exit (.raised e) z))) := by
  simp [start,has,call,yes,stop]

variable (env : Branches.Env W E)

-- Use the protected end as the representative PC, justified by
-- protect_joined for any two positions in the respective regions.
def step (pg : Program) : State W E → Option (State W E)
  | .done out => some (.done out)
  | .entry k w =>
    match start r pg.shape k w with
    | .resolved t => some t
    | .body u => protect r pg.shape pg.stop pg.stop (Handlers.runBody env pg.body (r.enter k u))

-- A finite observation, not a termination test. A still-active entry
-- carries the complete world into the next round. none means invalid.
def run (pg : Program) (w : W) : Nat → Option (State W E)
  | 0 => some (request r pg.shape none w)
  | n+1 => (run pg w n).bind (step r env pg)

def code (p : Branches.Plan) (s : Scope) (stop : Nat) (changed : Bool) : Program :=
  ⟨Handlers.region p changed,s,stop⟩

def Requires (pg : Program) (p : Branches.Plan) (w : W) : Prop :=
  ∀ i k u, run r env pg w i = some (.entry k u) →
    ∀ v, start r pg.shape k u = .body v → Branches.Requires env p (r.enter k v)

def Agreement (a b : Program) (w : W) : Prop :=
  ∀ i, ∃ state, run r env a w i = some state ∧ run r env b w i = some state

-- Lift any pair of joined body executions through this same caller,
-- including edits to only part of the condition and raise expression.
theorem rounds_of_join (a b : Region) (s : Scope) (w : W) {n m : Nat}
    (ln : 0 < n) (lm : 0 < m)
    (join : ∀ i k u, run r env ⟨a,s,n⟩ w i = some (.entry k u) →
      ∀ v, start r s k u = .body v →
        Branches.Joined (Handlers.runBody env a (r.enter k v)) (Handlers.runBody env b (r.enter k v))) :
    Agreement r env ⟨a,s,n⟩ ⟨b,s,m⟩ w := by
  intro i
  induction i with
  | zero => exact ⟨request r s none w,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨o,l,h⟩ := ih
    simp only [run,l,h,Option.bind_some]
    cases o with
    | done out => exact ⟨.done out,rfl,rfl⟩
    | entry k u =>
      simp only [step]
      cases hs : start r s k u with
      | resolved t => exact ⟨t,rfl,rfl⟩
      | body v =>
        exact protect_joined r s (join i k u l v hs)
          ln (Nat.le_refl _) lm (Nat.le_refl _)

theorem all_rounds (p : Branches.Plan) (s : Scope) (w : W) {n m : Nat}
    (ln : 0 < n) (lm : 0 < m) (ready : Requires r env (code p s n false) p w) :
    Agreement r env (code p s n false) (code p s m true) w := by
  apply rounds_of_join r env _ _ s w ln lm
  intro i k u l v hs
  exact Handlers.body_join env p _ (ready i k u l v hs)

def Terminates (p : Program) (w : W) (out : Outcome W E) :=
  ∃ i, run r env p w i = some (.done out)

def Forever (p : Program) (w : W) :=
  ∀ i, ∃ k u, run r env p w i = some (.entry k u)

-- A closed set of live entries suffices to witness divergence. This
-- also covers growing logs, without requiring an identical world.
theorem keeps_repeating {p : Program} {w : W} (inv : Option Restart → W → Prop)
    (initial : ∃ u, request r p.shape none w = .entry none u ∧ inv none u)
    (again : ∀ k u, inv k u →
      ∃ j v, step r env p (.entry k u) = some (.entry j v) ∧ inv j v) :
    Forever r env p w := by
  have live (i : Nat) : ∃ k u, run r env p w i = some (.entry k u) ∧ inv k u := by
    induction i with
    | zero =>
      obtain ⟨u,h,ok⟩ := initial
      exact ⟨none,u,congrArg some h,ok⟩
    | succ i ih =>
      obtain ⟨k,u,h,ok⟩ := ih
      obtain ⟨j,v,hs,next⟩ := again k u ok
      exact ⟨j,v,by rw [run,h]; exact hs,next⟩
  intro i
  obtain ⟨k,u,h,_⟩ := live i
  exact ⟨k,u,h⟩

theorem same_termination {a b : Program} {w : W} (h : Agreement r env a b w) (out : Outcome W E) :
    Terminates r env a w out ↔ Terminates r env b w out := by
  have eq (i) := (h i).elim fun _ z => z.1.trans z.2.symm
  simp only [Terminates,eq]

theorem same_infinite {a b : Program} {w : W} (h : Agreement r env a b w) :
    Forever r env a w ↔ Forever r env b w := by
  have eq (i) := (h i).elim fun _ z => z.1.trans z.2.symm
  simp only [Forever,eq]

theorem infinite_not_done {p : Program} {w : W} (h : Forever r env p w) (out : Outcome W E) :
    ¬ Terminates r env p w out := by
  rintro ⟨i,hi⟩
  obtain ⟨_,_,more⟩ := h i
  rw [more] at hi
  cases hi

end Repeat
