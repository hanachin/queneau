import experiments.Handlers

/-! Structured block handlers, innermost first. Every layer has a rescue
    and an ensure. Only TAG_RAISE can enter rescue. A different reason can
    emerge at *each* child exit, including while popping an ensure. -/
namespace Nested
open Flow.Machine Contexts Handlers

inductive Action where
  | value | ret | brk | nxt
  deriving DecidableEq

structure Layer where
  handler : Rescue
  action : Action
  cleanup : Ensure
  onCleanup : Action
  deriving DecidableEq

structure Scope where
  layers : List Layer
  visit : String
  finish : Nat
  deriving DecidableEq

inductive Reason (E : Type) where
  | raised (err : E)
  | ret (v : Value)
  | brk (v : Value)
  | nxt (v : Value)
  deriving DecidableEq

variable {W E : Type}
abbrev Result (W E : Type) := Outcome W (Reason E)

def active : Reason E → Option E
  | .raised e => some e
  | _ => none

def lift : Outcome W E → Result W E
  | .ok v w => .ok v w
  | .exit e w => .exit (.raised e) w

-- A throwing inline ensure has one additional two-word instruction.
def Layer.cont (l : Layer) (n : Nat) := n + 6 + (if l.onCleanup = .value then 0 else 2)

def rowsAt : List Layer → Nat → List Entry
  | [], _ => []
  | l :: ls, n =>
    ⟨.recover l.handler,0,n,n+1,0⟩ :: ⟨.retry,n,n+1,0,0⟩ ::
      ⟨.cleanup l.cleanup,0,n+1,l.cont n,1⟩ :: rowsAt ls (l.cont n)

-- MRI places a block-entry nop outside all protected regions when
-- cleanup can transfer. All semantic PCs are relative to that origin.
def origin (ls : List Layer) : Nat := if ls.any (·.onCleanup != .value) then 1 else 0

def relocate (base : Nat) (e : Entry) : Entry :=
  {e with start := base+e.start, stop := base+e.stop, cont := base+e.cont}

def tableAt (ls : List Layer) (n base first : Nat) : Array Nat :=
  let stop := base + ls.foldl (fun pc l => l.cont pc) n
  (rowsAt ls n).toArray.flatMap (fun e => (relocate base e).words) ++
    #[0,11,first,stop,first,0, 0,13,first,stop,stop,0] -- redo and next

def table (ls : List Layer) (n : Nat) := tableAt ls n (origin ls) (origin ls)

def eligible (raising : Bool) (pc : Nat) (e : Entry) : Bool :=
  decide (e.start < pc ∧ pc ≤ e.stop) && match e.target with
    | .recover _ => raising
    | .cleanup _ => true
    | .retry => false

def lookup (ls : List Layer) (n pc : Nat) (raising : Bool) :=
  (rowsAt ls n).find? (eligible raising pc)

theorem lookup_relocated (es : List Entry) (base pc : Nat) (raising : Bool) :
    (es.map (relocate base)).find? (eligible raising (base+pc)) =
      (es.find? (eligible raising pc)).map (relocate base) := by
  have same (e : Entry) : eligible raising (base+pc) (relocate base e) = eligible raising pc e := by
    simp [eligible,relocate]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.find?_cons,same]
    split <;> simp [ih]

theorem first_raise (l : Layer) (ls : List Layer) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n) :
    lookup (l::ls) n pc true = some ⟨.recover l.handler,0,n,n+1,0⟩ := by
  simp [lookup,rowsAt,eligible,lo,hi]

theorem first_control (l : Layer) (ls : List Layer) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n) :
    lookup (l::ls) n pc false = some ⟨.cleanup l.cleanup,0,n+1,l.cont n,1⟩ := by
  have h : pc ≤ n+1 := by omega
  simp [lookup,rowsAt,eligible,lo,h]

theorem from_rescue (l : Layer) (ls : List Layer) (n : Nat) (raising : Bool) :
    lookup (l::ls) n (n+1) raising = some ⟨.cleanup l.cleanup,0,n+1,l.cont n,1⟩ := by
  simp [lookup,rowsAt,eligible]

-- Both the inline send's fallthrough and the child's cont are past
-- the current layer. Dropping its three rows preserves the next lookup.
theorem past_cleanup (l : Layer) (ls : List Layer) {n pc : Nat} (h : n+1 < pc) (raising : Bool) :
    lookup (l::ls) n pc raising = lookup ls (l.cont n) pc raising := by
  have lt : n < pc := by omega
  simp [lookup,rowsAt,eligible,Nat.not_le.mpr h,Nat.not_le.mpr lt]

inductive Frame (E : Type) where
  | rescue (active : E)
  | ensure (active : Option E)
  | block
  | method

structure Runtime (W E : Type) where
  calls : Callbacks W E
  enter : Target → W → W
  -- All checks while removing one frame, including repeated checks if
  -- interrupted. A successful pop must preserve the pending transfer.
  pop : Frame E → Reason E → W → Except (E × W) W
  blockLeave : Value → W → Except (E × W) W
  afterYield : String → Use W E
  finish : Nat → Use W E

variable (r : Runtime W E)

def pop (fr : Frame E) (why : Reason E) (w : W) : Reason E × W :=
  match r.pop fr why w with
  | .ok u => (why,u)
  | .error (e,u) => (.raised e,u)

def throwValue (a : Action) (e : E) (v : Value) (w : W) : Result W E :=
  match a with
  | .value => lift (leave r.calls .rescueLeave (some e) v w)
  | .ret => .exit (.ret v) w
  | .brk => .exit (.brk v) w
  | .nxt => .exit (.nxt v) w

def recover (h : Rescue) (a : Action) (e : E) (w : W) : Result W E :=
  let u := r.enter (.recover h) w
  let out := (lift (attempt r.calls h e u).1).bind (throwValue r a e)
  match out with
  | .ok v t => .ok v t
  | .exit why t =>
    let (reason,z) := pop r (.rescue e) why t
    .exit reason z

def redirect (a : Action) (v : Value) : Option (Reason E) :=
  match a with
  | .value => none
  | .ret => some (.ret v)
  | .brk => some (.brk v)
  | .nxt => some (.nxt v)

-- A normal result takes the inline copy. All four exceptional transfers
-- enter the child copy. Only a pending exception supplies a new $!.
def clean (f : Ensure) (a : Action) : Result W E → Result W E
  | .ok v u =>
    (lift (r.calls.cleanup f.mid none u)).bind fun x w =>
      match redirect a x with
      | none => .ok v w
      | some why => .exit why w
  | .exit why u =>
    let pending := active why
    let (a,t) := match r.calls.cleanup f.mid pending (r.enter (.cleanup f) u) with
      | .ok v z => ((redirect a v).getD why,z)
      | .exit e z => (.raised e,z)
    let (b,z) := pop r (.ensure pending) a t
    .exit b z

theorem preserves_transfer (f : Ensure) (why : Reason E) (w u z : W) (v : Value)
    (ok : r.calls.cleanup f.mid (active why) (r.enter (.cleanup f) w) = .ok v u)
    (pass : r.pop (.ensure (active why)) why u = .ok z) :
    clean r f .value (.exit why w) = .exit why z := by
  simp [clean,redirect,ok,pop,pass]

theorem overrides_transfer (f : Ensure) (a : Action) (old new : Reason E)
    (w u z : W) (v : Value) (change : redirect a v = some new)
    (ok : r.calls.cleanup f.mid (active old) (r.enter (.cleanup f) w) = .ok v u)
    (pass : r.pop (.ensure (active old)) new u = .ok z) :
    clean r f a (.exit old w) = .exit new z := by
  simp [clean,ok,change,pop,pass]

theorem overrides_value (f : Ensure) (a : Action) (new : Reason E)
    (w u : W) (v original : Value) (change : redirect a v = some new)
    (ok : r.calls.cleanup f.mid none w = .ok v u) :
    clean r f a (.ok original w) = .exit new u := by
  simp [clean,ok,change,lift,Outcome.bind]

theorem replaces_transfer (f : Ensure) (a : Action) (why : Reason E) (w u z : W) (e : E)
    (fail : r.calls.cleanup f.mid (active why) (r.enter (.cleanup f) w) = .exit e u)
    (pass : r.pop (.ensure (active why)) (.raised e) u = .ok z) :
    clean r f a (.exit why w) = .exit (.raised e) z := by
  simp [clean,fail,pop,pass]

theorem interrupted_transfer (f : Ensure) (why : Reason E) (w u z : W) (v : Value) (e : E)
    (ok : r.calls.cleanup f.mid (active why) (r.enter (.cleanup f) w) = .ok v u)
    (stop : r.pop (.ensure (active why)) why u = .error (e,z)) :
    clean r f .value (.exit why w) = .exit (.raised e) z := by
  simp [clean,redirect,ok,pop,stop]

def one (l : Layer) : Result W E → Result W E
  | .exit (.raised e) w => clean r l.cleanup l.onCleanup (recover r l.handler l.action e w)
  | out => clean r l.cleanup l.onCleanup out

-- Consult the ordered table, including the parent's updated PC when
-- the rescue does not return normally. Invalid routes are not successes.
def atPC (l : Layer) (ls : List Layer) (n pc : Nat) : Result W E → Option (Result W E)
  | .ok v w => some (clean r l.cleanup l.onCleanup (.ok v w))
  | .exit why w => do
    let row ← lookup (l::ls) n pc (active why).isSome
    match row.target, why with
    | .recover h, .raised e =>
      let out := recover r h l.action e w
      match out with
      | .ok v u => return clean r l.cleanup l.onCleanup (.ok v u)
      | .exit a u =>
        let f ← outerEnsure (lookup (l::ls) n row.cont (active a).isSome)
        return clean r f l.onCleanup (.exit a u)
    | .cleanup f, d => return clean r f l.onCleanup (.exit d w)
    | _, _ => none

theorem atPC_eq (l : Layer) (ls : List Layer) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n)
    (o : Result W E) : atPC r l ls n pc o = some (one r l o) := by
  cases o with
  | ok => rfl
  | exit why w =>
    cases why with
    | raised e =>
      simp only [atPC,active,Option.isSome_some,first_raise l ls lo hi,one]
      cases h : recover r l.handler l.action e w <;> simp [h,from_rescue,outerEnsure]
    | _ => simp [atPC,active,first_control l ls lo hi,one]

-- l.cont n is the next layer's inclusive end. An inline cleanup may
-- instead fail at n+5. Both are past the retired rows (past_cleanup)
-- and satisfy the next layer's atPC_eq, so use a canonical PC here.
def unwind : List Layer → Nat → Nat → Result W E → Option (Result W E)
  | [], _, _, o => some o
  | l::ls, n, pc, o => do
    let u ← atPC r l ls n pc o
    unwind ls (l.cont n) (l.cont n) u

theorem unwind_eq (ls : List Layer) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n)
    (o : Result W E) : unwind r ls n pc o = some (ls.foldl (fun u l => one r l u) o) := by
  induction ls generalizing n pc o with
  | nil => rfl
  | cons l ls ih =>
    simp only [unwind,atPC_eq r l ls lo hi,List.foldl_cons]
    exact ih (show 0 < l.cont n by unfold Layer.cont; omega) (Nat.le_refl _) _

-- The yielding call has one ordinary, non-lambda block. There is a
-- single live return target (the defining method), break target (the
-- call), and next target (the block leave). The yielding method forwards
-- a normal block result to afterYield and does not intercept transfers.
def raiseMethod (e : E) (w : W) : Outcome W E :=
  match r.pop .method (.raised e) w with
  | .ok u => .exit e u
  | .error (d,u) => .exit d u

def returnMethod (v : Value) (w : W) : Outcome W E :=
  match r.pop .method (.ret v) w with
  | .ok u => .ok v u
  | .error (d,u) => .exit d u

def afterCall (s : Scope) (out : Outcome W E) : Outcome W E :=
  match (out.bind (r.finish s.finish)).bind (leave r.calls .methodLeave none) with
  | .ok v u => .ok v u
  | .exit e u => raiseMethod r e u

def afterBlock (s : Scope) (v : Value) (w : W) : Outcome W E :=
  match r.blockLeave v w with
  | .ok u => afterCall r s (r.afterYield s.visit v u)
  | .error (e,u) =>
    match r.pop .block (.raised e) u with
    | .ok t => raiseMethod r e t
    | .error (d,t) => raiseMethod r d t

def resume (s : Scope) : Result W E → Outcome W E
  | .ok v w | .exit (.nxt v) w => afterBlock r s v w
  | .exit why w =>
    match r.pop .block why w with
    | .error (e,u) => raiseMethod r e u
    | .ok u =>
      match why with
      | .raised e => raiseMethod r e u
      | .ret v => returnMethod r v u
      | .brk v => afterCall r s (.ok v u)
      | .nxt v => afterBlock r s v u

theorem return_target (s : Scope) (v : Value) (w u : W) (ok : r.pop .block (.ret v) w = .ok u) :
    resume r s (.exit (.ret v) w) = returnMethod r v u := by simp [resume,ok]

theorem break_target (s : Scope) (v : Value) (w u : W) (ok : r.pop .block (.brk v) w = .ok u) :
    resume r s (.exit (.brk v) w) = afterCall r s (.ok v u) := by simp [resume,ok]

theorem next_target (s : Scope) (v : Value) (w : W) :
    resume r s (.exit (.nxt v) w) = afterBlock r s v w := rfl

def protect (s : Scope) (n pc : Nat) : Composition.State W E → Option (Outcome W E)
  | .live [v] u => (unwind r s.layers n pc (.ok v u)).map (resume r s)
  | .exit e u => (unwind r s.layers n pc (.exit (.raised e) u)).map (resume r s)
  | _ => none

theorem protect_joined (s : Scope) {x y : Composition.State W E} (same : Branches.Joined x y)
    {n m i j : Nat} (li : 0 < i) (hi : i ≤ n) (lj : 0 < j) (hj : j ≤ m) :
    ∃ o, protect r s n i x = some o ∧ protect r s m j y = some o := by
  obtain ⟨o,rfl,rfl⟩ := same
  refine ⟨resume r s (s.layers.foldl (fun u l => one r l u) (lift o)),?_⟩
  cases o <;> simp [Composition.push,protect,lift,unwind_eq r s.layers li hi,unwind_eq r s.layers lj hj]

abbrev Program := Protected Scope

def run (env : Branches.Env W E) (pg : Program) (pc : Nat) (w : W) :=
  protect r pg.shape pg.stop pc (runBody env pg.body w)

theorem composed (env : Branches.Env W E) (p : Branches.Plan) (s : Scope) (w : W)
    (ready : Branches.Requires env p w)
    {n m i j : Nat} (li : 0 < i) (hi : i ≤ n) (lj : 0 < j) (hj : j ≤ m) :
    ∃ o, run r env ⟨region p false,s,n⟩ i w = some o ∧
         run r env ⟨region p true,s,m⟩ j w = some o :=
  protect_joined r s (body_join env p w ready) li hi lj hj

end Nested
