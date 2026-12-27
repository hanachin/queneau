import experiments.Branches

/-! A method-wide TAG_RAISE region. A successful rescue resumes at the
    inline copy of ensure. An escaping rescue instead restarts lookup
    using the parent's *updated* PC. The two copies are never both run. -/
namespace Handlers
open Flow.Machine Contexts

-- A bare rescue embeds rb_eStandardError. It must not be confused with
-- looking up a (possibly shadowed) constant named StandardError.
inductive Filter where
  | standard
  | named (path : String)
  deriving DecidableEq

structure Rescue where
  child : Nat
  klass : Filter
  mid : Nat
  deriving DecidableEq

structure Ensure where
  child : Nat
  mid : Nat
  deriving DecidableEq

structure Shape where
  rescue : Option Rescue
  ensure : Option Ensure
  deriving DecidableEq

inductive Target where
  | recover (r : Rescue)
  | retry
  | cleanup (f : Ensure)
  deriving DecidableEq

structure Entry where
  target : Target
  start : Nat
  stop : Nat
  cont : Nat
  sp : Nat
  deriving DecidableEq

-- The same rows drive lookup and the exact comparison with raw IBF.
def Entry.words (e : Entry) : Array Nat :=
  let (child,kind) := match e.target with
    | .recover r => (r.child,3)
    | .retry => (0,7)
    | .cleanup f => (f.child,5)
  #[child,kind,e.start,e.stop,e.cont,e.sp]

def cleanupRows (f : Option Ensure) (pc : Nat) : List Entry :=
  match f with
  | none => []
  | some c => [⟨.cleanup c,0,pc,pc+5,1⟩]

def rows (s : Shape) (n : Nat) : List Entry :=
  match s.rescue with
  | none => cleanupRows s.ensure n
  | some r => ⟨.recover r,0,n,n+1,0⟩ :: ⟨.retry,n,n+1,0,0⟩ :: cleanupRows s.ensure (n+1)

def table (s : Shape) (n : Nat) := (rows s n).toArray.flatMap Entry.words

def pick (s : Shape) (n pc : Nat) :=
  (rows s n).find? fun e => decide (e.start < pc ∧ pc ≤ e.stop ∧ e.target ≠ .retry)

def first (s : Shape) (n : Nat) : Option Entry :=
  match s.rescue with
  | some r => some ⟨.recover r,0,n,n+1,0⟩
  | none => (cleanupRows s.ensure n).head?

theorem protected_pc (s : Shape) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n) :
    pick s n pc = first s n := by
  obtain ⟨r,f⟩ := s
  cases r <;> cases f <;> simp [pick, rows, first, cleanupRows, lo, hi]

theorem resumed_pc (r : Rescue) (f : Option Ensure) (n : Nat) :
    pick ⟨some r,f⟩ n (n+1) = (cleanupRows f (n+1)).head? := by
  cases f <;> simp [pick, rows, cleanupRows]

def inlinePC (s : Shape) (n : Nat) := if s.rescue.isSome then n+1 else n

theorem outside (s : Shape) {n pc : Nat} (h : inlinePC s n < pc) :
    pick s n pc = none := by
  obtain ⟨r,f⟩ := s
  have hn : n < pc := by unfold inlinePC at h; split at h <;> omega
  cases r <;> cases f <;> simp [inlinePC] at h <;>
    simp [pick, rows, cleanupRows, Nat.not_le.mpr h, Nat.not_le.mpr hn]

inductive Point where
  | miss | rescueLeave | methodLeave

-- On exceptional frame removal another interrupt can replace the
-- pending reason. The active rescue/ensure exception is still visible.
-- For the outer frame distinguish throw 0 from a freshly raised error.
inductive Frame (E : Type) where
  | rescue (active : E)
  | ensure (active : E)
  | method (rethrow : Bool)

structure Callbacks (W E : Type) where
  matchClass : Filter → E → W → Except (E × W) (Value × W)
  recover : Nat → E → W → Outcome W E
  cleanup : Nat → Option E → W → Outcome W E
  poll : Point → Option E → Value → W → Except (E × W) W
  -- Whole finite unwind of this frame, including any repeated polls.
  pop : Frame E → E → W → E × W

variable {W E : Type} (c : Callbacks W E)

def leave (p : Point) (active : Option E) (v : Value) (w : W) : Outcome W E :=
  match c.poll p active v w with
  | .ok u => .ok v u
  | .error (e,u) => .exit e u

-- On a miss the taken branch polls before executing throw 0.
def attempt (r : Rescue) (e : E) (w : W) : Outcome W E × Bool :=
  match c.matchClass r.klass e w with
  | .error (d,u) => (.exit d u,false)
  | .ok (v,u) =>
    -- A custom === can return any VALUE, including nil on a miss.
    if v.truth then (c.recover r.mid e u,false)
    else
      match c.poll .miss (some e) v u with
      | .ok t => (.exit e t,true)
      | .error (d,t) => (.exit d t,false)

def rescueBody (r : Rescue) (e : E) (w : W) : Outcome W E × Bool :=
  let (out,rethrow) := attempt c r e w
  (out.bind (leave c .rescueLeave (some e)),rethrow)

def escape (rethrow : Bool) (e : E) (w : W) : Outcome W E :=
  let (d,u) := c.pop (.method rethrow) e w
  .exit d u

-- The inline send and leave are past the protected range. A failure
-- here does not cause another lookup at a stale protected PC.
def normal (f : Option Ensure) (v : Value) (w : W) : Outcome W E :=
  let result := match f with
    | none => leave c .methodLeave none v w
    | some a => (c.cleanup a.mid none w).bind (fun _ => leave c .methodLeave none v)
  match result with
  | .ok x u => .ok x u
  | .exit d u => escape c false d u

def exceptional (f : Ensure) (e : E) (w : W) : Outcome W E :=
  match c.cleanup f.mid (some e) w with
  | .ok _ u =>
    let (d,t) := c.pop (.ensure e) e u
    escape c true d t
  | .exit a u =>
    let (d,t) := c.pop (.ensure e) a u
    escape c false d t

def outerEnsure : Option Entry → Option Ensure
  | some ⟨.cleanup k,_,_,_,_⟩ => some k
  | _ => none

def afterRescue (f : Option Ensure) (outer : Option Ensure) (e : E)
    (result : Outcome W E × Bool) : Outcome W E :=
  match result with
  | (.ok v u,_) => normal c f v u
  | (.exit d u,rethrow) =>
    let (a,t) := c.pop (.rescue e) d u
    match outer with
    | some k => exceptional c k a t
    | _ => escape c rethrow a t

def dispatch (s : Shape) (n pc : Nat) : Outcome W E → Outcome W E
  | .ok v w => normal c s.ensure v w
  | .exit e w =>
    match pick s n pc with
    | some ⟨.recover r,_,_,cont,_⟩ =>
      afterRescue c s.ensure (outerEnsure (pick s n cont)) e (rescueBody c r e w)
    | some ⟨.cleanup f,_,_,_,_⟩ => exceptional c f e w
    | _ => escape c false e w

-- An exception from an inline cleanup or leave, or from the cleanup
-- child after advancing to its continuation, escapes to the caller.
theorem no_reentry (s : Shape) {n pc : Nat} (past : inlinePC s n < pc) (e : E) (w : W) :
    dispatch c s n pc (.exit e w) = escape c false e w := by
  rw [dispatch,outside s past]

-- Eliminating physical positions is justified only within this region.
def finish (s : Shape) : Outcome W E → Outcome W E
  | .ok v w => normal c s.ensure v w
  | .exit e w =>
    match s.rescue with
    | some r => afterRescue c s.ensure s.ensure e (rescueBody c r e w)
    | none =>
      match s.ensure with
      | some f => exceptional c f e w
      | none => escape c false e w

theorem dispatch_eq (s : Shape) {n pc : Nat} (lo : 0 < pc) (hi : pc ≤ n) (o : Outcome W E) :
    dispatch c s n pc o = finish c s o := by
  cases o with
  | ok => rfl
  | exit e w =>
    rw [dispatch, protected_pc s lo hi]
    obtain ⟨r,f⟩ := s
    cases r with
    | none => cases f <;> rfl
    | some r =>
      simp only [first, resumed_pc, finish]
      cases f <;> rfl

structure Region where
  gate : Branches.Code
  yes : Array Flow.Label
  deriving DecidableEq

structure Protected (S : Type) where
  body : Region
  shape : S
  stop : Nat
  deriving DecidableEq

abbrev Program := Protected Shape

def region (p : Branches.Plan) (after : Bool) : Region :=
  ⟨if after then p.gate.new else p.gate.old, if after then p.yes.new else p.yes.old⟩

variable (env : Branches.Env W E)

def runBody (b : Region) (w : W) :=
  Branches.resume (fun yes u => if yes then Site.run (Composition.step env.ops) b.yes (.live [] u)
    else .live [.nil] u) (Branches.eval env.runtime b.gate [] w)

theorem body_join (p : Branches.Plan) (w : W) (ready : Branches.Requires env p w) :
    Branches.Joined (runBody env (region p false) w) (runBody env (region p true) w) := by
  obtain ⟨nf,polls,arms⟩ := ready
  unfold runBody
  refine Branches.fork ((Branches.aligned env.runtime p.gate w nf).mpr polls)
    (Branches.valid env.runtime p.gate w) ?_
  intro b u hit
  cases b with
  | false => exact ⟨.ok .nil u,rfl,rfl⟩
  | true =>
    obtain ⟨e,z,l,r⟩ := Composition.composed env.ops p.yes u [] (arms true u hit p.yes rfl)
    simp only [region, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.exit e z,l,r⟩

-- This lifting rule is independent of the particular edits in the body.
-- Any proof returning Joined can be reused under the same handlers.
def protect (s : Shape) (stop pc : Nat) : Composition.State W E → Option (Outcome W E)
  | .live [v] u => some (dispatch c s stop pc (.ok v u))
  | .exit e u => some (dispatch c s stop pc (.exit e u))
  | _ => none

theorem protect_joined (s : Shape) {x y : Composition.State W E} (same : Branches.Joined x y)
    {n m i j : Nat} (li : 0 < i) (hi : i ≤ n) (lj : 0 < j) (hj : j ≤ m) :
    ∃ o, protect c s n i x = some o ∧ protect c s m j y = some o := by
  obtain ⟨o,rfl,rfl⟩ := same
  refine ⟨finish c s o,?_⟩
  cases o <;> simp only [Composition.push,protect,dispatch_eq c s li hi,dispatch_eq c s lj hj,
    and_self]

def run (pg : Program) (pc : Nat) (w : W) :=
  protect c pg.shape pg.stop pc (runBody env pg.body w)

theorem composed (p : Branches.Plan) (s : Shape) (w : W) (ready : Branches.Requires env p w)
    {n m i j : Nat} (li : 0 < i) (hi : i ≤ n) (lj : 0 < j) (hj : j ≤ m) :
    ∃ o, run c env ⟨region p false,s,n⟩ i w = some o ∧
         run c env ⟨region p true,s,m⟩ j w = some o := by
  exact protect_joined c s (body_join env p w ready) li hi lj hj

end Handlers
