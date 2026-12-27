import experiments.Composition

/-! Compose a branching region with separately proved continuations.
    The poll callback sees the pre-instruction stack, as in GuardFlow.
    A successful poll may change locals and the external world but does
    not replace the operand stack. An interrupt can leave the method. -/
namespace Branches
open Flow.Machine Contexts

inductive Code where
  | arm (yes : Bool)
  | load (slot : Nat) (next : Code)
  | store (slot : Nat) (next : Code)
  | dup (next : Code)
  | pop (next : Code)
  | call (mid : Nat) (next : Code)
  | test (opcode : String) (taken fall : Code)
  deriving DecidableEq

structure Gate where
  slot : Nat
  mid : Nat
  saved : Option Nat
  deriving Repr

structure Runtime (W E : Type) where
  read : Nat → W → Value
  write : Nat → Value → W → W
  call : Nat → Use W E
  poll : List Value → W → Except (E × W) W

inductive Route (W E : Type) where
  | arm (yes : Bool) (world : W)
  | exit (err : E) (world : W)
  | invalid
  deriving DecidableEq

variable {W E : Type} (r : Runtime W E)

def checkInts (stack : List Value) (w : W) (next : W → Route W E) :=
  match r.poll stack w with
  | .ok u => next u
  | .error (e,u) => .exit e u

def eval : Code → List Value → W → Route W E
  | .arm yes, [], w => .arm yes w
  | .load i k, xs, w => eval k (r.read i w :: xs) w
  | .store i k, v :: xs, w => eval k xs (r.write i v w)
  | .dup k, v :: xs, w => eval k (v :: v :: xs) w
  | .pop k, _ :: xs, w => eval k xs w
  | .call m k, v :: xs, w =>
    match r.call m v w with
    | .ok a u => eval k (a :: xs) u
    | .exit e u => .exit e u
  | .test op yes no, v :: xs, w =>
    if branch op v then checkInts r (v :: xs) w (eval yes xs)
    else eval no xs w
  | _, _, _ => .invalid

def choose : Code := .test "branchunless" (.arm false) (.arm true)
def tail : Option Nat → Code
  | none => choose
  | some i => .store i (.load i choose)

-- In condition position && jumps straight to the false arm. As a
-- value, it retains its left operand and jumps to the shared store.
def Gate.old (g : Gate) : Code :=
  let invoke := Code.load g.slot (.call g.mid (tail g.saved))
  .load g.slot (match g.saved with
    | none => .test "branchunless" (.arm false) invoke
    | some i => .dup (.test "branchunless" (tail (some i)) (.pop invoke)))

def Gate.new (g : Gate) : Code :=
  .load g.slot (.dup (.test "branchnil" (tail g.saved) (.call g.mid (tail g.saved))))

-- The exact obligation on the direct nil path. The shared checkpoint
-- may itself raise, including after an effect of the extra checkpoint.
def skip (w : W) := checkInts r [.nil] w (.arm false)
def Extra (w : W) := checkInts r [.nil,.nil] w (skip r) = skip r w

theorem silent {w : W} (ok : r.poll [.nil,.nil] w = .ok w) : Extra r w := by
  unfold Extra checkInts
  rw [ok]

theorem nil_direct (i m : Nat) (w : W) (nil : r.read i w = .nil) :
    eval r (Gate.old ⟨i,m,none⟩) [] w = eval r (Gate.new ⟨i,m,none⟩) [] w ↔ Extra r w := by
  simp only [Gate.old, Gate.new, eval, nil, tail, choose, branch, Value.truth, decide_true,
    Bool.not_false]
  change skip r w = checkInts r [.nil,.nil] w (skip r) ↔ _
  exact eq_comm

theorem aligned (g : Gate) (w : W) (nf : r.read g.slot w ≠ .bool false) :
    eval r g.old [] w = eval r g.new [] w ↔
      (g.saved = none → r.read g.slot w = .nil → Extra r w) := by
  obtain ⟨i,m,s⟩ := g
  change r.read i w ≠ _ at nf
  by_cases n : r.read i w = .nil
  · cases s with
    | none => simpa [n] using nil_direct r i m w n
    | some j =>
      simp [Gate.old, Gate.new, eval, n, branch, Value.truth]
  · have t : (r.read i w).truth = true := by
      cases h : r.read i w <;> simp_all [Value.truth]
    cases s <;> simp [Gate.old, Gate.new, eval, n, t, branch]

-- A post-test store is a common join. There is no silence requirement
-- even if either checkpoint interrupts or changes the continuation state.
theorem stored (i m j : Nat) (w : W) (nf : r.read i w ≠ .bool false) :
    eval r (Gate.old ⟨i,m,some j⟩) [] w = eval r (Gate.new ⟨i,m,some j⟩) [] w :=
  (aligned r ⟨i,m,some j⟩ w nf).mpr (by simp)

-- A visible counter refutes unconditional equality even in an environment
-- where no poll ever interrupts. Just the two nil stacks suffice.
theorem counted (count : W → Nat) (w : W)
    (inc : ∀ xs u, ∃ v, r.poll xs u = .ok v ∧ count v = count u + 1) :
    ¬ Extra r w := by
  obtain ⟨u,hu,cu⟩ := inc [.nil,.nil] w
  obtain ⟨v,hv,cv⟩ := inc [.nil] u
  obtain ⟨z,hz,cz⟩ := inc [.nil] w
  simp only [Extra, skip, checkInts, hu, hv, hz]
  intro h
  injection h
  subst z
  omega

-- The selected path cannot underflow the stack, even on bad inputs.
private theorem choose_valid (v : Value) (w : W) :
    eval r choose [v] w ≠ .invalid := by
  simp only [choose, eval, checkInts]
  split
  · split <;> simp
  · simp

private theorem tail_valid (s : Option Nat) (v : Value) (w : W) :
    eval r (tail s) [v] w ≠ .invalid := by
  cases s with
  | none => exact choose_valid r v w
  | some i => exact choose_valid r _ _

theorem valid (g : Gate) (w : W) : eval r g.new [] w ≠ .invalid := by
  simp only [Gate.new, eval, checkInts]
  split <;> split <;> first | exact tail_valid r _ _ _ | simp

-- There is no obligation on an unvisited arm. In particular a failed
-- predicate or a delivered interrupt bypasses both continuations.
abbrev Arms (W E : Type) := Bool → W → Composition.State W E

def resume (k : Arms W E) : Route W E → Composition.State W E
  | .arm yes w => k yes w
  | .exit e w => .exit e w
  | .invalid => .invalid

-- Agreement includes the normal value or the exceptional payload and the
-- final world. In particular, two invalid states never constitute a proof.
def Joined (x y : Composition.State W E) :=
  ∃ out : Outcome W E, x = Composition.push [] out ∧ y = Composition.push [] out

theorem fork {x y : Route W E} {l h : Arms W E}
    (same : x = y) (ok : y ≠ .invalid)
    (arms : ∀ b u, x = .arm b u → Joined (l b u) (h b u)) :
    Joined (resume l x) (resume h y) := by
  subst y
  cases x with
  | arm b u => exact arms b u rfl
  | exit e w => exact ⟨.exit e w,rfl,rfl⟩
  | invalid => contradiction

open Site
open Flow (Label)

-- A complete method with two terminal arms. Keep the original, decoded
-- labels of each arm up to and including leave.
structure Program where
  gate : Code
  yes : Array Label
  no : Array Label
  deriving DecidableEq

structure Plan where
  gate : Gate
  yes : Composition.Plan
  no : Option Composition.Plan
  deriving Repr

def leave := plain "leave" 16
def nilReturn := #[plain "putnil",leave]

def armCode (after : Bool) : Option Composition.Plan → Array Label
  | some p => (if after then p.new else p.old) ++ #[leave]
  | none => nilReturn

def Plan.code (p : Plan) (after : Bool) : Program :=
  ⟨if after then p.gate.new else p.gate.old, armCode after (some p.yes), armCode after p.no⟩

-- Both regions share the same local slots and W. A successful interrupt
-- or predicate can change the argument subsequently read by an arm.
structure Env (W E : Type) where
  ops : Composition.Runtime W E
  write : Nat → Value → W → W
  call : Nat → Use W E
  poll : List Value → W → Except (E × W) W

variable (env : Env W E)

def Env.runtime (e : Env W E) : Runtime W E :=
  ⟨e.ops.localRead,e.write,e.call,e.poll⟩

def runArm (code : Array Label) (w : W) : Composition.State W E :=
  if code = nilReturn then
    match env.poll [.nil] w with
    | .ok u => .live [.nil] u
    | .error (e,u) => .exit e u
  else Site.run (Composition.step env.ops) code (.live [] w)

def run (program : Program) (w : W) :=
  resume (fun b => runArm env (if b then program.yes else program.no))
    (eval env.runtime program.gate [] w)

def Prepared (arm : Option Composition.Plan) (w : W) : Prop :=
  ∀ p, arm = some p → Composition.ReadyAt env.ops p w

theorem arm_sound (arm : Option Composition.Plan) (w : W) (ok : Prepared env arm w) :
    Joined (runArm env (armCode false arm) w) (runArm env (armCode true arm) w) := by
  cases arm with
  | none =>
    simp only [armCode, runArm, ↓reduceIte]
    split
    · exact ⟨.ok .nil _,rfl,rfl⟩
    · exact ⟨.exit _ _,rfl,rfl⟩
  | some p =>
    obtain ⟨e,u,a,b⟩ := Composition.composed env.ops p w [] (ok p rfl)
    have dif (after : Bool) : armCode after (some p) ≠ nilReturn := by
      intro eq
      have sizes := congrArg Array.size eq
      cases after <;> simp [armCode, nilReturn, Composition.Plan.new, Composition.Plan.old,
        Composition.Plan.setup, Rule.old, Rule.new] at sizes
    refine ⟨.exit e u, ?_, ?_⟩
    · rw [runArm, if_neg (dif false)]
      change Site.run _ (p.old ++ #[leave]) _ = _
      rw [Site.append,a,Composition.stopped]; rfl
    · rw [runArm, if_neg (dif true)]
      change Site.run _ (p.new ++ #[leave]) _ = _
      rw [Site.append,b,Composition.stopped]; rfl

def Requires (p : Plan) (w : W) : Prop :=
  env.runtime.read p.gate.slot w ≠ .bool false ∧
  (p.gate.saved = none → env.runtime.read p.gate.slot w = .nil → Extra env.runtime w) ∧
  ∀ b u, eval env.runtime p.gate.old [] w = .arm b u →
    Prepared env (if b then some p.yes else p.no) u

theorem composed (p : Plan) (w : W) (ready : Requires env p w) :
    Joined (run env (p.code false) w) (run env (p.code true) w) := by
  obtain ⟨nf,polls,arms⟩ := ready
  refine fork ((aligned env.runtime p.gate w nf).mpr polls) (valid env.runtime p.gate w) ?_
  intro b u hit
  cases b with
  | true => exact arm_sound env (some p.yes) u (arms true u hit)
  | false => exact arm_sound env p.no u (arms false u hit)

end Branches
