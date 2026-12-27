import SiteMeaning
import experiments.Contexts

/-! Conditional semantics of two nested Site rules. The interpreter runs
    the original labels, including the saved operands below the string.
    W includes the heap, locals and ordered observable effects. E includes
    the propagated exception, cause and any observable backtrace. -/
namespace Composition
open Flow Flow.Machine Contexts Site

structure Plan where
  event : Nat
  path : Nat
  lit : Nat
  slot : Nat
  deriving Repr

def Plan.setup (p : Plan) :=
  #[plain "putself" p.event, word "opt_getconstant_path" p.path]

def Plan.message (p : Plan) : Rule :=
  .leading (word "putobject" p.lit) #[word "getlocal_WC_0" p.slot] none

def Plan.old (p : Plan) := (Rule.exception (p.setup ++ p.message.old) 1).old
def Plan.new (p : Plan) := (Rule.exception (p.setup ++ p.message.new) 1).new

inductive State (W E : Type) where
  | live (stack : List Value) (world : W)
  | exit (reason : E) (world : W)
  | invalid

-- String#+ uses implicit conversion, interpolation uses two different VM
-- operations. Both combine compatible bytes into a new mutable string of
-- the same encoding. Allocation is observable and may itself fail.
structure Runtime (W E : Type) where
  self : Value
  lookup : Nat → W → Outcome W E
  literal : Nat → Value
  localRead : Nat → W → Value
  bytes : Value → W → Option Bytes
  implicitString : Use W E
  objToString : Use W E
  anyToString : Value → Use W E
  allocate : Bytes → W → Outcome W E
  construct : Value → Use W E
  classException : Value → Use W E
  instanceException : Use W E
  deliver : Value → Value → W → E × W

variable {W E : Type} (r : Runtime W E)

def push (xs : List Value) : Outcome W E → State W E
  | .ok v w => .live (v :: xs) w
  | .exit e w => .exit e w

def raiseWith (receiver : Value) : Outcome W E → State W E
  | .ok v w =>
    let (e, u) := r.deliver receiver v w
    .exit e u
  | .exit e w => .exit e w

def join (xs : List Value) (a b : Value) (w : W) : State W E :=
  match r.bytes a w, r.bytes b w with
  | some left, some right => push xs (r.allocate (left ++ right) w)
  | _, _ => .invalid

def plus (xs : List Value) (a : Value) : Outcome W E → State W E
  | .ok b w => join r xs a b w
  | .exit e w => .exit e w

-- Kernel#raise with one argument processes an instance (including the
-- string check), with two it calls the class factory. Only successful
-- preparation enters the common exception delivery operation.
def execute (l : Label) (xs : List Value) (w : W) : State W E :=
  match l.opcode, l.operands, xs with
  | "putself", [], _ => .live (r.self :: xs) w
  | "opt_getconstant_path", [.word k], _ => push xs (r.lookup k w)
  | "putobject", [.word k], _ => .live (r.literal k :: xs) w
  | "getlocal_WC_0", [.word k], _ => .live (r.localRead k w :: xs) w
  | "dup", [], v :: _ => .live (v :: xs) w
  | "objtostring", _, v :: rest =>
    if l = convert[1] then push rest (r.objToString v w) else .invalid
  | "anytostring", [], v :: orig :: rest => push rest (r.anyToString orig v w)
  | "concatstrings", [.word 2], b :: a :: rest => join r rest a b w
  | "send", _, b :: a :: rest =>
    if l = send "+" 1 then plus r rest a (r.implicitString b w)
    else if l = send "new" 1 then push rest (r.construct a b w)
    else if l = send "raise" 1 20 then raiseWith r a (r.instanceException b w)
    else if l = send "raise" 2 20 then
      match rest with
      | receiver :: _ => raiseWith r receiver (r.classException a b w)
      | _ => .invalid
    else .invalid
  | _, _, _ => .invalid

def step (l : Label) : State W E → State W E
  | .live xs w => execute r l xs w
  | .exit e w => .exit e w
  | .invalid => .invalid

theorem stopped (code : Array Label) (e : E) (w : W) :
    run (step r) code (.exit e w) = .exit e w := by
  unfold Site.run
  rw [← Array.foldl_toList]
  induction code.toList with
  | nil => rfl
  | cons _ _ ih => exact ih

-- No identity assumption about temporary references. Only the bytes
-- are consumed. The world (including effects) must still match exactly.
inductive TextResult : Outcome W E → Outcome W E → Prop where
  | failed (e w) : TextResult (.exit e w) (.exit e w)
  | strings {a b w bs} (one : r.bytes a w = some bs) (two : r.bytes b w = some bs) :
      TextResult (.ok a w) (.ok b w)

def conversion (v : Value) (w : W) := (r.objToString v w).bind (r.anyToString v)

-- Obtain an explicit outcome for the message, including failed conversion
-- or allocation. Missing string operands can never justify equivalence.
def Message (lit : Value) (input out : Outcome W E) : Prop :=
  match input with
  | .exit e w => out = .exit e w
  | .ok v w => ∃ a b, r.bytes lit w = some a ∧ r.bytes v w = some b ∧
      out = r.allocate (a ++ b) w

def Converted (p : Plan) (w : W) (out : Outcome W E) : Prop :=
  let arg := r.localRead p.slot w
  let input := r.implicitString arg w
  TextResult r input (conversion r arg w) ∧ Message r (r.literal p.lit) input out

theorem interpolation (p : Plan) (xs : List Value) (w : W) :
    run (step r) p.message.new (.live xs w) =
      plus r xs (r.literal p.lit) (conversion r (r.localRead p.slot w) w) := by
  let v := r.localRead p.slot w
  change step r (word "concatstrings" 2)
    (step r (plain "anytostring") (push (v :: r.literal p.lit :: xs) (r.objToString v w))) =
    plus r xs (r.literal p.lit) ((r.objToString v w).bind (r.anyToString v))
  cases r.objToString v w with
  | exit => rfl
  | ok s u =>
    change step r (word "concatstrings" 2) (push (r.literal p.lit :: xs) (r.anyToString v s u)) =
      plus r xs (r.literal p.lit) (r.anyToString v s u)
    cases r.anyToString v s u <;> rfl

theorem message (p : Plan) (xs : List Value) (w : W) (out : Outcome W E)
    (h : Converted r p w out) :
    run (step r) p.message.old (.live xs w) = push xs out ∧
    run (step r) p.message.new (.live xs w) = push xs out := by
  rw [interpolation]
  change plus r xs (r.literal p.lit) (r.implicitString (r.localRead p.slot w) w) = _ ∧ _
  have sameBytes (x y : Outcome W E) (eq : TextResult r x y)
      (made : Message r (r.literal p.lit) x out) :
      plus r xs (r.literal p.lit) x = push xs out ∧ plus r xs (r.literal p.lit) y = push xs out := by
    cases eq with
    | failed e u => subst out; exact ⟨rfl,rfl⟩
    | strings a b =>
      obtain ⟨l,v,lit,read,done⟩ := made
      rw [a] at read
      cases read
      simp [plus, join, lit, a, b, done]
  exact sameBytes _ _ h.1 h.2

-- These are pointwise dispatch obligations. In particular, no contract
-- on an unexecuted method is required on an exceptional path.
def Factory (cls msg : Value) (w : W) : Prop :=
  r.classException cls msg w = r.construct cls msg w ∧
  ∀ obj u, r.construct cls msg w = .ok obj u → r.instanceException obj u = .ok obj u

def Before := #[send "new" 1, send "raise" 1 20]
def After := #[send "raise" 2 20]

def Ends (x y : State W E) := ∃ e u, x = .exit e u ∧ y = .exit e u

theorem factory (cls msg : Value) (w : W) (xs : List Value)
    (ready : Factory r cls msg w) :
    Ends (run (step r) Before (.live (msg :: cls :: r.self :: xs) w))
         (run (step r) After (.live (msg :: cls :: r.self :: xs) w)) := by
  change Ends (step r (send "raise" 1 20)
      (push (r.self :: xs) (r.construct cls msg w)))
      (raiseWith r r.self (r.classException cls msg w))
  rw [ready.1]
  cases h : r.construct cls msg w with
  | exit e u => exact ⟨e,u,rfl,rfl⟩
  | ok obj u =>
    change Ends (raiseWith r r.self (r.instanceException obj u))
      (raiseWith r r.self (.ok obj u))
    rw [ready.2 obj u h]
    exact ⟨_,_,rfl,rfl⟩

-- A cut rule for stack-producing computations. Both programs may change
-- on either side of the cut. On failure the suffixes are entirely unused.
theorem cut {l l' k k' : Array Label} {s : State W E}
    {xs : List Value} {out : Outcome W E}
    (post : State W E → State W E → Prop)
    (failed : ∀ e w, post (.exit e w) (.exit e w))
    (made : run (step r) l s = push xs out ∧ run (step r) l' s = push xs out)
    (next : ∀ v w, out = .ok v w →
      post (run (step r) k (.live (v :: xs) w)) (run (step r) k' (.live (v :: xs) w))) :
    post (run (step r) (l ++ k) s) (run (step r) (l' ++ k') s) := by
  rw [Site.append, Site.append, made.1, made.2]
  cases out with
  | exit e w =>
    simp only [push, stopped]
    exact failed e w
  | ok v w => exact next v w rfl

def ReadyAt (p : Plan) (w : W) : Prop :=
  ∀ cls u, r.lookup p.path w = .ok cls u →
    ∃ out, Converted r p u out ∧
      ∀ msg t, out = .ok msg t → Factory r cls msg t

-- The actual, uncollapsed old and new windows. In particular the factory
-- is checked at t, not at the start or just after constant lookup.
theorem composed (p : Plan) (w : W) (xs : List Value) (ready : ReadyAt r p w) :
    Ends (run (step r) p.old (.live xs w)) (run (step r) p.new (.live xs w)) := by
  change Ends (run (step r) ((p.setup ++ p.message.old) ++ Before) (.live xs w))
    (run (step r) ((p.setup ++ p.message.new) ++ After) (.live xs w))
  have setup : run (step r) p.setup (.live xs w) = push (r.self :: xs) (r.lookup p.path w) := rfl
  rw [Array.append_assoc, Array.append_assoc, Site.append, Site.append _ p.setup, setup]
  cases found : r.lookup p.path w with
  | exit e u => exact ⟨e,u,stopped r _ e u,stopped r _ e u⟩
  | ok cls u =>
    obtain ⟨out, text, valid⟩ := ready cls u found
    exact cut r Ends (fun e w => ⟨e,w,rfl,rfl⟩) (message r p (cls :: r.self :: xs) u out text)
      (fun msg t ok => factory r cls msg t xs (valid msg t ok))

-- Sufficient conditions for the ordinary String case. A successful
-- conversion yields a borrowed value, but the final message is allocated
-- separately. Even here lookup, allocation and construction may all fail.
theorem ready_of_string (p : Plan) (w : W)
    (ordinary : ∀ cls u, r.lookup p.path w = .ok cls u →
      let arg := r.localRead p.slot u
      ∃ a b, r.bytes (r.literal p.lit) u = some a ∧ r.bytes arg u = some b ∧
        r.implicitString arg u = .ok arg u ∧ r.objToString arg u = .ok arg u ∧
        r.anyToString arg arg u = .ok arg u ∧
        ∀ msg t, r.allocate (a ++ b) u = .ok msg t → Factory r cls msg t) :
    ReadyAt r p w := by
  intro cls u found
  obtain ⟨a,b,lit,bytes,imp,obj,any,ok⟩ := ordinary cls u found
  refine ⟨r.allocate (a ++ b) u,?_,ok⟩
  simp only [Converted, conversion, imp, obj, Outcome.bind, any]
  exact ⟨.strings bytes bytes, a,b,lit,bytes,rfl⟩

end Composition
