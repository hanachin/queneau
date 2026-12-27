import DecisionNil

/-! Restricted symbolic stacks for regions between effects. The only
    unknown token denotes the original truthy value, never an arbitrary
    new choice at each use. Values below it are kept in a separate frame.
    The checker will replay each proposed path against the real PCs. -/
namespace Site.Exec.Decision
open Flow Flow.Machine

inductive Token where
  | nil
  | bool (b : Bool)
  | other
  | symbol (id : Nat)
  deriving DecidableEq, Repr

def classify : Value → Token
  | .nil => .nil
  | .bool b => .bool b
  | _ => .other

def Token.truth : Token → Bool
  | .nil => false
  | .bool b => b
  | .other | .symbol _ => true

-- A false input never creates an opaque token. Interpreting even
-- an unreachable opaque token as truthy makes truth preservation unconditional.
def Token.value (w : Value) : Token → Value
  | .nil => .nil
  | .bool b => .bool b
  | .symbol id => .ref id
  | .other => if w.truth then w else .bool true

theorem restore (w : Value) : (classify w).value w = w := by cases w <;> rfl

theorem truth (w : Value) (t : Token) : (t.value w).truth = t.truth := by
  cases t with
  | nil => rfl
  | bool b => cases b <;> rfl
  | symbol _ => rfl
  | other =>
    simp only [Token.value,Token.truth]
    split
    · assumption
    · rfl

-- A nil guard skips the send for nil only. The opaque input always
-- denotes the original truthy value, so it cannot take that edge.
def Token.takes (t : Token) : Predicate.Jump → Bool
  | .ifTrue => t.truth
  | .ifFalse => !t.truth
  | .ifNil => decide (t = .nil)

theorem test_semantics (w : Value) (x : Token) (kind : Predicate.Jump) :
    branch kind.name (x.value w) = x.takes kind := by
  cases kind with
  | ifTrue => exact truth w x
  | ifFalse => exact congrArg Bool.not (truth w x)
  | ifNil =>
    cases x with
    | nil => rfl
    | bool b => rfl
    | symbol _ => rfl
    | other =>
      have yes := truth w .other
      have ne : Token.other.value w ≠ .nil := by
        intro eq
        rw [eq] at yes
        contradiction
      simp [branch,Predicate.Jump.name,ne,Token.takes]

def all := [Token.nil,.bool false,.bool true,.other]

inductive Input where
  | any
  | load (q : Load)
  | reread (q : Reads.Change) (laws : List String)
  | stable (r : Reads.Receiver) (laws : List String)
  | boolean (src : Answer.Source)
  | call (op : Label) (name : String) (post : Contracts.Return)
  deriving DecidableEq

def Input.code : Input → List Label
  | .any => []
  | .load q => q.code
  | .reread q _ => q.initial
  | .stable r _ => r.base.first :: r.calls
  | .boolean src => src.code
  | .call op .. => [op]

def Input.repeated : Input → Option Reads.Change
  | .reread q _ => some q
  | _ => none

def Input.unrestricted : Input → Option Reads.Receiver
  | .stable r _ => some r
  | _ => none

def Input.extra : Input → List Label
  | .reread q _ => q.again
  | .stable r _ => r.base.next :: r.calls
  | _ => []

def Input.canReplay (g : Input) := !g.extra.isEmpty

def Input.block : Input → Option Nat
  | .any | .load _ | .reread .. | .stable .. => none
  | .boolean src => src.block
  | .call op .. => ReturnLaw.literalBlock op

def clause : Contracts.Return → String
  | .nonNil => "non-nil:"
  | .nonFalse => "non-false:"
  | .truthy => "truthy:"

def Input.required : Input → List String
  | .any | .load _ => []
  | .reread _ laws | .stable _ laws => laws
  | .boolean src => [src.condition]
  | .call _ name post => [clause post ++ name]

-- Name the replay contract from the real operand and the local table.
-- Only the initial expression and its replay are part of this gate.
def repeatLaws (args : List String) (p : Pool) (a : Body) (q : Reads.Change) : Option (List String) := do
  guard (q.filters.isEmpty && q.gates.isEmpty && q.trailer.isEmpty && !q.allowFalse &&
    !q.consumed && !q.excludeNil && q.permitted 4096 args p a)
  let c ← q.contract p a
  if q.pureOK args p a then return c.required q.post args
  return Reads.memoRequired c.result q.post args

-- A pure receiver does not require a result contract when every
-- possible result is checked, including nil and false separately.
def stableLaws (args : List String) (p : Pool) (a : Body) (r : Reads.Receiver) : Option (List String) := do
  guard (r.permitted args p a)
  return (← r.names p a).map ("pure:" ++ ·)

def Input.legal (args : List String) (p : Pool) (a : Body) : Input → Bool
  | .any | .load _ => true
  | .reread q laws => repeatLaws args p a q == some laws
  | .stable r laws => stableLaws args p a r == some laws
  | .boolean src => src.allowed args p
  | .call op name post =>
    (Predicate.Source.returned op name post).permitted 4096 args p

def byResult : Contracts.Return → List Token
  | .nonNil => [.bool false,.bool true,.other]
  | .nonFalse => [.nil,.bool true,.other]
  | .truthy => [.bool true,.other]

def Input.cases : Input → List Token
  | .any | .load _ | .stable .. => all
  | .boolean _ => [.bool false,.bool true]
  | .reread q _ => byResult q.post
  | .call _ _ post => byResult post

def Input.requires {H : Type} (p : Pool) (vm : Runtime H) : Input → Prop
  | .any | .load _ | .reread .. | .stable .. => True
  | .boolean src => Answer.Returns p vm src
  | .call l name post => Pred.Promises p vm (.returned l name post)

theorem shape {post : Contracts.Return} {v : Value}
    (ok : post.info.ok v) : classify v ∈ byResult post := by
  cases post <;> cases v <;> simp_all [Contracts.Return.info,Facts.Info.ok,byResult,classify]
  all_goals rename_i b; cases b <;> simp_all

variable {H : Type} {p : Pool} {vm : Runtime H} {log hist : History} {s t : State H}
  {args : List String} {g : Input}

inductive Action where
  | dup | pop
  | predicate (u : Predicate.Unary)
  | literal (l : Label) (token : Token)
  | onNil (q : NilCall)
  | test (kind : Predicate.Jump) (dest : Nat)
  | jump (dest : Nat)
  deriving DecidableEq

def Action.label : Action → Label
  | .dup => plain "dup"
  | .pop => plain "pop"
  | .predicate u => u.call
  | .literal l _ => l
  | .onNil q => q.label
  | .test kind _ => plain kind.name
  | .jump _ => plain "jump"

def Action.dest : Action → Option Nat
  | .test _ k | .jump k => some k
  | _ => none

def Action.localOnly (allow : Label → Bool) (a : Action) :=
  match a with
  | .literal .. | .predicate _ | .onNil _ => allow a.label
  | _ => true

def Action.isPoll : Action → Bool
  | .test .. | .jump .. => true
  | _ => false

def Action.rule : Action → Option String
  | .predicate u => some u.assumption
  | .onNil q => some q.rule
  | _ => none

def NilCall.tokens (q : NilCall) :=
  match q.arg with
  | none => [Token.nil]
  | some (id,_) => [.symbol id,.nil]

def NilCall.output (q : NilCall) := (q.result.map Token.bool).getD .nil

-- Only consume an actual nil with exactly the selected literal above
-- it. For any other receiver ordinary flow must compare the full send.
def NilCall.invoke (q : NilCall) (xs : List Token) : Option (List Token) := do
  let tail := xs.drop q.tokens.length
  guard (xs = q.tokens ++ tail)
  return q.output::tail

structure Spot where
  pc : Nat
  stack : List Token
  deriving DecidableEq, Repr

structure Cell where
  pc : Nat
  action : Action
  deriving DecidableEq

def Cell.op (c : Cell) : Op := ⟨c.action.label,c.pc,c.action.dest⟩

-- A script cannot touch the stack below the chosen input, even
-- when the surrounding expression is a call with pending arguments.
def applyTest (u : Predicate.Unary) (xs : List Token) : Option (List Token) := do
  let args ← if u.binary then
      match xs with
      | .nil :: rest => some rest
      | _ => none
    else some xs
  let t :: tail := args | none
  return .bool (u.test (t.value .nil)) :: tail

def Cell.move (c : Cell) (xs : List Token) : Option Spot :=
  let next := nextPC c.op
  match c.action, xs with
  | .dup, t::rest => some ⟨next,t::t::rest⟩
  | .pop, _::rest => some ⟨next,rest⟩
  | .predicate u, _ => (applyTest u xs).map fun stk => ⟨next,stk⟩
  | .literal _ t, _ => some ⟨next,t::xs⟩
  | .onNil q, _ => (q.invoke xs).map fun stk => ⟨next,stk⟩
  | .test kind dest, t::rest => some ⟨if t.takes kind then dest else next,rest⟩
  | .jump dest, _ => some ⟨dest,xs⟩
  | _, _ => none

-- At a joint test only the consumed values may differ. Both sides
-- must take the same edge and present equal post-pop states to MRI.
structure Joint where
  kind : Predicate.Jump
  x : Nat
  y : Nat
  deriving DecidableEq

structure Path where
  input : Token
  left : List Cell
  right : List Cell
  joint : Option Joint := none
  -- Re-evaluate the producer after consuming the first test on one side.
  again : Option (Bool × Nat) := none
  deriving DecidableEq

structure Cut where
  gate : Input
  paths : List Path
  deriving DecidableEq

def Path.side (left : Bool) (w : Path) := if left then w.left else w.right

def Cut.cells (left : Bool) (d : Cut) := d.paths.flatMap (Path.side left)
def Cut.used (d : Cut) := d.cells true ++ d.cells false
def Cut.labelsOK (allow : Label → Bool) (d : Cut) :=
  (d.gate.code.all allow && d.gate.extra.all allow) && d.used.all fun c => c.action.localOnly allow
def Cut.required (d : Cut) := (d.gate.required ++ d.used.filterMap (·.action.rule)).eraseDups
def Cut.negates (d : Cut) := d.used.any (·.action == .predicate .negate)
def Cut.requires (p : Pool) (vm : Runtime H) (d : Cut) :=
  d.gate.requires p vm ∧ (∀ c ∈ d.used, ∀ u, c.action = .predicate u → Pred.Standard p vm u) ∧
    ∀ c ∈ d.used, ∀ q, c.action = .onNil q → q.promise p vm
def Cut.mode (d : Cut) :=
  let base := match d.gate with
    | .any | .load _ => 0
    | .reread .. | .stable .. => Reads.mode
    | .boolean src => src.mode
    | .call .. => 32
  d.used.foldl (fun m c => match c.action with
    | .predicate u => m ||| u.flag
    | _ => m) base
def Cut.polls (left : Bool) (d : Cut) :=
  let paired := d.paths.filterMap fun path => path.joint.map fun z => if left then z.x else z.y
  (((d.cells left).filter (·.action.isPoll) |>.map (·.pc)) ++ paired).eraseDups

end Site.Exec.Decision
