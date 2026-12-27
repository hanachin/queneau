import BodyAnswers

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
  deriving DecidableEq, Repr

def classify : Value → Token
  | .nil => .nil
  | .bool b => .bool b
  | _ => .other

def Token.truth : Token → Bool
  | .nil => false
  | .bool b => b
  | .other => true

-- A false input never creates an opaque token. Interpreting even
-- an unreachable opaque token as truthy makes truth preservation unconditional.
def Token.value (w : Value) : Token → Value
  | .nil => .nil
  | .bool b => .bool b
  | .other => if w.truth then w else .bool true

theorem restore (w : Value) : (classify w).value w = w := by cases w <;> rfl

theorem truth (w : Value) (t : Token) : (t.value w).truth = t.truth := by
  cases t with
  | nil => rfl
  | bool b => cases b <;> rfl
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
  | boolean (src : Answer.Source)
  | call (op : Label) (name : String) (post : Contracts.Return)
  deriving DecidableEq

def Input.code : Input → List Label
  | .any => []
  | .boolean src => src.code
  | .call op .. => [op]

def Input.block : Input → Option Nat
  | .any => none
  | .boolean src => src.block
  | .call op .. => ReturnLaw.literalBlock op

def clause : Contracts.Return → String
  | .nonNil => "non-nil:"
  | .nonFalse => "non-false:"
  | .truthy => "truthy:"

def Input.required : Input → List String
  | .any => []
  | .boolean src => [src.condition]
  | .call _ name post => [clause post ++ name]

def Input.legal (args : List String) (p : Pool) : Input → Bool
  | .any => true
  | .boolean src => src.allowed args p
  | .call op name post =>
    (Predicate.Source.returned op name post).permitted 4096 args p

def Input.cases : Input → List Token
  | .any => all
  | .boolean _ => [.bool false,.bool true]
  | .call _ _ .nonNil => [.bool false,.bool true,.other]
  | .call _ _ .nonFalse => [.nil,.bool true,.other]
  | .call _ _ .truthy => [.bool true,.other]

def Input.requires {H : Type} (p : Pool) (vm : Runtime H) : Input → Prop
  | .any => True
  | .boolean src => Answer.Returns p vm src
  | .call l name post => Pred.Promises p vm (.returned l name post)

theorem shape {post : Contracts.Return} {v : Value} {l : Label} {name : String}
    (ok : post.info.ok v) : classify v ∈ (Input.call l name post).cases := by
  cases post <;> cases v <;> simp_all [Contracts.Return.info,Facts.Info.ok,Input.cases,classify]
  all_goals rename_i b; cases b <;> simp_all

variable {H : Type} {p : Pool} {vm : Runtime H} {log hist : History} {s t : State H}
  {args : List String} {g : Input}

theorem input (ok : g.legal args p) (law : g.requires p vm)
    (exec : along p vm g.code (.live s log) = .live t hist) :
    (g = .any ∧ t.stack = []) ∨ ∃ w xs, t.stack = w :: xs ∧ classify w ∈ g.cases := by
  cases g with
  | any =>
    cases h : t.stack with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons w xs =>
      refine .inr ⟨w,xs,rfl,?_⟩
      cases w <;> simp [classify,Input.cases,all]
  | boolean src =>
    have name : src.named p := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨b,xs,h⟩ := Answer.exact name law exec
    exact .inr ⟨.bool b,xs,h,by cases b <;> simp [classify,Input.cases]⟩
  | call l name post =>
    simp only [Input.legal,Predicate.Source.permitted,Bool.and_eq_true] at ok
    simp only [Input.code,along,List.foldl_cons,List.foldl_nil] at exec
    cases go : (step p vm l s).2 with
    | stop => simp [scalar,go] at exec
    | take k state =>
      have zero := Pred.first ok.2 go
      subst k
      obtain ⟨w,xs,stk,known⟩ := law s state go
      simp [scalar,go] at exec
      obtain ⟨rfl,rfl⟩ := exec
      exact .inr ⟨w,xs,stk,shape known⟩

inductive Action where
  | dup | pop | negate
  | literal (l : Label) (token : Token)
  | test (kind : Predicate.Jump) (dest : Nat)
  | jump (dest : Nat)
  deriving DecidableEq

def Action.label : Action → Label
  | .dup => plain "dup"
  | .pop => plain "pop"
  | .negate => Predicate.Unary.negate.call
  | .literal l _ => l
  | .test kind _ => plain kind.name
  | .jump _ => plain "jump"

def Action.dest : Action → Option Nat
  | .test _ k | .jump k => some k
  | _ => none

def Action.localOnly (allow : Label → Bool) (a : Action) :=
  match a with
  | .literal .. | .negate => allow a.label
  | _ => true

def Action.isPoll : Action → Bool
  | .test .. | .jump .. => true
  | _ => false

def Action.rule : Action → Option String
  | .negate => some Predicate.Unary.negate.assumption
  | _ => none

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
def Cell.move (c : Cell) (xs : List Token) : Option Spot :=
  let next := nextPC c.op
  match c.action, xs with
  | .dup, t::rest => some ⟨next,t::t::rest⟩
  | .pop, _::rest => some ⟨next,rest⟩
  | .negate, t::rest => some ⟨next,.bool (!t.truth)::rest⟩
  | .literal _ t, _ => some ⟨next,t::xs⟩
  | .test kind dest, t::rest => some ⟨if t.takes kind then dest else next,rest⟩
  | .jump dest, _ => some ⟨dest,xs⟩
  | _, _ => none

structure Path where
  input : Token
  left : List Cell
  right : List Cell
  deriving DecidableEq

structure Cut where
  gate : Input
  paths : List Path
  deriving DecidableEq

def Path.side (left : Bool) (w : Path) := if left then w.left else w.right

def Cut.cells (left : Bool) (d : Cut) := d.paths.flatMap (Path.side left)
def Cut.used (d : Cut) := d.cells true ++ d.cells false
def Cut.labelsOK (allow : Label → Bool) (d : Cut) :=
  d.gate.code.all allow && d.used.all fun c => c.action.localOnly allow
def Cut.required (d : Cut) := (d.gate.required ++ d.used.filterMap (·.action.rule)).eraseDups
def Cut.negates (d : Cut) := d.used.any (·.action == .negate)
def Cut.requires (p : Pool) (vm : Runtime H) (d : Cut) :=
  d.gate.requires p vm ∧ (d.negates → Pred.Standard p vm .negate)
def Cut.mode (d : Cut) :=
  let base := match d.gate with
    | .any => 0
    | .boolean src => src.mode
    | .call .. => 32
  if d.negates then base ||| Predicate.Unary.negate.flag else base
def Cut.polls (left : Bool) (d : Cut) :=
  ((d.cells left).filter (·.action.isPoll) |>.map (·.pc)).eraseDups

end Site.Exec.Decision
