import SiteEffects
import SiteAliases

/-! A declared alias applies to one class and two names. The symbols
    occupy distinct slots even when only one spelling occurs on a side.
    The original send and its full prefix must be recovered in both
    images. No check here attempts to load or execute an extension. -/
namespace Site.Methods
open Flow Flow.Machine

inductive Kind where
  | integer | float | string | array
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .integer => "Integer"
  | .float => "Float"
  | .string => "String"
  | .array => "Array"

structure Declaration where
  kind : Kind
  first : String
  second : String
  deriving DecidableEq, Repr

def parse (arg : String) : Option Declaration := do
  let ["method-alias",type,a,b] := arg.splitOn ":" | none
  let some k := [Kind.integer,.float,.string,.array].find? (·.name == type) | none
  guard (!a.isEmpty && !b.isEmpty && a != b)
  return ⟨k,a,b⟩

def extra (args : List String) : Pool := Id.run do
  let mut names := #[]
  for rule in args.filterMap parse do
    for name in [rule.first,rule.second] do
      let sym := symbol name
      unless atoms.contains sym || names.contains sym do names := names.push sym
  return names

-- Direct constants are evaluated by Machine. Duplicating a string
-- or building an array can allocate or raise in the common host.
def literalKind (p : Pool) (v : Value) : Option Kind := do
  match v with
  | .integer _ => some .integer
  | .ref i =>
    match (← p[i]?).tag % 32 with
    | 4 => some .float
    | 5 => some .string
    | 7 => some .array
    | 10 => some .integer
    | _ => none
  | _ => none

def constant (p : Pool) (l : Label) : Option Value :=
  match l.opcode,l.operands with
  | "putobject_INT2FIX_0_",[] => some (.integer 0)
  | "putobject_INT2FIX_1_",[] => some (.integer 1)
  | "putobject",[.word i] => Flow.Machine.literal p i
  | "putnil",[] => some .nil
  | _,_ => none

def creates (p : Pool) (l : Label) : Option Kind := do
  match l.opcode,l.operands with
  | "dupstring",[.word i] | "dupchilledstring",[.word i] =>
    guard ((← p[i]?).tag % 32 == 5)
    return .string
  | "duparray",[.word i] =>
    guard ((← p[i]?).tag % 32 == 7)
    return .array
  | "newarray",[.word _] => some .array
  | _,_ => none

def receiver (p : Pool) (l : Label) : Option Kind :=
  match constant p l with
  | some v => literalKind p v
  | none => creates p l

-- Walk back from the call to suggest its exact argument interval.
-- Only a separately checked forward stack effect can certify it.
def argumentStart (a : Body) (i argc : Nat) : Option Nat := do
  let mut need := argc
  let mut j := i
  for _ in [:i] do
    if need == 0 then return j
    j := j-1
    let (take,give) ← Exec.Stack.Operands.effect (← a.code[j]?).label
    guard (give ≤ need)
    need := need-give+take
  guard (need == 0)
  return j

structure Call where
  kind : Kind
  first : Nat
  second : Nat
  event : Nat
  load : Label
  guarded : Bool
  argc : Nat
  arguments : List Label
  deriving DecidableEq

def Call.guards (q : Call) := if q.guarded then [plain "dup",plain "branchnil"] else []

def Call.labels (q : Call) := (q.load :: (q.guards ++ q.arguments)).toArray

def Call.index (q : Call) (side : Bool) := if side then q.second else q.first

def Call.send (q : Call) (side : Bool) : Label :=
  ⟨"send",q.event,[.call (q.index side+1) 16 q.argc [],.word 0]⟩

def pairs (args : List String) (kind : Kind) :=
  (args.filterMap parse).filterMap fun d =>
    if d.kind == kind then some (symbol d.first,symbol d.second) else none

def Declared (args : List String) (p : Pool) (kind : Kind) (x y : Nat) :=
  match p[x]?,p[y]? with
  | some a,some b =>
    let key := Site.NamePairs.key (pairs args kind)
    decide (a ≠ b ∧ key a = key b)
  | _,_ => false

theorem path {args : List String} {p : Pool} {kind : Kind} {x y : Nat}
    (ok : Declared args p kind x y) :
    ∃ a b, p[x]? = some a ∧ p[y]? = some b ∧ a ≠ b ∧
      Site.NamePairs.Connected (pairs args kind) a b := by
  unfold Declared at ok
  split at ok
  · simp only [decide_eq_true_eq] at ok
    exact ⟨_,_,by assumption,by assumption,ok.1,Site.NamePairs.exact_iff.mp ok.2⟩
  · contradiction

def Call.valid (q : Call) (args : List String) (p : Pool) :=
  q.first != q.second && Declared args p q.kind q.first q.second &&
    decide (receiver p q.load = some q.kind) && decide (Exec.Stack.Operands.height q.arguments.reverse = some q.argc)

def suggest (p : Pool) (a b : Body) (i : Nat) : Option (Nat × Call) := do
  let ⟨"send",e,[.call (x+1) 16 argc [],.word 0]⟩ := (← a.code[i]?).label | none
  let ⟨"send",_,[.call (y+1) 16 _ [],.word 0]⟩ := (← b.code[i]?).label | none
  let start ← argumentStart a i argc
  guard (0 < start)
  let before := start-1
  let guarded := decide ((← a.code[before]?).label = plain "branchnil")
  guard (!guarded || before ≥ 2)
  let j := if guarded then before-2 else before
  let load := (← a.code[j]?).label
  let kind ← receiver p load
  let actual := (a.code.extract (before+1) i).toList.map Op.label
  return (j,⟨kind,x,y,e,load,guarded,argc,actual⟩)

end Site.Methods
