import SiteReads

/-! A retained producer followed by any number of operations on its
    value. Only an ordinary zero-argument send with a declared identity
    law can disappear. The producer may have arbitrary effects or fail.
    A return declaration does not establish identity, or vice versa. -/
namespace Site.Identity
open Flow Flow.Machine

def mode := 2097152

structure Contract where
  type : String
  name : String
  deriving DecidableEq

def identifier (s : String) := !s.isEmpty && !s.contains ':'

def usable (type : String) :=
  identifier type && !["NilClass","FalseClass","TrueClass"].contains type

def identityPair (s : String) : Option Contract := do
  let ["identity",k,n] := s.splitOn ":" | none
  guard (usable k && identifier n)
  return ⟨k,n⟩

def resultPair (s : String) : Option Contract := do
  let ["returns",n,k] := s.splitOn ":" | none
  guard (usable k && identifier n)
  return ⟨k,n⟩

def enabled (args : List String) :=
  args.any fun s => (identityPair s).isSome || (resultPair s).isSome

-- A method can be identity on several classes. A global result
-- declaration for the same name must agree with every such class.
def consistent (args : List String) :=
  let results := args.filterMap resultPair
  results.all fun c => (results ++ args.filterMap identityPair).all fun d =>
    c.name != d.name || c.type == d.type

-- Reserve symbols for deleted calls, without merging distinct values
-- of the receiver. Alias declarations may reserve the same symbols.
def extra (args : List String) : Pool := Id.run do
  let mut out := Methods.extra args
  for pair in args.filterMap identityPair do
    let v := symbol pair.name
    unless atoms.contains v || out.contains v do out := out.push v
  return out

def literal (p : Pool) (v : Value) : Option String := do
  if let some k := Methods.literalKind p v then return k.name
  let .ref i := v | none
  match (← p[i]?).tag % 32 with
  | 8 => return "Hash"
  | 14 => return "Complex"
  | 15 => return "Rational"
  | 20 => return "Symbol"
  | _ => none

def creates (p : Pool) (l : Label) : Option String := do
  if let some k := Methods.creates p l then return k.name
  match l.opcode,l.operands with
  | "duphash",[.word i] =>
    guard ((← p[i]?).tag % 32 == 8)
    return "Hash"
  | "newhash",[.word _] => return "Hash"
  | "concatstrings",[.word _] => return "String"
  | "intern",[] => return "Symbol"
  | _,_ => none

-- Positional arguments only, no block, no keyword or splat flags.
-- All the argument effects and the complete send stay in the image.
def methodName (p : Pool) (l : Label) : Option String := do
  let ⟨"send",_,[.call (i+1) f _ [],.word 0]⟩ := l | none
  guard ([16,20,28].contains f)
  sym p i

inductive Basis where
  | constant (v : Value)
  | created
  | returned (name : String)
  deriving DecidableEq

structure Source where
  type : String
  basis : Basis
  deriving DecidableEq

def Source.valid (q : Source) (args : List String) (p : Pool) (l : Label) : Bool :=
  match q.basis with
  | .constant v => decide (Methods.constant p l = some v ∧ literal p v = some q.type)
  | .created => decide (creates p l = some q.type)
  | .returned name =>
    decide (methodName p l = some name ∧ Contract.mk q.type name ∈ args.filterMap resultPair)

def source (args : List String) (p : Pool) (l : Label) : Option Source := do
  if let some v := Methods.constant p l then return ⟨← literal p v,.constant v⟩
  if let some k := creates p l then return ⟨k,.created⟩
  let name ← methodName p l
  let c ← (args.filterMap resultPair).find? (·.name == name)
  return ⟨c.type,.returned name⟩

structure Call where
  id : Nat
  name : String
  deriving DecidableEq

def Call.label (c : Call) : Label := ⟨"send",0,[.call (c.id+1) 16 0 [],.word 0]⟩

def Call.valid (c : Call) (args : List String) (p : Pool) (type : String) :=
  decide (sym p c.id = some c.name ∧ Contract.mk type c.name ∈ args.filterMap identityPair)

inductive Piece where
  | test (jump : Predicate.Jump)
  | invoke (call : Call)
  deriving DecidableEq

def Piece.code : Piece → List Label
  | .test j => Fallthrough.test j
  | .invoke c => [c.label]

def Piece.valid (args : List String) (p : Pool) (type : String) : Piece → Bool
  | .test j => Fallthrough.extendsInfo .truthy j
  | .invoke c => c.valid args p type

def Piece.isCall : Piece → Bool
  | .invoke _ => true
  | _ => false

structure Change where
  load : Label
  info : Source
  left : List Piece
  right : List Piece
  deriving DecidableEq

def Change.old (q : Change) := q.load :: q.left.flatMap Piece.code
def Change.new (q : Change) := q.load :: q.right.flatMap Piece.code

def Change.meaningful (q : Change) :=
  match q.info.basis with
  | .returned _ => true
  | _ => (q.left ++ q.right).any Piece.isCall

def Change.permitted (q : Change) (m : Nat) (args : List String) (p : Pool) :=
  (m == mode || m == 4096 && enabled args) && q.meaningful && consistent args && decide (q.left ≠ q.right) &&
    q.info.valid args p q.load && q.left.all (Piece.valid args p q.info.type) &&
    q.right.all (Piece.valid args p q.info.type)

def Change.requires (q : Change) : List String :=
  let initial := match q.info.basis with
    | .returned name => ["returns:" ++ name ++ ":" ++ q.info.type]
    | _ => []
  let names := (q.left ++ q.right).filterMap fun s => match s with
    | .test _ => none
    | .invoke c => some ("identity:" ++ q.info.type ++ ":" ++ c.name)
  initial ++ names.eraseDups

structure Edit where
  start : Nat
  change : Change

def Edit.check (e : Edit) (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  e.change.permitted m args p && Reads.matchesAt a e.start e.change.old && Reads.matchesAt b e.start e.change.new

def Edit.left (e : Edit) (a : Body) :=
  collapse a e.start (e.start+e.change.old.length) .fallthrough

def Edit.right (e : Edit) (b : Body) :=
  collapse b e.start (e.start+e.change.new.length) .fallthrough

private def next (args : List String) (p : Pool) (type : String) (b : Body) (i : Nat) : Option Piece := do
  let l := (← b.code[i]?).label
  if l = plain "dup" then
    let branch := (← b.code[i+1]?).label
    let j ← [Predicate.Jump.ifFalse,.ifNil].find? (fun j => decide (branch = plain j.name))
    return .test j
  let ⟨"send",0,[.call (slot+1) 16 0 [],.word 0]⟩ := l | none
  let call : Call := ⟨slot,← sym p slot⟩
  guard (call.valid args p type)
  return .invoke call

def scan (args : List String) (p : Pool) (type : String) (b : Body) (start : Nat) : List Piece := Id.run do
  let mut i := start
  let mut result := []
  for _ in [start:b.code.size] do
    let some piece := next args p type b i | break
    result := piece :: result
    i := i+piece.code.length
  return result.reverse

def search (args : List String) (p : Pool) (a b : Body) (i : Nat) : Option Edit := do
  -- A common &. immediately before the mismatch can still be
  -- justified by the last result. Re-include the entire test, with its
  -- real target. The validator never treats a common prefix as typed.
  let mut j := i
  for _ in [:i] do
    guard (0 < j)
    let load := (← a.code[j-1]?).label
    if let some info := source args p load then
      let left := scan args p info.type a j
      let right := scan args p info.type b j
      if left ≠ right then return ⟨j-1,load,info,left,right⟩
    if ["branchunless","branchnil"].contains load.opcode then
      guard (2 ≤ j && decide ((← a.code[j-2]?).label = plain "dup"))
      j := j-2
    else
      let some name := methodName p load | none
      guard ((args.filterMap identityPair).any (·.name == name))
      j := j-1
  none

end Site.Identity
