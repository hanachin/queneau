import SiteFallthrough
import SiteCaches

/-! Common reads on both sides of a short circuit. The second read
    is removed only when it can be replayed without observable effects.
    Distinguish variables, implicit calls and constant paths explicitly. -/
namespace Site
open Flow

def sym (p : Pool) (i : Nat) : Option String := do
  let v ← p[i]?
  guard (v.tag == 84 && v.fields == #[2,1])
  String.fromUTF8? v.bytes

def pathName (p : Pool) (f : Body) (l : Label) : Option String := do
  let ⟨"opt_getconstant_path",_,[.word i]⟩ := l | none
  let (root,parts) ← (← paths f.frame.paths)[i]?
  let names ← parts.mapM (sym p)
  guard (!names.isEmpty && names.all (fun n => !n.isEmpty && !n.contains ':'))
  return (if root == 1 then "::" else "") ++ String.intercalate "::" names.toList

namespace Reads

def mode := 262144

inductive Input where
  | self (event : Nat)
  | local (slot event : Nat)
  | external (first next : Label)
  deriving DecidableEq

def Input.first : Input → Label
  | .self e => plain "putself" e
  | .local n e => word "getlocal_WC_0" (n+3) e
  | .external l _ => l

def Input.next : Input → Label
  | .self _ => plain "putself"
  | .local n _ => word "getlocal_WC_0" (n+3)
  | .external _ l => l

def input (old again : Label) : Input :=
  match old with
  | ⟨"putself",e,[]⟩ => .self e
  | ⟨"getlocal_WC_0",e,[.word (n+3)]⟩ => .local n e
  | l => .external l again

def Input.cache : Input → Option Nat
  | .external _ ⟨"getinstancevariable",_,[_,.word i]⟩ => some i
  | _ => none

def fieldName (p : Pool) (b : Body) (l : Label) : Option String := do
  match l with
  | ⟨"getinstancevariable",_,[.word i,.word _]⟩ | ⟨"getclassvariable",_,[.word i,.word _]⟩
  | ⟨"getglobal",_,[.word i]⟩ => sym p i
  | ⟨"opt_getconstant_path",_,_⟩ => return "const:" ++ (← pathName p b l)
  | _ => none

-- For positional slots the removed instruction owns one slot.
-- For a shared, sparse or reordered table keep the stricter check:
-- only the final cache with a single use can be removed.
private def sameStorage (b : Body) (first again : Label) :=
  match first,again with
  | ⟨"getinstancevariable",_,[.word i,.word a]⟩,⟨"getinstancevariable",_,[.word j,.word c]⟩ =>
    i == j && ((a == Caches.token && c == Caches.token && (b.frame.metadata[16]?).any (· ≥ 2)) ||
      (a < c && b.frame.metadata[16]? == some (c+1) &&
        (b.code.filter fun (op : Op) => Caches.slot op.label == some c).size == 1))
  | _,_ => first.opcode != "getinstancevariable" && first.opcode == again.opcode &&
    decide (first.operands = again.operands)

def externalName (p : Pool) (b : Body) (first again : Label) : Option String := do
  guard (sameStorage b first again)
  let name ← fieldName p b first
  guard (fieldName p b again == some name)
  return name

def callName (p : Pool) (l : Label) : Option String := do
  let ⟨"send",_,[.call (i+1) flags 0 [],.word 0]⟩ := l | none
  guard ([16,20,28].contains flags)
  sym p i

structure Change where
  base : Input
  calls : List Label
  trailer : List Predicate.Jump
  consumed : Bool
  -- With a copy on the stack the nil exit can either be linked to
  -- its counterpart, or ruled out by the declared result condition.
  excludeNil : Bool
  filters : List Predicate.Unary
  allowFalse : Bool
  deriving DecidableEq

def Change.strong (q : Change) := q.consumed || q.excludeNil

-- Separate the property needed on the value from the property of
-- its test. A successful !x.nil? tells us nothing about x != false.
def Change.post (q : Change) : Contracts.Return :=
  if q.allowFalse then .nonNil else if q.strong then .truthy else .nonFalse

def Change.onFallthrough (q : Change) : Contracts.Return :=
  if q.allowFalse then .nonNil else .truthy

def Change.legal (q : Change) : Bool :=
  if q.consumed then
    (Predicate.apply q.filters (.integer 0)).truth &&
      (!q.allowFalse || (Predicate.apply q.filters (.bool false)).truth)
  else q.filters.isEmpty && !q.allowFalse

def Change.authorized (q : Change) (m : Nat) (args : List String) (p : Pool) :=
  q.legal && q.filters.all fun u => m == 4096 && args.contains u.assumption &&
    decide (p[atomId (symbol u.name)]? = some (symbol u.name))

def Change.initial (q : Change) := q.base.first :: q.calls
def Change.again (q : Change) := q.base.next :: q.calls
def Change.before (q : Change) := q.initial ++ [plain "dup"]
def Change.operand (q : Change) := if q.consumed then q.initial else q.before
def Change.tested (q : Change) := q.operand ++ q.filters.flatMap Predicate.Unary.code
def Change.rest (q : Change) := if q.consumed then q.again else plain "pop" :: q.again
def Change.old (q : Change) :=
  q.tested ++ plain "branchunless" :: q.rest ++ q.trailer.flatMap Fallthrough.test
def Change.afterRead (q : Change) (u : Nat) := u - q.trailer.length * 3
def Change.slack (q : Change) := if q.consumed then 1 else 0
def Change.new (q : Change) := q.before ++ [plain "branchnil"]

structure Contract where
  pureReads : List String
  result : String
  deriving DecidableEq

def Input.request (i : Input) (p : Pool) (b : Body) : Option (String × List String) :=
  match i with
  | .self _ => pure ("",[])
  | .local n _ => do
    guard (n < b.frame.locals.size)
    let id ← b.frame.locals[b.frame.locals.size-1-n]?
    pure ("local:" ++ (← sym p id),[])
  | .external a c => do
    let name ← externalName p b a c
    pure (name,[name])

def Change.contract (q : Change) (p : Pool) (b : Body) : Option Contract := do
  let names ← q.calls.mapM (callName p)
  let (first,prior) ← q.base.request p b
  let last := names.getLast?.getD first
  guard (!last.isEmpty)
  return ⟨prior ++ names,last⟩

def postName (need : Contracts.Return) (name : String) (args : List String) :=
  match need with
  | .nonNil => "non-nil:" ++ name
  | .nonFalse => if args.contains ("non-false:" ++ name) then "non-false:" ++ name else "truthy:" ++ name
  | .truthy => "truthy:" ++ name

def Contract.required (c : Contract) (need : Contracts.Return) (args : List String) :=
  c.pureReads.map ("pure:" ++ ·) ++ [postName need c.result args]

def enabled (args : List String) := args.any fun s =>
  s.startsWith "pure:" || s.startsWith "unobserved-repeat:" || s.startsWith "non-false:local:" ||
  s.startsWith "non-nil:local:" || s.startsWith "truthy:local:"

-- A cache fill can change the world before a second invocation. Only
-- self can be reloaded here without consulting the modified environment.
def Change.memoName (q : Change) (p : Pool) : Option String :=
  match q.base,q.calls with
  | .self _,[l] => callName p l
  | _,_ => none

def memoRequired (name : String) (need : Contracts.Return) (args : List String) :=
  ["unobserved-repeat:" ++ name,postName need name args]

def Change.pureOK (q : Change) (args : List String) (p : Pool) (a : Body) :=
  (q.contract p a).any fun c => (c.required q.post args).all args.contains

def Change.memoOK (q : Change) (args : List String) (p : Pool) :=
  !q.allowFalse && (q.memoName p).any fun name => (memoRequired name q.post args).all args.contains

def Change.permitted (q : Change) (m : Nat) (args : List String) (p : Pool) (a : Body) :=
  (m == mode || m == 4096 && enabled args) && q.authorized m args p &&
    (q.pureOK args p a || q.memoOK args p)

structure Edit where
  start : Nat
  change : Change

def matchesAt (b : Body) (start : Nat) (ls : List Label) :=
  decide (((b.code.extract start (start+ls.length)).map Op.label).toList = ls)

def Edit.check (e : Edit) (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  e.change.permitted m args p a && matchesAt a e.start e.change.old &&
    matchesAt b e.start e.change.new

def Edit.left (e : Edit) (a : Body) : Option Body := do
  let q := e.change
  let mark := if q.strong then Marker.fallthrough else .testAt q.before.length
  let b ← collapse a e.start (e.start+q.old.length) mark
  match q.base.cache with
  | none => return b
  | some _ =>
    let some (n+1) := b.frame.metadata[16]? | none
    return {b with frame := {b.frame with metadata := b.frame.metadata.setIfInBounds 16 n}}

def Edit.right (e : Edit) (b : Body) :=
  collapse b e.start (e.start+e.change.new.length) (if e.change.strong then .fallthrough else .conditional)

def search (args : List String) (p : Pool) (a : Body) (j : Nat) : Option Edit := do
  guard (1 ≤ j)
  let (filters,test) := Predicate.scan a.code (a.code.size-j) j
  guard (decide ((← a.code[test]?).label = plain "branchunless"))
  let copied := filters.isEmpty && decide ((← a.code[j-1]?).label = plain "dup")
  let endInput := if copied then j-1 else j
  guard (0 < endInput)
  let mut start := endInput-1
  for _ in [:j] do
    unless (← a.code[start]?).label.opcode == "send" do break
    guard (0 < start)
    start := start-1
  let again := if copied then test+2 else test+1
  let origin := input (← a.code[start]?).label (← a.code[again]?).label
  let calls := ((a.code.extract (start+1) endInput).map Op.label).toList
  let q : Change := ⟨origin,calls,Fallthrough.scan a (again+1+calls.length),!copied,false,filters,false⟩
  let guarded := {q with allowFalse := true}
  if guarded.legal && guarded.pureOK args p a && Fallthrough.passes .nonNil q.trailer then
    return ⟨start,guarded⟩
  let excludeNil := copied && (q.contract p a).any (fun c => args.contains ("truthy:" ++ c.result))
  return ⟨start,{q with excludeNil}⟩

end Reads

-- A fallthrough-only condition can leave an unreachable nil return
-- after a common leave. Keep the first leave and validate it again
-- in the original words. 'collapse' refuses every external entrance.
namespace ReturnArm

structure Edit where
  start : Nat
  event : Nat

def Edit.check (e : Edit) (a b : Body) : Bool := Id.run do
  let some nilOp := a.code[e.start+1]? | return false
  let some exit := a.code[e.start+2]? | return false
  let ret := plain "leave" e.event
  return Reads.matchesAt a e.start [ret,plain "putnil" nilOp.label.event,plain "leave" exit.label.event] &&
    Reads.matchesAt b e.start [ret]

def Edit.left (e : Edit) (a : Body) := collapse a e.start (e.start+3)
def Edit.right (e : Edit) (b : Body) := collapse b e.start (e.start+1)

def search (a : Body) (i : Nat) : Option Edit := do
  guard (0 < i)
  return ⟨i-1,(← a.code[i-1]?).label.event⟩

end ReturnArm
end Site
