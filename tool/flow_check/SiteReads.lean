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

-- A closed-over variable is addressed by lexical distance and slot.
-- This is independent of the local table in the current invocation.
structure Capture where
  levels : Nat
  slot : Nat
  deriving DecidableEq

def capture? : Label → Option Capture
  | ⟨"getlocal_WC_1",_,[.word (n+3)]⟩ => some ⟨1,n⟩
  | ⟨"getlocal",_,[.word (n+3),.word (d+1)]⟩ => some ⟨d+1,n⟩
  | _ => none

inductive Input where
  | self (event : Nat)
  | local (slot event : Nat)
  | captured (first next : Label)
  | external (first next : Label)
  deriving DecidableEq

def Input.first : Input → Label
  | .self e => plain "putself" e
  | .local n e => word "getlocal_WC_0" (n+3) e
  | .captured l _ | .external l _ => l

def Input.next : Input → Label
  | .self _ => plain "putself"
  | .local n _ => word "getlocal_WC_0" (n+3)
  | .captured _ l | .external _ l => l

def input (old again : Label) : Input :=
  match old with
  | ⟨"putself",e,[]⟩ => .self e
  | ⟨"getlocal_WC_0",e,[.word (n+3)]⟩ => .local n e
  | l => if (capture? l).isSome then .captured l again else .external l again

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
    i == j && ((a == c && a ≥ Caches.token &&
        (b.frame.metadata[16]?).any (fun n => 2 ≤ n && a-Caches.token < n)) ||
      (a < c && b.frame.metadata[16]? == some (c+1) &&
        (b.code.filter fun (op : Op) => Caches.slot op.label == some c).size == 1))
  | _,_ => first.opcode != "getinstancevariable" && first.opcode == again.opcode &&
    decide (first.operands = again.operands)

def externalName (p : Pool) (b : Body) (first again : Label) : Option String := do
  guard (sameStorage b first again)
  let name ← fieldName p b first
  guard (fieldName p b again == some name)
  return name

-- Resolve the label once. A retained send may have a block, but a
-- repeated send that disappears must have no block, keywords or splats.
def methodName (p : Pool) (l : Label) : Option String := do
  let ⟨"send",_,[.call (i+1) flags n [],.word block]⟩ := l | none
  ReturnLaw.target p i flags n block

def arity (l : Label) :=
  match l.operands with
  | .call _ _ n _ :: _ => n
  | _ => 0

def positional (p : Pool) (l : Label) : Option String := do
  guard (ReturnLaw.literalBlock l).isNone
  methodName p l

def callName (p : Pool) (l : Label) : Option String := do
  guard (arity l == 0)
  positional p l

def simpleArg (p : Pool) (l : Label) : Bool :=
  match l with
  | ⟨"putself",_,[]⟩ | ⟨"getlocal_WC_0",_,[.word (_+3)]⟩ => true
  | _ => (Methods.constant p l).isSome

def pushArg (p : Pool) (l : Label) := simpleArg p l || (capture? l).isSome

-- Height above the initial receiver. Each successful send consumes its
-- own receiver and arguments and produces one result. A nonzero final
-- height or an attempt to read below the receiver fails the check.
def methods (p : Pool) (n : Nat) : List Label → Option (List String)
  | [] => if n == 0 then some [] else none
  | l :: rest => do
    if pushArg p l then methods p (n+1) rest
    else
      let name ← positional p l
      guard (arity l ≤ n)
      return name :: (← methods p (n-arity l) rest)

-- A checkpoint already traversed while evaluating the receiver.
-- calls is the whole prefix after the base. In foo && foo.bar &&
-- foo.bar.baz the first checkpoint follows [foo]. A reload is the
-- exact original expression, with the repeated load at its own site.
structure Gate where
  calls : List Label
  reload : Bool
  post : Contracts.Return
  deriving DecidableEq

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
  gates : List Gate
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
def Gate.read (g : Gate) (base : Input) : Change :=
  ⟨base,g.calls,[],false,decide (g.post = .truthy),[],decide (g.post = .nonNil),[]⟩

theorem Gate.read_post (g : Gate) (base : Input) : (g.read base).post = g.post := by
  cases h : g.post <;> simp [read,Change.post,Change.strong,h]

def Gate.jump (g : Gate) (after : Bool) : Predicate.Jump :=
  if !after && g.reload then .ifFalse else .ifNil

def Gate.restore (g : Gate) (base : Input) (after : Bool) :=
  if !after && g.reload then plain "pop" :: (g.read base).again else []

def Gate.inserted (g : Gate) (base : Input) (after : Bool) :=
  Fallthrough.test (g.jump after) ++ g.restore base after

-- Advance in the original straight sequence. The program checker
-- also compares the prefix ending here with each claimed read.
def weave (base : Input) (after : Bool) (offset : Nat) (ls : List Label) : List Gate → List Label
  | [] => ls
  | g :: gs =>
    let finish := (g.read base).initial.length
    let count := finish - offset
    ls.take count ++ g.inserted base after ++ weave base after finish (ls.drop count) gs

def Change.left (q : Change) := weave q.base false 0 q.tested q.gates
def Change.right (q : Change) := weave q.base true 0 q.before q.gates
def Change.old (q : Change) :=
  q.left ++ plain "branchunless" :: q.rest ++ q.trailer.flatMap Fallthrough.test
def Change.afterRead (q : Change) (u : Nat) := u - q.trailer.length * 3
def Change.slack (q : Change) := if q.consumed then 1 else 0
def Change.new (q : Change) := q.right ++ [plain "branchnil"]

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
  | .captured a c => do
    let addr ← capture? a
    guard (decide (capture? c = some addr ∧ c = {a with event := 0}))
    -- No final value condition can be inferred from its name alone.
    pure ("",[])
  | .external a c => do
    let name ← externalName p b a c
    pure (name,[name])

structure Receiver where
  base : Input
  calls : List Label
  deriving DecidableEq

def Receiver.first (r : Receiver) := (r.base.first :: r.calls).toArray
def Receiver.again (r : Receiver) := (r.base.next :: r.calls).toArray

def Receiver.names (r : Receiver) (p : Pool) (b : Body) : Option (List String) := do
  let (_,reads) ← r.base.request p b
  return reads ++ (← methods p 0 r.calls)

def Receiver.permitted (r : Receiver) (args : List String) (p : Pool) (b : Body) :=
  r.base.next.event == 0 && r.calls.all (·.event == 0) &&
    (r.names p b).any fun names => names.all fun name => args.contains ("pure:" ++ name)

def Change.contract (q : Change) (p : Pool) (b : Body) : Option Contract := do
  let names ← methods p 0 q.calls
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

def Gate.permitted (g : Gate) (base : Input) (args : List String) (p : Pool) (a : Body) :=
  (!g.reload || decide (g.post ≠ .nonNil)) && (g.read base).pureOK args p a

def Change.permitted (q : Change) (m : Nat) (args : List String) (p : Pool) (a : Body) :=
  (m == mode || m == 4096 && enabled args) && q.authorized m args p &&
    (q.pureOK args p a || q.memoOK args p) && q.gates.all (·.permitted q.base args p a)

structure Edit where
  start : Nat
  change : Change
  direct : Bool := false

-- The guarded form ends at branchnil. If the declared result already
-- forces the true arm, a direct send needs no synthetic nil test.
def Edit.output (e : Edit) :=
  if e.direct then e.change.initial else e.change.new

def matchesAt (b : Body) (start : Nat) (ls : List Label) :=
  decide (((b.code.extract start (start+ls.length)).map Op.label).toList = ls)

def Edit.check (e : Edit) (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  (!e.direct || (e.change.strong && e.change.gates.isEmpty)) &&
    e.change.permitted m args p a && matchesAt a e.start e.change.old &&
    matchesAt b e.start e.output

def Input.release (src : Input) (removed : Nat) (b : Body) : Option Body := do
  match src.cache with
  | none => return b
  | some _ =>
    let n ← b.frame.metadata[16]?
    guard (removed ≤ n)
    return {b with frame := {b.frame with metadata := b.frame.metadata.setIfInBounds 16 (n-removed)}}

def Edit.left (e : Edit) (a : Body) : Option Body := do
  let q := e.change
  let mark := if q.strong then Marker.fallthrough else .testAt q.left.length
  let b ← collapse a e.start (e.start+q.old.length) mark
  q.base.release (1 + q.gates.countP Gate.reload) b

def Edit.right (e : Edit) (b : Body) :=
  collapse b e.start (e.start+e.output.length) (if e.change.strong then .fallthrough else .testAt e.change.right.length)

private def candidate (args : List String) (p : Pool) (a : Body) (start : Nat) (q : Change) : Edit :=
  let guarded := {q with allowFalse := true}
  if guarded.legal && guarded.pureOK args p a && Fallthrough.passes .nonNil q.trailer then
    ⟨start,guarded,false⟩
  else
    let excludeNil := !q.consumed && (q.contract p a).any (fun c => args.contains ("truthy:" ++ c.result))
    ⟨start,{q with excludeNil},false⟩

-- Locate the base of a postfix evaluation by counting the stack
-- inputs still needed, including the arguments of nested calls.
def startOf (p : Pool) (a : Body) (stop : Nat) (shared : Bool) : Option Nat := do
  let mut count := 1
  let mut pos := stop
  for _ in [:stop] do
    guard (pos > 0)
    if shared && 2 ≤ pos && count == 1 && matchesAt a (pos-2) (Fallthrough.test .ifNil) then
      pos := pos-2
      continue
    pos := pos-1
    let l := (← a.code[pos]?).label
    if (positional p l).isSome then count := count + arity l
    else if count == 1 then return pos
    else if pushArg p l then count := count-1
    else failure
  none

def search (args : List String) (p : Pool) (a : Body) (j : Nat) : Option Edit := do
  guard (1 ≤ j)
  let (filters,test) := Predicate.scan a.code (a.code.size-j) j
  guard (decide ((← a.code[test]?).label = plain "branchunless"))
  let copied := filters.isEmpty && decide ((← a.code[j-1]?).label = plain "dup")
  let endInput := if copied then j-1 else j
  guard (0 < endInput)
  let start ← startOf p a endInput false
  let again := if copied then test+2 else test+1
  let origin := input (← a.code[start]?).label (← a.code[again]?).label
  let calls := ((a.code.extract (start+1) endInput).map Op.label).toList
  let q : Change := ⟨origin,calls,Fallthrough.scan a (again+1+calls.length),!copied,false,filters,false,[]⟩
  return candidate args p a start q

-- Grow a receiver along the actual two instruction streams. A shared
-- safe-navigation test and an earlier && test impose different facts.
-- Keep the longest candidate that replays every receiver exactly.
def chain (m : Nat) (args : List String) (p : Pool) (a b : Body) (j : Nat) : Option Edit := do
  guard (0 < j)
  let copied := (a.code[j-1]?).any fun op => decide (op.label = plain "dup")
  let start ← startOf p a (if copied then j-1 else j) true
  let first := (← a.code[start]?).label
  let mut left := start+1
  let mut right := start+1
  let mut gates : Array Gate := #[]
  let mut calls := #[]
  let mut best := none
  for _ in [start+1:a.code.size] do
    let some op := a.code[left]? | break
    if (pushArg p op.label || (positional p op.label).isSome) && matchesAt b right [op.label] then
      calls := calls.push op.label
      left := left+1
      right := right+1
      continue
    unless matchesAt b right (Fallthrough.test .ifNil) do break
    if matchesAt a left (Fallthrough.test .ifNil) then
      gates := gates.push ⟨calls.toList,false,.truthy⟩
      left := left+2
      right := right+2
      continue
    let again := decide (op.label = plain "dup")
    let (filters,test) := if again then ([],left+1) else Predicate.scan a.code (a.code.size-left) left
    unless matchesAt a test [plain "branchunless"] do break
    let read := if again then test+2 else test+1
    let some next := a.code[read]? | break
    let base := input first next.label
    let stop := read+1+calls.size
    unless gates.isEmpty do
      let chosen := gates.toList.map fun g =>
        let loose := {g with post := Contracts.Return.nonNil}
        if loose.permitted base args p a then loose
        else if g.permitted base args p a then g else {g with post := Contracts.Return.nonFalse}
      let q : Change := ⟨base,calls.toList,Fallthrough.scan a stop,!again,false,filters,false,chosen⟩
      let e := candidate args p a start q
      if e.check m args p a b then best := some e
    unless again && matchesAt a (test+1) (plain "pop" :: base.next :: calls.toList) do break
    gates := gates.push ⟨calls.toList,true,.truthy⟩
    left := stop
    right := right+2
  best

def discover (m : Nat) (args : List String) (p : Pool) (a b : Body) (j : Nat) : Option Edit := do
  if let some e := chain m args p a b j then return e
  if let some e := search args p a j then
    if e.check m args p a b then return e
  let copied := (a.code[j]?).any (·.label == plain "dup")
  let e ← search args p a (if copied then j+1 else j)
  -- Subsequent tests belong to the ordinary continuation unless
  -- the corresponding guards really have been removed.
  let direct := {e with direct := true, change := {e.change with trailer := []}}
  guard (direct.check m args p a b)
  return direct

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
