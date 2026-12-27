import SiteArrayText

/-! A string is a stream of bytes and opaque expressions. An unchanged
    expression is never evaluated by the checker. Its instructions, order,
    multiplicity and position in the stream all have to agree. -/
namespace Site.Pieces
open Flow Exec.Stack.Operands

def mode := 33554432

inductive Token where
  | byte (b : UInt8)
  | evaluate (ops : Array Label)
  deriving DecidableEq

inductive Part where
  | text (l : Label) (bs : Bytes)
  | render (l : Label) (bs : Bytes)
  | array (args : List Label) (make : Label) (bs : Bytes)
  | dynamic (ops : Array Label)
  deriving DecidableEq

def Part.code : Part → Array Label
  | .text l _ => #[l]
  | .render l _ => #[l] ++ convert
  | .array args l _ => args.toArray ++ #[l] ++ convert
  | .dynamic ops => ops

def Part.tokens : Part → List Token
  | .text _ bs | .render _ bs | .array _ _ bs => bs.map Token.byte
  | .dynamic ops => [.evaluate ops]

def Part.valid (p : Pool) : Part → Bool
  | .text l bs => decide ((frozen p l).map Prod.snd = some bs)
  | .render l bs => decide (rendered p l = some bs)
  | .array xs l bs => decide (Elements.render p xs l = some bs)
  | .dynamic ops =>
    height ops.toList.reverse == some 1 && decide (ops.extract (ops.size-3) ops.size = convert)

def inputs : List Part → Array Label
  | [] => #[]
  | x :: xs => x.code ++ inputs xs

def join (xs : List Part) := inputs xs ++ #[word "concatstrings" xs.length]

inductive Target where
  | concat (xs : List Part)
  | duplicate (l : Label) (bs : Bytes)
  deriving DecidableEq

def Target.parts : Target → List Part
  | .concat xs => xs
  | .duplicate .. => []

def Target.code : Target → Array Label
  | .concat xs => join xs
  | .duplicate l _ => #[l]

def Target.tokens : Target → List Token
  | .concat xs => xs.flatMap Part.tokens
  | .duplicate _ bs => bs.map Token.byte

def Target.valid (p : Pool) : Target → Bool
  | .concat xs => xs.length ≥ 2 && xs.all (Part.valid p)
  | .duplicate l bs => decide (copy p l = some bs)

structure Change where
  before : List Part
  after : Target
  deriving DecidableEq

def Change.old (q : Change) := join q.before
def Change.new (q : Change) := q.after.code

def peak (xs : Array Label) : Nat := Id.run do
  let mut h := 0
  let mut best := 0
  for l in xs do
    let some (take,give) := effect l | return 0
    h := h-take+give
    best := max best h
  return best

def Change.slack (q : Change) :=
  let a := peak q.old
  let b := peak q.new
  max (a-b) (b-a)

def renderedCount (xs : List Part) :=
  xs.countP fun x => match x with | .render .. | .array .. => true | _ => false

def events (xs : Array Label) := (xs.map Label.event).filter (· != 0)

def Change.valid (q : Change) (args : List String) (p : Pool) :=
  Catalog.interpolation args && q.before.length ≥ 2 && q.before.all (Part.valid p) &&
    q.after.valid p && renderedCount q.before > renderedCount q.after.parts &&
    events q.old == events q.new && decide (q.before.flatMap Part.tokens = q.after.tokens)

-- A dynamic input may itself contain a nested concatenation. Walk
-- backwards by stack arity, then validate the complete expression in
-- forward execution order. Proposals never bypass the full template.
def beginning (xs : Array Label) (stop : Nat) : Option Nat := do
  let mut want := 1
  for k in [:stop] do
    let i := stop-1-k
    let (take,give) ← effect (← xs[i]?)
    guard (give ≤ want)
    want := want - give + take
    if want == 0 then return i
  none

def takePart (p : Pool) (xs : Array Label) (stop : Nat) : Option (Nat × Part) := do
  guard (stop > 0)
  let tail ← xs[stop-1]?
  if let some (_,bs) := frozen p tail then return (stop-1,.text tail bs)
  guard (stop ≥ 4 && decide (xs.extract (stop-3) stop = convert))
  let l ← xs[stop-4]?
  if let some bs := rendered p l then return (stop-4,.render l bs)
  if ["newarray","duparray"].contains l.opcode then
    let i ← beginning xs (stop-3)
    let args := (xs.extract i (stop-4)).toList
    if let some bs := Elements.render p args l then return (i,.array args l bs)
  let i ← beginning xs stop
  return (i,.dynamic (xs.extract i stop))

def parse (p : Pool) (xs : Array Label) (endAt : Nat) : Option (Nat × List Part) := do
  let ⟨"concatstrings",0,[.word n]⟩ ← xs[endAt]? | none
  guard (2 ≤ n && n ≤ endAt)
  let mut i := endAt
  let mut parts := []
  for _ in [:n] do
    let (j,x) ← takePart p xs i
    i := j
    parts := x :: parts
  return (i,parts)

def suggest (args : List String) (p : Pool) (xs ys : Array Label) (j : Nat) : Option (Nat × Change) := do
  for k in [j:xs.size] do
    let some (i,parts) := parse p xs k | continue
    if i > j then continue
    let l ← ys[i]?
    if let some bs := copy p l then
      let q : Change := ⟨parts,.duplicate l bs⟩
      if q.valid args p then return (i,q)
    for h in [j:ys.size] do
      let some (start,rest) := parse p ys h | continue
      if start != i then continue
      let q : Change := ⟨parts,.concat rest⟩
      if q.valid args p then return (i,q)
  none

end Site.Pieces
