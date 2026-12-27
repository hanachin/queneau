import BodySegments
import SiteReads

/-! Moving a single load across a computation. At a split, BOTH
    successors must lead to the same load, and then to related code.
    Each instruction still occupies its own word PC in the image. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine

inductive Source where
  | receiver
  | slot (n : Nat)
  | field (l : Label)
  | getter (call : Label)
  deriving DecidableEq

def Source.code (event : Nat) : Source → List Label
  | .receiver => [plain "putself" event]
  | .slot n => [word "getlocal_WC_0" (n+3) event]
  | .field l => [{l with event}]
  | .getter call => [plain "putself" event,call]

-- LEP[-3-n] addresses the n-th slot from the end of MRI's local table.
-- Retain the slot number as well as resolving the declaration's name.
def Source.name (p : Pool) (b : Body) : Source → Option String
  | .receiver => some "self"
  | .slot n => do
    guard (n < b.frame.locals.size)
    let id ← b.frame.locals[b.frame.locals.size - 1 - n]?
    return "local:" ++ (← sym p id)
  | .field l => do
    guard (l.event == 0)
    Reads.fieldName p b l
  | .getter l => do
    let ⟨"send",0,[.call _ flags 0 [],.word 0]⟩ := l | none
    guard ([20,28].contains flags)
    Reads.callName p l

def Source.required (p : Pool) (b : Body) (k : Source) : Option (List String) := do
  let name ← k.name p b
  return if k = .receiver then [] else ["stable-read:" ++ name]

def Source.legal (args : List String) (p : Pool) (a b : Body) (k : Source) :=
  (k.required p a).any fun claims =>
    k.required p b == some claims && claims.all args.contains

inductive Tree where
  | stop (x y : Nat)
  | step (x y : Nat) (left right : Label) (next : Tree)
  | split (x y : Nat) (test : Predicate.Jump) (fall taken : Tree)

def Tree.x : Tree → Nat
  | .stop i _ | .step i .. | .split i .. => i

def Tree.y : Tree → Nat
  | .stop _ j | .step _ j .. | .split _ j .. => j

def Tree.labels : Tree → List Label
  | .stop .. => []
  | .step _ _ l r more => l :: r :: more.labels
  | .split _ _ _ fall taken => fall.labels ++ taken.labels

def Tree.polls (left : Bool) : Tree → List Nat
  | .stop .. => []
  | .step _ _ _ _ more => more.polls left
  | .split i j _ fall taken =>
    (if left then i else j) :: (fall.polls left ++ taken.polls left)

def past (x : Nat) (ls : List Label) :=
  ls.foldl (fun pc l => nextPC ⟨l,pc,none⟩) x

structure Read where
  key : Source
  earlyLeft : Bool
  event : Nat

def Read.before (left : Bool) (q : Read) :=
  if left == q.earlyLeft then q.key.code q.event else []

def Read.after (left : Bool) (q : Read) :=
  if left == q.earlyLeft then [] else q.key.code 0

def Read.exit (q : Read) (x y : Nat) :=
  (past x (q.after true),past y (q.after false))

def Tree.exits (q : Read) : Tree → List (Nat × Nat)
  | .stop x y => [q.exit x y]
  | .step _ _ _ _ next => next.exits q
  | .split _ _ _ a b => a.exits q ++ b.exits q

def Tree.covers (q : Read) (left : Bool) (pc : Nat) : Tree → Bool
  | .stop x y =>
    let k := if left then x else y
    k ≤ pc && pc < past k (q.after left)
  | .step x y _ _ next => (if left then x else y) == pc || next.covers q left pc
  | .split x y _ a b => (if left then x else y) == pc ||
      a.covers q left pc || b.covers q left pc

structure Cut where
  read : Read
  tree : Tree

def Cut.labels (q : Cut) :=
  q.read.key.code q.read.event ++ q.read.key.code 0 ++ q.tree.labels

end Site.Exec.Hoist
