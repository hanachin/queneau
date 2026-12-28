import FrameMove
import FrameMachine

/-! Small proposals for a pair of complete, uncollapsed ISeqs. Validation
    re-reads the original words, including the two inactive instructions
    after an early leave. All addresses are MRI word PCs. -/
namespace Site.Exec.Frames
open Flow

inductive Change where
  | same
  | endPC
  | tail (left : Bool) (event : Nat)
  | shift (left : Bool) (q : Load) (slot : Nat)
  deriving DecidableEq, Repr

structure Span where
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  change : Change
  deriving Repr

-- Use only the point coordinates for the shared stack relation.
def Span.point (t : Span) : Point := ⟨t.x,t.y,.same⟩
def points (xs : List Span) := xs.map Span.point

def moved (left : Bool) (q : Load) (k : Nat) : Array Label :=
  if left then parallel q k else sequential q k

private def shift (a : Body) (i : Nat) : Option (Load × Nat) := do
  let q ← Load.read (← a.code[i]?).label
  let ⟨"setlocal_WC_0",0,[.word (k+3)]⟩ := (← a.code[i+2]?).label | none
  return (q,k)

-- No extra roots inside a proposed region, even from dead instructions,
-- an optional argument, or an inactive handler's range or continuation.
def isolated (a : Body) (x u : Nat) : Bool :=
  let inside := fun k => decide (x < k ∧ k < u)
  !(entries a).any inside && !(a.code.any fun op => op.dest.any inside) &&
    (table a.frame.handlers.toList).any (fun rows => rows.all fun h =>
      !(inside h.start || inside h.stop || inside h.cont))

-- A branch may enter the putnil on just one side. In that case the
-- pair is live there, even if the adjacent labels on both sides match.
-- Propose a deletion only on the isolated side. checkUsing independently
-- validates the original PC ranges, handlers and actual leave words.
private def tail (a : Body) (i : Nat) (event : Nat) := Id.run do
  let some op := a.code[i]? | return false
  return (a.code[i+1]?.map Op.label == some (plain "putnil")) &&
    (a.code[i+2]?.map Op.label == some (plain "leave" event)) &&
    isolated a op.pc (op.pc+3)

private def candidate (a b : Body) (i j : Nat) (x y : Label) : Option (Change × Nat × Nat) := do
  if x == y then
    if x.opcode == "leave" then
      let l := tail a i x.event
      let r := tail b j y.event
      if l != r then return (.tail l x.event,if l then 3 else 1,if r then 3 else 1)
    return (.same,1,1)
  if let some (q,k) := shift a i then return (.shift true q k,3,2)
  let (q,k) ← shift b j
  return (.shift false q k,2,3)

def propose (a b : Body) : Option (List Span) := do
  let mut plan := #[]
  let mut i := 0
  let mut j := 0
  for _ in [:a.code.size] do
    if i == a.code.size then break
    let x ← a.code[i]?
    let y ← b.code[j]?
    let (part,n,m) ← candidate a b i j x.label y.label
    i := i+n
    j := j+m
    plan := plan.push (Span.mk x.pc y.pc (← pcAt a i) (← pcAt b j) part)
  guard (i == a.code.size && j == b.code.size)
  return (plan.push ⟨a.size,b.size,a.size,b.size,.endPC⟩).toList

def safeOp (op : Op) : Bool :=
  match op.label with
  | ⟨"opt_new",_,[.call (_+1) ..]⟩ => op.dest.isSome
  | _ => op.label.opcode != "opt_new" && supported op

-- At a leave the return itself and the saved next PC are checked by
-- Terminal.check. Only a putnil/leave pair with no other entry may follow.
def suffix (get : Nat → Option Op) (x u e : Nat) (extra : Bool) :=
  if extra then
    u == x+3 && decide (get (x+1) = some ⟨plain "putnil",x+1,none⟩ ∧
      get (x+2) = some (Terminal.op (x+2) e))
  else u == x+1

def movedOK (p : Pool) (a b : Body) (t : Span) (fromLeft : Bool) (q : Load) (k : Nat) :=
  decide (k < a.frame.locals.size ∧ k < b.frame.locals.size) &&
  q.inBounds p a && q.inBounds p b &&
  isolated a t.x t.u && isolated b t.y t.v && q.independent k &&
  straight a (active a t.u) t.u t.x (moved fromLeft q k).toList &&
  straight b (active b t.v) t.v t.y (moved (!fromLeft) q k).toList

def checkUsing (get hit : Nat → Option Op) (p : Pool) (a b : Body) (r : Links) (t : Span) :=
  match t.change with
  | .endPC => t.x == a.size && t.y == b.size && (get t.x).isNone && (hit t.y).isNone
  | .same =>
    match get t.x,hit t.y with
    | some x,some y =>
      safeOp x && safeOp y && nextPC x == t.u && nextPC y == t.v &&
        decide (x.label = y.label) && targets r x.dest y.dest && r (nextPC x) (nextPC y)
    | _,_ => false
  | .tail l e =>
    suffix get t.x t.u e l && suffix hit t.y t.v e (!l) &&
      isolated a t.x t.u && isolated b t.y t.v && Terminal.check a b r t.x t.y e
  | .shift l q k => r t.u t.v && movedOK p a b t l q k

def contiguous (xs : List Span) : Bool :=
  let rec loop (i j : Nat) : List Span → Bool
    | [] => false
    | t :: rest =>
      t.x == i && t.y == j &&
        if t.change == .endPC then rest.isEmpty
        else i < t.u && j < t.v && loop t.u t.v rest
  loop 0 0 xs

def allowsDepth (more : Bool) (xs : List Span) :=
  xs.any fun t => match t.change with
    | .shift l .. => l == more
    | _ => false

-- Only the direction which uses swap may need one extra stack word.
-- Argument entries and handlers are compared by frameUsing below.
def sameLayout (a b : Body) (xs : List Span) :=
  let x := a.frame.metadata[19]?.getD 0
  let y := b.frame.metadata[19]?.getD 0
  let header := a.frame.metadata.setIfInBounds 19 y
  (x == y || (y > 0 && x == y+1 && allowsDepth true xs) ||
    (x > 0 && y == x+1 && allowsDepth false xs)) &&
  decide (a.outer = b.outer ∧
    {a.frame with metadata := header,optional := b.frame.optional,handlers := b.frame.handlers} = b.frame)

def validate (p : Pool) (a b : Body) (xs : List Span) :=
  let r := Index.relation (points xs)
  contiguous xs && sameLayout a b xs && frameUsing a b r &&
    (points xs).all (fun t => rowCheck r (active a t.x) (active b t.y)) &&
    xs.all (checkUsing (Index.lookup a) (Index.lookup b) p a b r)

end Site.Exec.Frames
