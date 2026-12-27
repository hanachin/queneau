import HoistContract

/-! A checked tree carries a temporary stack of a statically known
    height. One extra value on just one side is outside that stack.
    No operation or test can reach below the temporary entries. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack

-- topn and pop are needed by case/when. Do not give these additional
-- instructions to the existing one-result expression recognizer.
def height (l : Label) (h : Nat) : Option Nat := do
  match l with
  | ⟨"topn",_,[.word n]⟩ =>
    guard (n < h)
    return h+1
  | ⟨"pop",_,[]⟩ =>
    guard (0 < h)
    return h-1
  | op =>
    let (take,give) ← Operands.effect op
    guard (take ≤ h)
    return h-take+give

-- Only core operations whose semantics ignores the event field can
-- receive the entry event from the suspended load.
def twin (l r : Label) :=
  decide (l = r) || (decide ({l with event := r.event} = r) &&
    match l with
    | ⟨"putself",_,[]⟩ | ⟨"putnil",_,[]⟩ | ⟨"getlocal_WC_0",_,[.word _]⟩
    | ⟨"putobject",_,[.word _]⟩ => true
    | _ => false)

def branchAt (a : Body) (mask due : List Nat) (pc : Nat) (kind : Predicate.Jump)
    (fall taken : Nat) :=
  decide (fetch a pc = some ⟨plain kind.name,pc,some taken⟩ ∧ fall = pc+2) &&
    mask.contains pc && due.contains pc

def Tree.valid (a b : Body) (ma mb da db : List Nat) (r : Links) (q : Read) :
    Nat → Tree → Bool
  | h,.stop x y =>
    let (u,v) := q.exit x y
    h == 0 && straight a (active a u) u x (q.after true) &&
      straight b (active b v) v y (q.after false) && r u v
  | h,.step x y l z next =>
    twin l z && straight a (active a next.x) next.x x [l] &&
      straight b (active b next.y) next.y y [z] &&
      rowCheck r (active a next.x) (active b next.y) &&
      (height l h).any fun k => next.valid a b ma mb da db r q k
  | h,.split x y kind fall taken =>
    0 < h && branchAt a ma da x kind fall.x taken.x && branchAt b mb db y kind fall.y taken.y &&
      fall.valid a b ma mb da db r q (h-1) && taken.valid a b ma mb da db r q (h-1)

def aligned (q : Read) (tree : Tree) :=
  match tree with
  | .step _ _ l r _ =>
    (if q.earlyLeft then (r.event,l.event) else (l.event,r.event)) == (q.event,0)
  | _ => false

def check (args : List String) (p : Pool) (a b : Body) (ma mb da db : List Nat)
    (r : Links) (x y : Nat) (c : Cut) :=
  c.read.key.legal args p a b && aligned c.read c.tree && !(c.tree.polls true).isEmpty &&
    straight a (active a c.tree.x) c.tree.x x (c.read.before true) &&
    straight b (active b c.tree.y) c.tree.y y (c.read.before false) &&
    c.tree.valid a b ma mb da db r c.read 0

end Site.Exec.Hoist
