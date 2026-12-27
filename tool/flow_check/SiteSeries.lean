import SiteExchange

/-! Reconstruct intermediate instructions inside a single straight
    interval. A substitution keeps its whole surrounding context.
    Only the input and output of the series occur in the two IBFs. -/
namespace Site
open Flow

structure Substitution (α : Type) where
  front : Array Label
  change : α
  rest : Array Label
  deriving DecidableEq

def Substitution.code {α} (w : Substitution α) (emit : α → Bool → Array Label) (after : Bool) :=
  w.front ++ emit w.change after ++ w.rest

structure Series (α : Type) where
  before : Array Label
  after : Array Label
  changes : List (Substitution α)
  deriving DecidableEq

-- The next input must equal the last output in full. No markers, hashes
-- or source positions stand in for intermediate instruction streams.
def Series.links {α} (emit : α → Bool → Array Label) (start goal : Array Label) :
    List (Substitution α) → Bool
  | [] => decide (start = goal)
  | q :: qs => decide (start = q.code emit false) && links emit (q.code emit true) goal qs

namespace Exchange

abbrev Group := Series Change

def valid (g : Group) (args : List String) (p : Pool) (producer : Label → Option String) :=
  g.changes.head?.any (fun w => w.front.isEmpty && w.rest.isEmpty) &&
  g.changes.all (fun w => w.change.valid args p producer) &&
  Series.links Change.emit g.before g.after g.changes

-- Pick the expression from the input side. A nested comparison
-- may be in a different orientation on the output side.
private def propose (p : Pool) (a b : Array Label) (j : Nat) (back : Bool) : Option Change := do
  let (left,right) := if back then (b,a) else (a,b)
  let first ← left[j]?
  guard (immediate p first).isSome
  let lit := {first with event := 0}
  for i in [j+1:right.size] do
    if right[i]? = some lit then
      let op ← left[i+1]?
      for test in [Relation.lt,.gt,.eq,.ne,.le,.ge] do
        if op = test.call && right[i+1]? = some test.flip.call then
          let xs := if back then right.extract j i else
            (left.extract (j+1) (i+1)).modify 0 (fun cmd => {cmd with event := first.event})
          let c : Change := ⟨lit,xs,test,back⟩
          if Exec.Stack.Operands.height xs.toList.reverse == some 1 &&
              decide (a.extract j (i+2) = c.emit false) then return c
  none

-- Every iteration fixes the first difference. The bound is the number
-- of words in the expression, independent of any configuration limit.
def suggest (p : Pool) (a b : Array Label) (j : Nat) (back : Bool) : Option Group := do
  let first ← propose p a b j back
  let src := first.emit false
  let dst := b.extract j (j + src.size)
  let mut current := first.emit true
  let mut steps : Array (Substitution Change) := #[⟨#[],first,#[]⟩]
  for _ in [:src.size] do
    if current = dst then break
    let i := (current.zip dst).findIdx (fun (x,y) => decide (x ≠ y))
    let next ← propose p current dst i false <|> propose p current dst i true
    let op : Substitution Change :=
      ⟨current.extract 0 i, next, current.extract (i + (next.emit false).size) current.size⟩
    let updated := op.code Change.emit true
    guard (updated[i]? = dst[i]?)
    steps := steps.push op
    current := updated
  guard (current = dst)
  return ⟨src,dst,steps.toList⟩

end Exchange
end Site
